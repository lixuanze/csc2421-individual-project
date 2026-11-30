import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-!
# Delaying a gradient to an affordable edge

A slope observed at round `s` is placed on the first edge strictly after `s` whose
price is at most the slope's threshold. A zero-priced terminal edge ensures a release.
The accounting uses a finite set of admissible thresholds, with dyadic rounding
providing such a set in the report.
-/

namespace MovementRegret.DelayedMovement

open Finset

/-- Readiness and minimality of each release in the original clock. -/
structure ReleaseRule (price threshold : ℕ → ℝ) (T : ℕ) (release : ℕ → ℕ) : Prop where
  after : ∀ s ≤ T, s < release s
  terminal : ∀ s ≤ T, release s ≤ T + 1
  affordable : ∀ s ≤ T, price (release s) ≤ threshold s
  waiting : ∀ s ≤ T, ∀ k, s < k → k < release s → threshold s < price k

/-- The least affordable edge, with a terminal edge available for every source. -/
noncomputable def earliestRelease (price threshold : ℕ → ℝ) (T : ℕ)
    (hTerminal : ∀ s ≤ T, price (T + 1) ≤ threshold s) (s : ℕ) : ℕ := by
  classical
  exact if hs : s ≤ T then Nat.find (p := fun k ↦ s < k ∧ price k ≤ threshold s)
      ⟨T + 1, by omega, hTerminal s hs⟩ else s + 1

theorem earliestRelease_rule (price threshold : ℕ → ℝ) (T : ℕ)
    (hTerminal : ∀ s ≤ T, price (T + 1) ≤ threshold s) :
    ReleaseRule price threshold T (earliestRelease price threshold T hTerminal) := by
  classical
  constructor
  · intro s hs
    unfold earliestRelease
    rw [dif_pos hs]
    exact (Nat.find_spec (p := fun k ↦ s < k ∧ price k ≤ threshold s) _).1
  · intro s hs
    unfold earliestRelease
    rw [dif_pos hs]
    exact Nat.find_min' _ ⟨by omega, hTerminal s hs⟩
  · intro s hs
    unfold earliestRelease
    rw [dif_pos hs]
    exact (Nat.find_spec (p := fun k ↦ s < k ∧ price k ≤ threshold s) _).2
  · intro s hs k hsk hk
    unfold earliestRelease at hk
    rw [dif_pos hs] at hk
    exact lt_of_not_ge (fun ha ↦ Nat.find_min _ hk ⟨hsk, ha⟩)

/-- Slopes still pending after processing edge `k`, including the newly observed slope. -/
def pending (release : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (range (k + 1)).filter (fun s ↦ k < release s)

theorem pending_threshold_lt {price threshold : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) (hLevel : ∀ s ≤ T, price s ≤ threshold s)
    {k s t : ℕ} (hk : k ≤ T) (hs : s ∈ pending release k) (ht : t ∈ pending release k)
    (hst : s < t) : threshold s < threshold t := by
  simp only [pending, mem_filter, mem_range] at hs ht
  exact (rule.waiting s (by omega) t hst (by omega)).trans_le (hLevel t (by omega))

theorem pending_card_le {price threshold : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) (hLevel : ∀ s ≤ T, price s ≤ threshold s)
    (levels : Finset ℝ) (hLevels : ∀ s ≤ T, threshold s ∈ levels) {k : ℕ} (hk : k ≤ T) :
    (pending release k).card ≤ levels.card := by
  classical
  refine card_le_card_of_injOn threshold ?_ ?_
  · intro s hs
    simp only [pending, mem_filter, mem_range] at hs
    exact hLevels s (by omega)
  · intro s hs t ht heq
    rcases lt_trichotomy s t with hst | hst | hts
    · exact ((pending_threshold_lt rule hLevel hk hs ht hst).ne heq).elim
    · exact hst
    · exact ((pending_threshold_lt rule hLevel hk ht hs hts).ne heq.symm).elim

/-- Sources that use edge `k` in their delay telescope. -/
def crossing (release : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (range k).filter (fun s ↦ k < release s)

theorem crossing_le_pending (release : ℕ → ℕ) (k : ℕ) :
    crossing release k ⊆ pending release k := by
  intro s hs
  simp only [crossing, pending, mem_filter, mem_range] at hs ⊢
  omega

theorem crossing_mass_le {price threshold h : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) (hPrice : ∀ k ≤ T, 0 ≤ price k)
    (hThreshold : ∀ s ≤ T, |h s| ≤ threshold s) (J k : ℕ) (hk : k ≤ T)
    (hCard : (pending release k).card ≤ J) :
    (∑ s ∈ crossing release k, |h s|) ≤ (J : ℝ) * price k := by
  calc
    _ ≤ ∑ _s ∈ crossing release k, price k := by
      apply sum_le_sum
      intro s hs
      simp only [crossing, mem_filter, mem_range] at hs
      exact (hThreshold s (by omega)).trans
        (rule.waiting s (by omega) k hs.1 hs.2).le
    _ = ((crossing release k).card : ℝ) * price k := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_le_card (crossing_le_pending release k)).trans hCard) (hPrice k hk)

/-- Slopes released after round `t` and before the action at `t + 1`. -/
def batch (release : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (range (t + 1)).filter (fun s ↦ release s = t + 1)

noncomputable def deliveredGradient (release : ℕ → ℕ) (h : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ batch release t, h s

theorem batch_le_pending (release : ℕ → ℕ) (t : ℕ) : batch release t ⊆ pending release t := by
  intro s hs
  simp only [batch, pending, mem_filter, mem_range] at hs ⊢
  omega

theorem deliveredGradient_bound (release : ℕ → ℕ) (h : ℕ → ℝ) (t J : ℕ)
    (hSlope : ∀ s ≤ t, |h s| ≤ 1) (hCard : (pending release t).card ≤ J) :
    |deliveredGradient release h t| ≤ J := by
  unfold deliveredGradient
  calc
    _ ≤ ∑ s ∈ batch release t, |h s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ batch release t, (1 : ℝ) := by
      apply sum_le_sum
      intro s hs
      simp only [batch, mem_filter, mem_range] at hs
      exact hSlope s (by omega)
    _ ≤ _ := by
      simpa using (show ((batch release t).card : ℝ) ≤ (J : ℝ) by
        exact_mod_cast (card_le_card (batch_le_pending release t)).trans hCard)

theorem deliveredGradient_square_le (release : ℕ → ℕ) (h : ℕ → ℝ) (t J : ℕ)
    (hCard : (pending release t).card ≤ J) :
    deliveredGradient release h t ^ 2 ≤ (J : ℝ) * ∑ s ∈ batch release t, h s ^ 2 := by
  unfold deliveredGradient
  calc
    _ ≤ ((batch release t).card : ℝ) * ∑ s ∈ batch release t, h s ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_le_card (batch_le_pending release t)).trans hCard)
      (sum_nonneg (fun _ _ ↦ sq_nonneg _))

theorem released_price_energy {price threshold h : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) (δ : ℝ) {s : ℕ} (hs : s ≤ T)
    (hUpper : threshold s ≤ 2 * (price s + |h s| + δ)) :
    price (release s) * |h s| ≤ 2 * (h s ^ 2 + price s * |h s| + δ * |h s|) := by
  have hmul := mul_le_mul_of_nonneg_right ((rule.affordable s hs).trans hUpper) (abs_nonneg (h s))
  calc
    _ ≤ (2 * (price s + |h s| + δ)) * |h s| := hmul
    _ = _ := by rw [← sq_abs (h s)]; ring

/-- The movement edges in the lag of a source that is observed and released within the interval. -/
def matchedSources (release : ℕ → ℕ) (a b : ℕ) : Finset ℕ :=
  (Icc a b).filter (fun s ↦ release s ≤ b)

private theorem path_telescope (x : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) :
    |x s - x t| ≤ ∑ k ∈ Ioc s t, |x k - x (k - 1)| := by
  rw [← Real.dist_eq]
  calc
    _ ≤ ∑ k ∈ Ico s t, dist (x k) (x (k + 1)) := dist_le_Ico_sum_dist x hst
    _ = _ := by
      refine sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_Ico, mem_Ioc] at hi ⊢
        omega
      · intro i₁ _ i₂ _ heq
        change i₁ + 1 = i₂ + 1 at heq
        omega
      · intro j hj
        simp only [mem_Ioc] at hj
        refine ⟨j - 1, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        change j - 1 + 1 = j
        omega
      · intro i _
        rw [Nat.add_sub_cancel, Real.dist_eq, abs_sub_comm]

private theorem lag_sum_eq_filtered (release : ℕ → ℕ) (f : ℕ → ℝ) {a b s : ℕ}
    (hs : s ∈ matchedSources release a b) :
    (∑ k ∈ Ioc s (release s - 1), f k) =
      ∑ k ∈ Ioc a b, if s < k ∧ k < release s then f k else 0 := by
  rw [← sum_filter]
  congr 1
  ext k
  simp only [matchedSources, mem_filter, mem_Icc] at hs
  simp only [mem_filter, mem_Ioc]
  omega

/-- All the matched delayed-score errors are paid by `J` copies of the internal movement. -/
theorem lag_cost_le {price threshold h : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) (x : ℕ → ℝ) {a b J : ℕ} (hb : b ≤ T)
    (hPrice : ∀ k ≤ T, 0 ≤ price k) (hThreshold : ∀ s ≤ T, |h s| ≤ threshold s)
    (hCard : ∀ k ≤ T, (pending release k).card ≤ J) :
    (∑ s ∈ matchedSources release a b, h s * (x s - x (release s - 1))) ≤
      ∑ k ∈ Ioc a b, (J : ℝ) * price k * |x k - x (k - 1)| := by
  calc
    _ ≤ ∑ s ∈ matchedSources release a b, |h s| *
        ∑ k ∈ Ioc s (release s - 1), |x k - x (k - 1)| := by
      apply sum_le_sum
      intro s hs
      have hsT : s ≤ T := by
        simp only [matchedSources, mem_filter, mem_Icc] at hs
        omega
      calc
        _ ≤ |h s| * |x s - x (release s - 1)| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (path_telescope x (by have := rule.after s hsT; omega)) (abs_nonneg _)
    _ = ∑ s ∈ matchedSources release a b, ∑ k ∈ Ioc a b,
        if s < k ∧ k < release s then |h s| * |x k - x (k - 1)| else 0 := by
      apply sum_congr rfl
      intro s hs
      rw [lag_sum_eq_filtered release (fun k ↦ |x k - x (k - 1)|) hs, mul_sum]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp
    _ = ∑ k ∈ Ioc a b, ∑ s ∈ matchedSources release a b,
        if s < k ∧ k < release s then |h s| * |x k - x (k - 1)| else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      have hkT := (mem_Ioc.mp hk).2.trans hb
      rw [← sum_filter, ← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        _ ≤ ∑ s ∈ crossing release k, |h s| := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro s hs
            simp only [crossing, mem_filter, mem_range] at hs ⊢
            exact hs.2
          · intro _ _ _
            exact abs_nonneg _
        _ ≤ _ := crossing_mass_le rule hPrice hThreshold J k hkT (hCard k hkT)

/-- All sources whose release edges are internal to `[a,b]`. -/
def deliveredSources (release : ℕ → ℕ) (a b : ℕ) : Finset ℕ :=
  (range b).filter (fun s ↦ a < release s ∧ release s ≤ b)

def importedSources (release : ℕ → ℕ) (a b : ℕ) : Finset ℕ :=
  (deliveredSources release a b).filter (fun s ↦ s < a)

def postponedSources (release : ℕ → ℕ) (a b : ℕ) : Finset ℕ :=
  (Icc a b).filter (fun s ↦ b < release s)

theorem imported_subset_pending (release : ℕ → ℕ) (a b : ℕ) :
    importedSources release a b ⊆ pending release a := by
  intro s hs
  simp only [importedSources, deliveredSources, pending, mem_filter, mem_range] at hs ⊢
  omega

theorem postponed_subset_pending (release : ℕ → ℕ) (a b : ℕ) :
    postponedSources release a b ⊆ pending release b := by
  intro s hs
  simp only [postponedSources, pending, mem_filter, mem_range, mem_Icc] at hs ⊢
  omega

/-- Regrouping the released batches by their unique source indices. -/
theorem sum_batches_eq_delivered {price threshold : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) (f : ℕ → ℕ → ℝ) {a b : ℕ} (hb : b ≤ T) :
    (∑ t ∈ Ico a b, ∑ s ∈ batch release t, f t s) =
      ∑ s ∈ deliveredSources release a b, f (release s - 1) s := by
  calc
    _ = ∑ t ∈ Ico a b, ∑ s ∈ range b, if release s = t + 1 then f t s else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter]
      congr 1
      ext s
      simp only [batch, mem_filter, mem_range, mem_Ico] at ht ⊢
      constructor
      · intro hs
        omega
      · intro hs
        have hafter := rule.after s (by omega)
        omega
    _ = ∑ s ∈ range b, ∑ t ∈ Ico a b, if release s = t + 1 then f t s else 0 := sum_comm
    _ = ∑ s ∈ range b, if a < release s ∧ release s ≤ b then f (release s - 1) s else 0 := by
      apply sum_congr rfl
      intro s hs
      by_cases hrel : a < release s ∧ release s ≤ b
      · rw [if_pos hrel, sum_eq_single (release s - 1)]
        · rw [if_pos (by omega)]
        · intro t _ hne
          rw [if_neg (by omega)]
        · intro hnot
          exact (hnot (mem_Ico.mpr ⟨by omega, by omega⟩)).elim
      · rw [if_neg hrel]
        apply sum_eq_zero
        intro t ht
        simp only [mem_Ico] at ht
        rw [if_neg (by omega)]
    _ = _ := by rw [deliveredSources, sum_filter]

theorem sum_sources_split (release : ℕ → ℕ) (f : ℕ → ℝ) (a b : ℕ) :
    (∑ s ∈ Icc a b, f s) = (∑ s ∈ matchedSources release a b, f s) +
      ∑ s ∈ postponedSources release a b, f s := by
  simpa [matchedSources, postponedSources, not_le] using
    (sum_filter_add_sum_filter_not (Icc a b) (fun s ↦ release s ≤ b) f).symm

theorem sum_delivered_split {price threshold : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) (f : ℕ → ℝ) {a b : ℕ} (hb : b ≤ T) :
    (∑ s ∈ deliveredSources release a b, f s) =
      (∑ s ∈ matchedSources release a b, f s) + ∑ s ∈ importedSources release a b, f s := by
  have hmatch : (deliveredSources release a b).filter (fun s ↦ a ≤ s) =
      matchedSources release a b := by
    ext s
    simp only [deliveredSources, matchedSources, mem_filter, mem_Icc, mem_range]
    constructor
    · intro hs
      omega
    · intro hs
      have hafter := rule.after s (by omega)
      omega
  simpa [hmatch, importedSources, not_le] using
    (sum_filter_add_sum_filter_not (deliveredSources release a b) (fun s ↦ a ≤ s) f).symm

private theorem sum_score_le_card (h x : ℕ → ℝ) (z : ℕ → ℕ) (u sign : ℝ) (T J : ℕ)
    (S : Finset ℕ) (hCard : S.card ≤ J) (hSource : ∀ s ∈ S, s ≤ T)
    (hAction : ∀ s ∈ S, z s ≤ T) (hSlope : ∀ s ≤ T, |h s| ≤ 1)
    (hX : ∀ t ≤ T, |x t| ≤ 1) (hU : |u| ≤ 1) (hSign : |sign| ≤ 1) :
    (∑ s ∈ S, sign * (h s * (x (z s) - u))) ≤ 2 * (J : ℝ) := by
  calc
    _ ≤ ∑ _s ∈ S, (2 : ℝ) := by
      apply sum_le_sum
      intro s hs
      have hdiff : |x (z s) - u| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hX (z s) (hAction s hs)])
      calc
        _ ≤ |sign * (h s * (x (z s) - u))| := le_abs_self _
        _ = |sign| * (|h s| * |x (z s) - u|) := by simp only [abs_mul]
        _ ≤ 1 * (1 * 2) := by gcongr; exact hSlope s (hSource s hs)
        _ = _ := by norm_num
    _ = 2 * (S.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hCard) (by norm_num)

/-- Equation (5), including both unmatched-source endpoint costs. -/
theorem delay_comparison {price threshold h : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) (x : ℕ → ℝ) (u : ℝ) {a b J : ℕ}
    (hab : a ≤ b) (hb : b ≤ T) (hPrice : ∀ k ≤ T, 0 ≤ price k)
    (hThreshold : ∀ s ≤ T, |h s| ≤ threshold s) (hCard : ∀ k ≤ T, (pending release k).card ≤ J)
    (hSlope : ∀ s ≤ T, |h s| ≤ 1) (hX : ∀ t ≤ T, |x t| ≤ 1) (hU : |u| ≤ 1) :
    (∑ t ∈ Icc a b, h t * (x t - u)) + (∑ k ∈ Ioc a b, price k * |x k - x (k - 1)|) ≤
      (∑ t ∈ Ico a b, deliveredGradient release h t * (x t - u)) +
      (∑ k ∈ Ioc a b, ((J : ℝ) + 1) * price k * |x k - x (k - 1)|) + 4 * (J : ℝ) := by
  have hpost := sum_score_le_card h x id u 1 T J (postponedSources release a b)
    ((card_le_card (postponed_subset_pending release a b)).trans (hCard b hb))
    (fun s hs ↦ by simp only [postponedSources, mem_filter, mem_Icc] at hs; omega)
    (fun s hs ↦ by simp only [postponedSources, mem_filter, mem_Icc, id_eq] at hs ⊢; omega)
    hSlope hX hU (by norm_num)
  have himp := sum_score_le_card h x (fun s ↦ release s - 1) u (-1) T J
    (importedSources release a b)
    ((card_le_card (imported_subset_pending release a b)).trans (hCard a (hab.trans hb)))
    (fun s hs ↦ by
      simp only [importedSources, deliveredSources, mem_filter, mem_range] at hs
      omega)
    (fun s hs ↦ by
      simp only [importedSources, deliveredSources, mem_filter, mem_range] at hs
      change release s - 1 ≤ T
      omega) hSlope hX hU (by norm_num)
  simp only [one_mul, id_eq] at hpost
  simp only [neg_one_mul, sum_neg_distrib] at himp
  have hlag := lag_cost_le rule x (a := a) (b := b) (J := J) hb hPrice hThreshold hCard
  have hmatched : (∑ s ∈ matchedSources release a b, h s * (x s - x (release s - 1))) =
      (∑ s ∈ matchedSources release a b, h s * (x s - u)) -
      ∑ s ∈ matchedSources release a b, h s * (x (release s - 1) - u) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    ring
  have hdelivered : (∑ t ∈ Ico a b, deliveredGradient release h t * (x t - u)) =
      (∑ s ∈ matchedSources release a b, h s * (x (release s - 1) - u)) +
      ∑ s ∈ importedSources release a b, h s * (x (release s - 1) - u) := by
    simp only [deliveredGradient, sum_mul]
    rw [sum_batches_eq_delivered rule (fun t s ↦ h s * (x t - u)) hb]
    exact sum_delivered_split rule _ hb
  have hmove : (∑ k ∈ Ioc a b, ((J : ℝ) + 1) * price k * |x k - x (k - 1)|) =
      (∑ k ∈ Ioc a b, (J : ℝ) * price k * |x k - x (k - 1)|) +
      ∑ k ∈ Ioc a b, price k * |x k - x (k - 1)| := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [sum_sources_split, hdelivered, hmove]
  linarith [hmatched]

/-- Equation (6) with an explicit local price ceiling and rounding-floor term. -/
theorem delay_energy_le {price threshold h : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) {a b J : ℕ} (hab : a ≤ b) (hb : b ≤ T)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hLocal : ∀ s ∈ Icc a b, price s ≤ M)
    (hPrice : ∀ k ≤ T, 0 ≤ price k) (hSlope : ∀ s ≤ T, |h s| ≤ 1)
    (hUpper : ∀ s ≤ T, threshold s ≤ 2 * (price s + |h s| + δ))
    (hCard : ∀ k ≤ T, (pending release k).card ≤ J) :
    (∑ t ∈ Ico a b, (deliveredGradient release h t ^ 2 +
      ((J : ℝ) + 1) * price (t + 1) * |deliveredGradient release h t|)) ≤
      (3 * (J : ℝ) + 2) * (∑ s ∈ Icc a b, (h s ^ 2 + price s * |h s| + δ * |h s|)) +
      (J : ℝ) * ((J : ℝ) + ((J : ℝ) + 1) * M) := by
  let weight (s : ℕ) := (J : ℝ) * h s ^ 2 + ((J : ℝ) + 1) * price (release s) * |h s|
  let energy (s : ℕ) := h s ^ 2 + price s * |h s| + δ * |h s|
  have hbatch : ∀ t ∈ Ico a b,
      deliveredGradient release h t ^ 2 +
        ((J : ℝ) + 1) * price (t + 1) * |deliveredGradient release h t| ≤
      ∑ s ∈ batch release t, weight s := by
    intro t ht
    have htT : t + 1 ≤ T := by simp only [mem_Ico] at ht; omega
    have htri : |deliveredGradient release h t| ≤ ∑ s ∈ batch release t, |h s| :=
      abs_sum_le_sum_abs _ _
    have hmul : 0 ≤ ((J : ℝ) + 1) * price (t + 1) :=
      mul_nonneg (by positivity) (hPrice _ htT)
    calc
      _ ≤ (J : ℝ) * (∑ s ∈ batch release t, h s ^ 2) +
          ((J : ℝ) + 1) * price (t + 1) * (∑ s ∈ batch release t, |h s|) :=
        add_le_add (deliveredGradient_square_le release h t J (hCard t (by omega)))
          (mul_le_mul_of_nonneg_left htri hmul)
      _ = _ := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro s hs
        have hr : release s = t + 1 := (mem_filter.mp hs).2
        simp [weight, hr]
  calc
    _ ≤ ∑ t ∈ Ico a b, ∑ s ∈ batch release t, weight s := sum_le_sum hbatch
    _ = (∑ s ∈ matchedSources release a b, weight s) +
        ∑ s ∈ importedSources release a b, weight s := by
      rw [sum_batches_eq_delivered rule (fun _ s ↦ weight s) hb]
      exact sum_delivered_split rule weight hb
    _ ≤ _ := by
      apply add_le_add
      · rw [mul_sum]
        calc
          _ ≤ ∑ s ∈ matchedSources release a b, (3 * (J : ℝ) + 2) * energy s := by
            apply sum_le_sum
            intro s hs
            have hsT : s ≤ T := by
              simp only [matchedSources, mem_filter, mem_Icc] at hs
              omega
            have he : h s ^ 2 ≤ energy s := by
              dsimp [energy]
              have hp : 0 ≤ price s * |h s| := mul_nonneg (hPrice s hsT) (abs_nonneg _)
              have hd : 0 ≤ δ * |h s| := mul_nonneg hδ (abs_nonneg _)
              linarith
            have hr := released_price_energy rule δ hsT (hUpper s hsT)
            calc
              weight s ≤ (J : ℝ) * energy s + ((J : ℝ) + 1) * (2 * energy s) := by
                unfold weight
                rw [mul_assoc]
                exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
                  (mul_le_mul_of_nonneg_left hr (by positivity))
              _ = _ := by ring
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro s hs _
            have hsT := (mem_Icc.mp hs).2.trans hb
            dsimp [energy]
            have hp := hPrice s hsT
            positivity
      · calc
          _ ≤ ∑ _s ∈ importedSources release a b, ((J : ℝ) + ((J : ℝ) + 1) * M) := by
            apply sum_le_sum
            intro s hs
            have hSource : s ≤ T := by
              simp only [importedSources, deliveredSources, mem_filter, mem_range] at hs
              omega
            have hIn : release s ∈ Icc a b := by
              simp only [importedSources, deliveredSources, mem_filter, mem_range, mem_Icc] at hs ⊢
              omega
            have hAbs := hSlope s hSource
            have hSquare : h s ^ 2 ≤ 1 := by
              rw [← sq_abs]
              nlinarith [abs_nonneg (h s)]
            have hp : price (release s) * |h s| ≤ M :=
              (mul_le_mul (hLocal _ hIn) hAbs (abs_nonneg _) hM).trans_eq (mul_one _)
            unfold weight
            rw [mul_assoc]
            exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hSquare (by positivity))
              (mul_le_mul_of_nonneg_left hp (by positivity))
          _ ≤ _ := by
            simp only [sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast
              (card_le_card (imported_subset_pending release a b)).trans (hCard a (hab.trans hb))

/-- Boundary-local form of Equation (6), using only prices and energy strictly after `a`. -/
theorem delay_internal_energy_le {price threshold h : ℕ → ℝ} {T : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release) {a b J : ℕ} (hab : a ≤ b) (hb : b ≤ T)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hLocal : ∀ s ∈ Ioc a b, price s ≤ M)
    (hPrice : ∀ k ≤ T, 0 ≤ price k) (hSlope : ∀ s ≤ T, |h s| ≤ 1)
    (hUpper : ∀ s ≤ T, threshold s ≤ 2 * (price s + |h s| + δ))
    (hCard : ∀ k ≤ T, (pending release k).card ≤ J) :
    (∑ t ∈ Ico a b, (deliveredGradient release h t ^ 2 +
      ((J : ℝ) + 1) * price (t + 1) * |deliveredGradient release h t|)) ≤
      (3 * (J : ℝ) + 2) * (∑ s ∈ Ioc a b, (h s ^ 2 + price s * |h s| + δ * |h s|)) +
      2 * (J : ℝ) * ((J : ℝ) + ((J : ℝ) + 1) * M) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [Ico_self, Ioc_self, sum_empty, mul_zero, zero_add]
    positivity
  have ha : a + 1 ≤ b := hlt
  have hIcc : Icc (a + 1) b = Ioc a b := by
    ext s
    simp only [mem_Icc, mem_Ioc]
    omega
  have htail := delay_energy_le rule (a := a + 1) (b := b) ha hb hδ hM
    (by rw [hIcc]; exact hLocal) hPrice hSlope hUpper hCard
  rw [hIcc] at htail
  have hbound := deliveredGradient_bound release h a J
    (fun s hs ↦ hSlope s (hs.trans (ha.trans hb |> Nat.le_of_succ_le)))
    (hCard a (ha.trans hb |> Nat.le_of_succ_le))
  have hp := hLocal (a + 1) (mem_Ioc.mpr ⟨by omega, ha⟩)
  have hfirst : deliveredGradient release h a ^ 2 +
      ((J : ℝ) + 1) * price (a + 1) * |deliveredGradient release h a| ≤
      (J : ℝ) * ((J : ℝ) + ((J : ℝ) + 1) * M) := by
    have hsq : deliveredGradient release h a ^ 2 ≤ (J : ℝ) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (deliveredGradient release h a)]
    have hm : price (a + 1) * |deliveredGradient release h a| ≤ M * (J : ℝ) :=
      mul_le_mul hp hbound (abs_nonneg _) hM
    have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (J : ℝ) + 1)
    rw [← mul_assoc] at hm'
    nlinarith
  have hsplit : Ico a b = insert a (Ico (a + 1) b) := by
    ext s
    simp only [mem_Ico, mem_insert]
    omega
  rw [hsplit, sum_insert (by simp)]
  linarith

end MovementRegret.DelayedMovement
