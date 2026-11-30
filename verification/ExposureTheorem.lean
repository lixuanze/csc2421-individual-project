import ExposureTransfer
import MemoryAccounting

/-!
# Conditional exposure-only memory regret

A single scalar trajectory satisfying the interval-local movement inequalities
for the full schedule also satisfies every cut certificate. The extra dependence
on future windows is the sum of absolute diagonal slopes on exposed rounds.
-/

open Finset

namespace MovementRegret.ExposureTheorem

open MemoryAccounting ExposureTransfer

/-- Hitting regret plus the movements internal to the indicated interval. -/
def movementScore (price : ℕ → ℕ) (x h : ℕ → ℝ) (u : ℝ) (a b : ℕ) : ℝ :=
  (∑ t ∈ Icc a b, h t * (x t - u)) +
    ∑ s ∈ Ioc a b, (price s : ℝ) * |x s - x (s - 1)|

/-- Incoming-price energy indexed by the internal edges of an interval. -/
def internalEnergy (price : ℕ → ℕ) (h : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ s ∈ Ioc a b, ((h s) ^ 2 + (price s : ℝ) * |h s|)

/-- One fixed trajectory satisfies these movement inequalities on all intervals. -/
def HasLocalMovementBound (price : ℕ → ℕ) (x h : ℕ → ℝ) (T : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ a b u, a ≤ b → b ≤ T → |u| ≤ 1 →
    movementScore price x h u a b ≤
      C * (1 + (((Icc a b).sup price : ℕ) : ℝ) + Real.sqrt (internalEnergy price h a b))

/-- A future window can reference the round, including at its old endpoint. -/
def futureExposed (memory : ℕ → ℕ) (b T s : ℕ) : Prop :=
  ∃ t ∈ Ioc b T, t - memory t ≤ s

open scoped Classical in
/-- Absolute diagonal slopes on the exposed part of the scored interval. -/
noncomputable def exposedSlopes (memory : ℕ → ℕ) (h : ℕ → ℝ) (a b T : ℕ) : ℝ :=
  ∑ t ∈ Icc a b, if futureExposed memory b T t then |h t| else 0

/-- Exact cut debit, retained energy and incoming coordinates of the original interval. -/
noncomputable def cutCertificate (memory : ℕ → ℕ) (h : ℕ → ℝ) (cuts : Finset ℕ)
    (a b T M : ℕ) : ℝ :=
  1 + (M : ℝ) + Real.sqrt (internalEnergy (retainedCoeff memory T cuts) h a b) +
    2 * (∑ s ∈ ((Ioc a b).filter fun s ↦ s ∈ cuts), (intervalCoeff memory a b s : ℝ)) +
    4 * (incomingCount memory a b : ℝ)

/-- Upper bound on the number of bands, counting the prefix and the low exposed band. -/
def bandBudget (T : ℕ) : ℕ := Nat.log2 ((T + 1) ^ 2) + 3

private lemma internalEnergy_nonneg (price : ℕ → ℕ) (h : ℕ → ℝ) (a b : ℕ) :
    0 ≤ internalEnergy price h a b := by
  unfold internalEnergy
  exact sum_nonneg (fun _ _ ↦ by positivity)

private lemma displacement_le {x : ℕ → ℝ} (hx : ∀ s, |x s| ≤ 1) (s : ℕ) :
    |x s - x (s - 1)| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [hx s, hx (s - 1)])

private lemma diagonal_abs_le {x h : ℕ → ℝ} {u : ℝ} (hx : ∀ s, |x s| ≤ 1)
    (hu : |u| ≤ 1) (s : ℕ) : |h s * (x s - u)| ≤ 2 * |h s| := by
  have hd := (abs_sub (x s) u).trans (show |x s| + |u| ≤ 2 by linarith [hx s])
  rw [abs_mul, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

private lemma diagonal_sum_bounds {x h : ℕ → ℝ} {u : ℝ} (hx : ∀ s, |x s| ≤ 1)
    (hu : |u| ≤ 1) (S : Finset ℕ) :
    -(2 * (∑ s ∈ S, |h s|)) ≤ ∑ s ∈ S, h s * (x s - u) ∧
      (∑ s ∈ S, h s * (x s - u)) ≤ 2 * ∑ s ∈ S, |h s| := by
  have h := diagonal_abs_le (h := h) hx hu
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact sum_le_sum (fun s _ ↦ (neg_le_neg (h s)).trans (neg_abs_le _))
  · rw [Finset.mul_sum]
    exact sum_le_sum (fun s _ ↦ (le_abs_self _).trans (h s))

private lemma slope_sq_le_abs {h : ℕ → ℝ} (hslope : ∀ s, |h s| ≤ 1) (s : ℕ) :
    (h s) ^ 2 ≤ |h s| := by
  have hm := mul_le_mul_of_nonneg_left (hslope s) (abs_nonneg (h s))
  rwa [mul_one, ← pow_two, sq_abs] at hm

private lemma cap_energy_le {price : ℕ → ℕ} {h : ℕ → ℝ} (hslope : ∀ s, |h s| ≤ 1)
    {l r U : ℕ} (hcap : ∀ s ∈ Icc l r, price s ≤ U) :
    internalEnergy price h l r ≤ (1 + (U : ℝ)) * ∑ s ∈ Icc l r, |h s| := by
  unfold internalEnergy
  rw [Finset.mul_sum]
  exact (sum_le_sum (fun s hs ↦ by
    have hU : (price s : ℝ) ≤ U := by
      exact_mod_cast hcap s (mem_Icc.mpr ⟨(mem_Ioc.mp hs).1.le, (mem_Ioc.mp hs).2⟩)
    have hm := mul_le_mul_of_nonneg_right hU (abs_nonneg (h s))
    linarith [slope_sq_le_abs hslope s])).trans
    (sum_le_sum_of_subset_of_nonneg Ioc_subset_Icc_self (fun _ _ _ ↦ by positivity))

private lemma exposure_mono (memory : ℕ → ℕ) (b T : ℕ) {s v : ℕ} (hsv : s ≤ v)
    (hs : futureExposed memory b T s) : futureExposed memory b T v := by
  obtain ⟨t, ht, hstart⟩ := hs
  exact ⟨t, ht, hstart.trans hsv⟩

private lemma unexposed_future_zero {memory : ℕ → ℕ} {b T s : ℕ}
    (hlegal : ∀ t, memory t ≤ t) (hsb : s ≤ b) (hnot : ¬ futureExposed memory b T s) :
    futureCoeff memory b T s = 0 := by
  unfold futureCoeff
  apply sum_eq_zero
  intro t ht
  have ht' := (mem_Ioc.mp ht).1
  have hstart : s < t - memory t := lt_of_not_ge (fun h ↦ hnot ⟨t, ht, h⟩)
  have hleg := hlegal t
  omega

private lemma future_le_horizon {memory : ℕ → ℕ} {b T s : ℕ}
    (hlegal : ∀ t, memory t ≤ t) : futureCoeff memory b T s ≤ (T + 1) ^ 2 := by
  unfold futureCoeff
  calc
    _ ≤ ∑ _ ∈ Ioc b T, (T + 1) := sum_le_sum (fun t ht ↦ by
      have hleg := hlegal t
      have hT := (mem_Ioc.mp ht).2
      omega)
    _ = (Ioc b T).card * (T + 1) := by simp
    _ ≤ (T + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by rw [Nat.card_Ioc]; omega)

private lemma log2_nondec {n p : ℕ} (hnp : n ≤ p) : n.log2 ≤ p.log2 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hp : p ≠ 0 := by omega
    exact (Nat.le_log2 hp).mpr (((Nat.le_log2 hn).mp le_rfl).trans hnp)

open scoped Classical in
private noncomputable def band (memory : ℕ → ℕ) (b T W s : ℕ) : ℕ :=
  if futureExposed memory b T s then
    if futureCoeff memory b T s < W then 1 else (futureCoeff memory b T s / W).log2 + 2
  else 0

private lemma band_mono (memory : ℕ → ℕ) (b T W : ℕ) :
    Monotone (band memory b T W) := by
  classical
  intro s v hsv
  have hfuture := futureCoeff_mono memory b T hsv
  unfold band
  by_cases hs : futureExposed memory b T s
  · have hv := exposure_mono memory b T hsv hs
    rw [if_pos hs, if_pos hv]
    by_cases hlow : futureCoeff memory b T s < W
    · rw [if_pos hlow]
      split <;> omega
    · rw [if_neg hlow, if_neg (show ¬ futureCoeff memory b T v < W by omega)]
      exact Nat.add_le_add_right (log2_nondec (Nat.div_le_div_right hfuture)) _
  · rw [if_neg hs]
    exact Nat.zero_le _

private lemma band_lt_budget {memory : ℕ → ℕ} {b T W s : ℕ}
    (hlegal : ∀ t, memory t ≤ t) : band memory b T W s < bandBudget T := by
  classical
  unfold band bandBudget
  split
  · split
    · omega
    · have h := log2_nondec ((Nat.div_le_self (futureCoeff memory b T s) W).trans
        (future_le_horizon hlegal))
      omega
  · omega

private lemma band_zero_unexposed {memory : ℕ → ℕ} {b T W s : ℕ}
    (hz : band memory b T W s = 0) : ¬ futureExposed memory b T s := by
  classical
  intro hs
  rw [band, if_pos hs] at hz
  split at hz <;> omega

private lemma band_nonzero_exposed {memory : ℕ → ℕ} {b T W s : ℕ}
    (hz : band memory b T W s ≠ 0) : futureExposed memory b T s := by
  classical
  by_contra hs
  exact hz (by simp [band, hs])

private lemma low_band_lt {memory : ℕ → ℕ} {b T W s : ℕ}
    (hb : band memory b T W s = 1) : futureCoeff memory b T s < W := by
  classical
  unfold band at hb
  split at hb
  · split at hb <;> omega
  · omega

private lemma high_band_range {memory : ℕ → ℕ} {b T W s j : ℕ}
    (hW : 0 < W) (hj : 2 ≤ j) (hb : band memory b T W s = j) :
    W * 2 ^ (j - 2) ≤ futureCoeff memory b T s ∧
      futureCoeff memory b T s < 2 * (W * 2 ^ (j - 2)) := by
  classical
  unfold band at hb
  split at hb
  · split at hb
    · omega
    · rename_i hs
      let n := futureCoeff memory b T s / W
      have hn : 0 < n := by
        dsimp [n]
        exact Nat.div_pos (by omega) hW
      have hl : n.log2 = j - 2 := by dsimp [n]; omega
      have hlo := (Nat.le_log2 (show n ≠ 0 by omega)).mp (show j - 2 ≤ n.log2 by omega)
      have hhi := (Nat.log2_lt (show n ≠ 0 by omega)).mp (show n.log2 < j - 2 + 1 by omega)
      dsimp [n] at hlo hhi
      have hlo' := (Nat.le_div_iff_mul_le hW).mp hlo
      have hhi' := (Nat.div_lt_iff_lt_mul hW).mp hhi
      rw [Nat.pow_succ] at hhi'
      exact ⟨by simpa [Nat.mul_comm] using hlo',
        by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hhi'⟩
  · omega

private def fiber (label : ℕ → ℕ) (a b j : ℕ) : Finset ℕ :=
  (Icc a b).filter (fun s ↦ label s = j)

private lemma mem_fiber {label : ℕ → ℕ} {a b j s : ℕ} :
    s ∈ fiber label a b j ↔ (a ≤ s ∧ s ≤ b) ∧ label s = j := by
  simp [fiber]

private lemma fiber_interval {label : ℕ → ℕ} {a b j : ℕ}
    (hmono : Monotone label) (hne : (fiber label a b j).Nonempty) :
    fiber label a b j = Icc ((fiber label a b j).min' hne) ((fiber label a b j).max' hne) := by
  let F := fiber label a b j
  have hl := mem_fiber.mp (min'_mem F hne)
  have hr := mem_fiber.mp (max'_mem F hne)
  ext t
  rw [mem_Icc]
  constructor
  · intro ht
    exact ⟨min'_le F t ht, le_max' F t ht⟩
  · intro ht
    have hlow := hmono ht.1
    have hhigh := hmono ht.2
    exact mem_fiber.mpr ⟨⟨hl.1.1.trans ht.1, ht.2.trans hr.1.2⟩,
      le_antisymm (hhigh.trans_eq hr.2) (hl.2.symm.trans_le hlow)⟩

private lemma fiber_kept_edges {label : ℕ → ℕ} {a b j l r : ℕ}
    (hlr : l ≤ r) (hF : fiber label a b j = Icc l r) :
    (fiber label a b j).filter (fun s ↦ a < s ∧ label (s - 1) = label s) = Ioc l r := by
  have hl_mem : l ∈ fiber label a b j := by rw [hF]; exact mem_Icc.mpr ⟨le_rfl, hlr⟩
  have hal := (mem_fiber.mp hl_mem).1.1
  ext s
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hs, has, hsame⟩
    have hs_lr := mem_Icc.mp (hF ▸ hs)
    have hlt : l < s := by
      by_contra! h
      have hpred : s - 1 ∈ fiber label a b j := mem_fiber.mpr
        ⟨⟨by omega, (Nat.sub_le s 1).trans (mem_fiber.mp hs).1.2⟩,
          hsame.trans (mem_fiber.mp hs).2⟩
      have hp := (mem_Icc.mp (hF ▸ hpred)).1
      omega
    exact ⟨hlt, hs_lr.2⟩
  · rintro ⟨hls, hsr⟩
    have hs : s ∈ fiber label a b j := by rw [hF]; exact mem_Icc.mpr ⟨hls.le, hsr⟩
    have hp : s - 1 ∈ fiber label a b j := by
      rw [hF]
      exact mem_Icc.mpr ⟨by omega, (Nat.sub_le s 1).trans hsr⟩
    exact ⟨hs, by omega, (mem_fiber.mp hp).2.trans (mem_fiber.mp hs).2.symm⟩

/-- Reassemble the intervals of a monotone finite-valued label. Each label change costs at most B. -/
private lemma aggregate_bands (label : ℕ → ℕ) (diag move weight : ℕ → ℝ)
    {a b K : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmono : Monotone label) (hlabel : ∀ s ∈ Icc a b, label s < K)
    (hmotion : ∀ s ∈ Ioc a b, move s ≤ B)
    (hband : ∀ j ∈ range K, ∀ l r, l ≤ r → fiber label a b j = Icc l r →
      (∑ t ∈ Icc l r, diag t) + (∑ s ∈ Ioc l r, move s) ≤
        A + ∑ t ∈ Icc l r, weight t) :
    (∑ t ∈ Icc a b, diag t) + (∑ s ∈ Ioc a b, move s) ≤
      (K : ℝ) * A + (∑ t ∈ Icc a b, weight t) + (K : ℝ) * B := by
  classical
  let J := (Ioc a b).filter (fun s ↦ label (s - 1) ≠ label s)
  let kept := (Ioc a b).filter (fun s ↦ label (s - 1) = label s)
  have hJ : J.card ≤ K := by
    rw [← card_range K]
    apply card_le_card_of_injOn label
    · intro s hs
      exact mem_range.mpr (hlabel s (Ioc_subset_Icc_self (mem_filter.mp hs).1))
    · intro s hs t ht heq
      have hstrict {v w : ℕ} (hw : w ∈ J) (hvw : v < w) : label v < label w := by
        have hlt := hmono (show v ≤ w - 1 by omega)
        have hne := (mem_filter.mp hw).2
        exact hlt.trans_lt (lt_of_le_of_ne (hmono (Nat.sub_le w 1)) hne)
      rcases lt_trichotomy s t with hst | hst | hts
      · exact False.elim ((hstrict ht hst).ne heq)
      · exact hst
      · exact False.elim ((hstrict hs hts).ne heq.symm)
  have hpay : (∑ s ∈ J, move s) ≤ (K : ℝ) * B := by
    calc
      _ ≤ ∑ _ ∈ J, B := sum_le_sum (fun s hs ↦ hmotion s (mem_filter.mp hs).1)
      _ = (J.card : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) hB
  have hsplit : (∑ s ∈ Ioc a b, move s) =
      (∑ s ∈ kept, move s) + (∑ s ∈ J, move s) := by
    exact (sum_filter_add_sum_filter_not (Ioc a b) (fun s ↦ label (s - 1) = label s)
      move).symm
  let g := fun t ↦ diag t + if a < t ∧ label (t - 1) = label t then move t else 0
  have hkept : (Icc a b).filter (fun s ↦ a < s ∧ label (s - 1) = label s) = kept := by
    ext s
    dsimp [kept]
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  have hgsum : (∑ t ∈ Icc a b, g t) =
      (∑ t ∈ Icc a b, diag t) + (∑ s ∈ kept, move s) := by
    simp_rw [g, sum_add_distrib, ← sum_filter, hkept]
  have hmaps : ∀ s ∈ Icc a b, label s ∈ range K :=
    fun s hs ↦ mem_range.mpr (hlabel s hs)
  have hfiber : ∀ j ∈ range K, (∑ t ∈ fiber label a b j, g t) ≤
      A + ∑ t ∈ fiber label a b j, weight t := by
    intro j hj
    by_cases hne : (fiber label a b j).Nonempty
    · let F := fiber label a b j
      let l := F.min' hne
      let r := F.max' hne
      have hlr : l ≤ r := min'_le F r (max'_mem F hne)
      have hF : F = Icc l r := fiber_interval hmono hne
      have hg : (∑ t ∈ F, g t) =
          (∑ t ∈ Icc l r, diag t) + ∑ s ∈ Ioc l r, move s := by
        simp_rw [g, sum_add_distrib, ← sum_filter]
        rw [show F = fiber label a b j from rfl, fiber_kept_edges hlr hF, ← hF]
      change (∑ t ∈ F, g t) ≤ A + ∑ t ∈ F, weight t
      rw [hg, hF]
      exact hband j hj l r hlr hF
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp [hA]
  have hsums : (∑ t ∈ Icc a b, g t) ≤ (K : ℝ) * A + ∑ t ∈ Icc a b, weight t := by
    calc
      _ = ∑ j ∈ range K, ∑ t ∈ fiber label a b j, g t :=
        (sum_fiberwise_of_maps_to hmaps g).symm
      _ ≤ ∑ j ∈ range K, (A + ∑ t ∈ fiber label a b j, weight t) :=
        sum_le_sum hfiber
      _ = _ := by
        rw [sum_add_distrib, show (∑ _ ∈ range K, A) = (K : ℝ) * A by simp,
          show (∑ j ∈ range K, ∑ t ∈ fiber label a b j, weight t) =
            ∑ t ∈ Icc a b, weight t from sum_fiberwise_of_maps_to hmaps weight]
  rw [hgsum] at hsums
  rw [hsplit]
  linarith

private def clippedCap (memory : ℕ → ℕ) (a b : ℕ) : ℕ :=
  (Ioc a b).sup (intervalCoeff memory a b)

private def clippedScale (memory : ℕ → ℕ) (a b : ℕ) : ℕ :=
  1 + incomingCount memory a b + clippedCap memory a b

private def cutEdges (a b : ℕ) (cuts : Finset ℕ) : Finset ℕ :=
  (Ioc a b).filter (fun s ↦ s ∈ cuts)

private lemma clipped_le_cap (memory : ℕ → ℕ) {a b s : ℕ} (hs : s ∈ Icc a b) :
    intervalCoeff memory a b s ≤ clippedCap memory a b := by
  by_cases ha : a = s
  · subst s
    unfold intervalCoeff
    simp
  · exact le_sup (mem_Ioc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hs).1 ha, (mem_Icc.mp hs).2⟩)

private lemma clippedScale_le_certificate (memory : ℕ → ℕ) (h : ℕ → ℝ) (cuts : Finset ℕ)
    {a b T M : ℕ} (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hM : ∀ s ∈ Icc a b, s ∉ cuts → fullCoeff memory T s ≤ M) :
    (clippedScale memory a b : ℝ) ≤ cutCertificate memory h cuts a b T M := by
  classical
  let cutMass := ∑ s ∈ cutEdges a b cuts, intervalCoeff memory a b s
  have hcap : clippedCap memory a b ≤ M + cutMass := by
    apply Finset.sup_le
    intro s hs
    by_cases hcut : s ∈ cuts
    · have h : intervalCoeff memory a b s ≤ cutMass := single_le_sum
        (fun t _ ↦ Nat.zero_le (intervalCoeff memory a b t))
        (mem_filter.mpr ⟨hs, hcut⟩ : s ∈ cutEdges a b cuts)
      omega
    · have h := (intervalCoeff_le_fullCoeff memory (a := a) hbT hlegal).trans
        (hM s (Ioc_subset_Icc_self hs) hcut)
      omega
  have hcast : (clippedCap memory a b : ℝ) ≤
      (M : ℝ) + ∑ s ∈ cutEdges a b cuts, (intervalCoeff memory a b s : ℝ) := by
    exact_mod_cast hcap
  have hnonneg : 0 ≤ ∑ s ∈ cutEdges a b cuts, (intervalCoeff memory a b s : ℝ) :=
    sum_nonneg fun _ _ ↦ by positivity
  unfold clippedScale cutCertificate
  push_cast
  change 1 + (incomingCount memory a b : ℝ) + (clippedCap memory a b : ℝ) ≤
    1 + (M : ℝ) + Real.sqrt _ + 2 * (∑ s ∈ cutEdges a b cuts,
      (intervalCoeff memory a b s : ℝ)) + 4 * (incomingCount memory a b : ℝ)
  linarith [Real.sqrt_nonneg (internalEnergy (retainedCoeff memory T cuts) h a b),
    show 0 ≤ (incomingCount memory a b : ℝ) by positivity]

private lemma full_le_scale_plus_future (memory : ℕ → ℕ) {a b T s : ℕ}
    (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t) (hs : s ∈ Icc a b) :
    fullCoeff memory T s + 1 ≤ clippedScale memory a b + futureCoeff memory b T s := by
  obtain ⟨has, hsb⟩ := mem_Icc.mp hs
  rw [coefficient_split memory has hsb hbT hlegal]
  unfold clippedScale
  have hc := clipped_le_cap memory hs
  have hi := inherited_le_incoming memory (b := b) has hlegal
  omega

private lemma sqrt_add_le_sqrt_add {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · have hcross := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

private lemma score_mono {P Q : ℕ → ℕ} (x h : ℕ → ℝ) (u : ℝ) {l r : ℕ}
    (hpq : ∀ s ∈ Ioc l r, P s ≤ Q s) :
    movementScore P x h u l r ≤ movementScore Q x h u l r := by
  unfold movementScore
  apply add_le_add_left
  apply sum_le_sum
  intro s hs
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpq s hs) (abs_nonneg _)

private lemma prefix_energy_bound (memory : ℕ → ℕ) (h : ℕ → ℝ) (cuts : Finset ℕ)
    {a b T l r : ℕ} (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hslope : ∀ s, |h s| ≤ 1)
    (hsub : Ioc l r ⊆ Ioc a b)
    (hnone : ∀ s ∈ Ioc l r, futureCoeff memory b T s = 0) :
    Real.sqrt (internalEnergy (fullCoeff memory T) h l r) ≤
      Real.sqrt (internalEnergy (retainedCoeff memory T cuts) h a b) +
        (1 + (incomingCount memory a b : ℝ) +
          ∑ s ∈ cutEdges a b cuts, (intervalCoeff memory a b s : ℝ)) / 2 := by
  let base := internalEnergy (retainedCoeff memory T cuts) h a b
  let lost := ∑ s ∈ cutEdges l r cuts, (fullCoeff memory T s : ℝ) * |h s|
  have hh : internalEnergy (fullCoeff memory T) h l r =
      internalEnergy (retainedCoeff memory T cuts) h l r + lost := by
    unfold internalEnergy
    rw [show lost = ∑ s ∈ Ioc l r, if s ∈ cuts then (fullCoeff memory T s : ℝ) * |h s|
        else 0 by rw [← sum_filter]; rfl, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases hs : s ∈ cuts <;> simp [retainedCoeff, hs]
  have hsubEnergy : internalEnergy (retainedCoeff memory T cuts) h l r ≤ base :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
  have hsn : (cutEdges l r cuts) ⊆ cutEdges a b cuts := by
    intro s hs
    exact mem_filter.mpr ⟨hsub (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩
  have hlost := unexposed_cut_energy memory h (cutEdges l r cuts) hbT hlegal
    (fun s hs ↦ mem_Ioc.mp (hsub (mem_filter.mp hs).1))
    (fun s hs ↦ hnone s (mem_filter.mp hs).1) (fun s _ ↦ hslope s)
  have hcut_le : (∑ s ∈ cutEdges l r cuts, (intervalCoeff memory a b s : ℝ)) ≤
      ∑ s ∈ cutEdges a b cuts, (intervalCoeff memory a b s : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsn (fun _ _ _ ↦ by positivity)
  calc
    _ ≤ Real.sqrt (base + lost) := by
      rw [hh]
      exact Real.sqrt_le_sqrt (add_le_add_right hsubEnergy _)
    _ ≤ Real.sqrt base + Real.sqrt lost :=
      sqrt_add_le_sqrt_add (internalEnergy_nonneg _ _ _ _) (sum_nonneg fun _ _ ↦ by positivity)
    _ ≤ _ := add_le_add_left (hlost.trans (by linarith)) _

private lemma prefix_score_le (memory : ℕ → ℕ) (x h : ℕ → ℝ) (cuts : Finset ℕ)
    {a b T M l r : ℕ} {C u : ℝ} (hC : 0 ≤ C)
    (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t) (hslope : ∀ s, |h s| ≤ 1)
    (hmov : HasLocalMovementBound (fullCoeff memory T) x h T C)
    (hu : |u| ≤ 1) (hlr : l ≤ r) (hsub : Icc l r ⊆ Icc a b)
    (hM : ∀ s ∈ Icc a b, s ∉ cuts → fullCoeff memory T s ≤ M)
    (hnone : ∀ s ∈ Icc l r, ¬ futureExposed memory b T s) :
    movementScore (intervalCoeff memory a b) x h u l r ≤
      2 * C * cutCertificate memory h cuts a b T M := by
  have hleft : a ≤ l := (mem_Icc.mp (hsub (mem_Icc.mpr ⟨le_rfl, hlr⟩))).1
  have hright : r ≤ b := (mem_Icc.mp (hsub (mem_Icc.mpr ⟨hlr, le_rfl⟩))).2
  have hinside : Ioc l r ⊆ Ioc a b := Ioc_subset_Ioc hleft hright
  have hzero : ∀ s ∈ Icc l r, futureCoeff memory b T s = 0 :=
    fun s hs ↦ unexposed_future_zero hlegal (mem_Icc.mp (hsub hs)).2 (hnone s hs)
  have hcap : (Icc l r).sup (fullCoeff memory T) + 1 ≤ clippedScale memory a b := by
    have hbound : (Icc l r).sup (fullCoeff memory T) ≤ clippedScale memory a b - 1 := by
      apply Finset.sup_le
      intro s hs
      have hfull := full_le_scale_plus_future memory hbT hlegal (hsub hs)
      rw [hzero s hs, Nat.add_zero] at hfull
      omega
    have hScale : 1 ≤ clippedScale memory a b := by unfold clippedScale; omega
    omega
  have hcapR : 1 + ((Icc l r).sup (fullCoeff memory T) : ℕ) ≤
      (clippedScale memory a b : ℝ) := by exact_mod_cast (by omega : 1 +
      (Icc l r).sup (fullCoeff memory T) ≤ clippedScale memory a b)
  have hscale := clippedScale_le_certificate memory h cuts hbT hlegal hM
  have henergy := prefix_energy_bound memory h cuts hbT hlegal hslope hinside
    (fun s hs ↦ hzero s (Ioc_subset_Icc_self hs))
  have hE : Real.sqrt (internalEnergy (fullCoeff memory T) h l r) ≤
      cutCertificate memory h cuts a b T M := by
    have hmass : 0 ≤ ∑ s ∈ cutEdges a b cuts, (intervalCoeff memory a b s : ℝ) :=
      sum_nonneg (fun _ _ ↦ by positivity)
    unfold cutCertificate
    change _ ≤ 1 + (M : ℝ) + Real.sqrt _ + 2 * (∑ s ∈ cutEdges a b cuts,
      (intervalCoeff memory a b s : ℝ)) + 4 * (incomingCount memory a b : ℝ)
    linarith [show 0 ≤ (M : ℝ) by positivity, show 0 ≤ (incomingCount memory a b : ℝ) by positivity]
  calc
    _ ≤ movementScore (fullCoeff memory T) x h u l r := score_mono x h u
      (fun _ _ ↦ intervalCoeff_le_fullCoeff memory hbT hlegal)
    _ ≤ C * (1 + ((Icc l r).sup (fullCoeff memory T) : ℕ) +
        Real.sqrt (internalEnergy (fullCoeff memory T) h l r)) :=
      hmov.2 l r u hlr (hright.trans hbT) hu
    _ ≤ 2 * C * cutCertificate memory h cuts a b T M := by
      have h := mul_le_mul_of_nonneg_left (add_le_add (hcapR.trans hscale) hE) hC
      linarith

private lemma cap_bound_root {P : ℕ → ℕ} {h : ℕ → ℝ} {l r L U : ℕ}
    (hslope : ∀ s, |h s| ≤ 1) (hLU : 1 + U ≤ 4 * L)
    (hcap : ∀ s ∈ Icc l r, P s ≤ U) :
    Real.sqrt (internalEnergy P h l r) ≤
      2 * Real.sqrt ((L : ℝ) * ∑ s ∈ Icc l r, |h s|) := by
  let S := ∑ s ∈ Icc l r, |h s|
  have hS : 0 ≤ S := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hLU' : 1 + (U : ℝ) ≤ 4 * (L : ℝ) := by exact_mod_cast hLU
  have hbound : internalEnergy P h l r ≤ 4 * ((L : ℝ) * S) := by
    calc
      _ ≤ (1 + (U : ℝ)) * S := cap_energy_le hslope hcap
      _ ≤ (4 * (L : ℝ)) * S := mul_le_mul_of_nonneg_right hLU' hS
      _ = _ := by ring
  have h := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num] at h
  exact h

private lemma exposed_low_score {P Q : ℕ → ℕ} {x h : ℕ → ℝ} {l r T W : ℕ} {C u : ℝ}
    (hC : 1 ≤ C) (hW : 0 < W) (hlr : l ≤ r) (hrT : r ≤ T) (hu : |u| ≤ 1)
    (hslope : ∀ s, |h s| ≤ 1)
    (hmov : HasLocalMovementBound P x h T C)
    (hcap : ∀ s ∈ Icc l r, P s ≤ 2 * W) (hQP : ∀ s ∈ Ioc l r, Q s ≤ P s) :
    movementScore Q x h u l r ≤ 16 * C * ((W : ℝ) + ∑ s ∈ Icc l r, |h s|) := by
  let S := ∑ s ∈ Icc l r, |h s|
  have hS : 0 ≤ S := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hWr : 1 ≤ (W : ℝ) := by exact_mod_cast hW
  have hcapR : ((Icc l r).sup P : ℕ) ≤ 2 * W := Finset.sup_le hcap
  have hcapR' : (((Icc l r).sup P : ℕ) : ℝ) ≤ 2 * (W : ℝ) := by exact_mod_cast hcapR
  have hroot := cap_bound_root (L := W) hslope (by omega : 1 + 2 * W ≤ 4 * W) hcap
  have hroot' : Real.sqrt (internalEnergy P h l r) ≤ (W : ℝ) + S :=
    hroot.trans (by linarith [sqrt_product_le_average (show 0 ≤ (W : ℝ) by positivity) hS])
  calc
    _ ≤ movementScore P x h u l r := score_mono x h u hQP
    _ ≤ C * (1 + ((Icc l r).sup P : ℕ) + Real.sqrt (internalEnergy P h l r)) :=
      hmov.2 l r u hlr hrT hu
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left
        (show 1 + (((Icc l r).sup P : ℕ) : ℝ) + Real.sqrt (internalEnergy P h l r) ≤
          16 * ((W : ℝ) + S) by linarith) (show 0 ≤ C by linarith)
      linarith

private lemma exposed_high_score {P Q : ℕ → ℕ} {x h : ℕ → ℝ} {l r T W L : ℕ}
    {C u : ℝ} (hC : 1 ≤ C) (hW : 0 < W) (hWL : W ≤ L) (hlr : l ≤ r)
    (hrT : r ≤ T) (hu : |u| ≤ 1) (hx : ∀ s, |x s| ≤ 1) (hslope : ∀ s, |h s| ≤ 1)
    (hmov : HasLocalMovementBound P x h T C)
    (hcap : ∀ s ∈ Icc l r, P s ≤ 3 * L)
    (hlower : ∀ s ∈ Ioc l r, L ≤ P s) (hclip : ∀ s ∈ Ioc l r, Q s ≤ W) :
    movementScore Q x h u l r ≤ 16 * C * ((W : ℝ) + ∑ s ∈ Icc l r, |h s|) := by
  let S := ∑ s ∈ Icc l r, |h s|
  let diag := ∑ s ∈ Icc l r, h s * (x s - u)
  let V := ∑ s ∈ Ioc l r, |x s - x (s - 1)|
  have hS : 0 ≤ S := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hL : 0 < L := hW.trans_le hWL
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hcapR : (((Icc l r).sup P : ℕ) : ℝ) ≤ 3 * (L : ℝ) := by
    exact_mod_cast (Finset.sup_le hcap : (Icc l r).sup P ≤ 3 * L)
  have hroot := cap_bound_root (L := L) hslope (by omega : 1 + 3 * L ≤ 4 * L) hcap
  have hclipped : movementScore Q x h u l r ≤ diag + (W : ℝ) * V := by
    unfold movementScore
    apply add_le_add_left
    unfold V
    rw [Finset.mul_sum]
    exact sum_le_sum (fun s hs ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hclip s hs) (abs_nonneg _))
  have hlower' : diag + (L : ℝ) * V ≤ movementScore P x h u l r := by
    unfold movementScore
    apply add_le_add_left
    unfold V
    rw [Finset.mul_sum]
    exact sum_le_sum (fun s hs ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlower s hs) (abs_nonneg _))
  have hprice : diag + (L : ℝ) * V ≤ 4 * C * ((L : ℝ) + Real.sqrt ((L : ℝ) * S)) := by
    refine hlower'.trans ((hmov.2 l r u hlr hrT hu).trans ?_)
    have hroot' : Real.sqrt (internalEnergy P h l r) ≤ 2 * Real.sqrt ((L : ℝ) * S) := hroot
    have h := mul_le_mul_of_nonneg_left
      (show 1 + (((Icc l r).sup P : ℕ) : ℝ) + Real.sqrt (internalEnergy P h l r) ≤
         4 * ((L : ℝ) + Real.sqrt ((L : ℝ) * S)) by
        linarith [Real.sqrt_nonneg ((L : ℝ) * S)]) (show 0 ≤ C by linarith)
    linarith
  obtain ⟨hdiaglo, hdiaghi⟩ := diagonal_sum_bounds (h := h) hx hu (Icc l r)
  have hscaled := high_band_transfer (C := 4 * C)
    (show 0 < (L : ℝ) by exact_mod_cast hL) (show 0 ≤ (W : ℝ) by positivity)
    (show (W : ℝ) ≤ L by exact_mod_cast hWL) hS (by linarith)
    (show -2 * S ≤ diag by
      change -(2 * S) ≤ diag at hdiaglo
      linarith) hdiaghi hprice
  exact hclipped.trans (hscaled.trans (mul_le_mul_of_nonneg_right
    (by linarith) (by positivity)))

private lemma enlarge_movement_constant {price : ℕ → ℕ} {x h : ℕ → ℝ}
    {T : ℕ} {C C' : ℝ} (hCC : C ≤ C') (hmov : HasLocalMovementBound price x h T C) :
    HasLocalMovementBound price x h T C' := by
  refine ⟨hmov.1.trans hCC, ?_⟩
  intro l r u hlr hrT hu
  exact (hmov.2 l r u hlr hrT hu).trans (mul_le_mul_of_nonneg_right hCC (by positivity))

/-- Transfer the movement inequalities on a fixed trajectory to the clipped memory score.
The cut certificate is arbitrary, and the weight on the exposure term does not grow with the
number of bands. This theorem does not require component-wise ceiling information. -/
theorem clipped_score_le_each_cut (memory : ℕ → ℕ) (x h : ℕ → ℝ) (cuts : Finset ℕ)
    {a b T M : ℕ} {C u : ℝ} (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hx : ∀ s, |x s| ≤ 1) (hslope : ∀ s, |h s| ≤ 1) (hu : |u| ≤ 1)
    (hmov : HasLocalMovementBound (fullCoeff memory T) x h T C)
    (hM : ∀ s ∈ Icc a b, s ∉ cuts → fullCoeff memory T s ≤ M) :
    movementScore (intervalCoeff memory a b) x h u a b ≤
      18 * max 1 C * ((bandBudget T : ℝ) * cutCertificate memory h cuts a b T M +
        exposedSlopes memory h a b T) := by
  classical
  let C' := max 1 C
  let ν := clippedCap memory a b
  let W := clippedScale memory a b
  let Q := cutCertificate memory h cuts a b T M
  let label := band memory b T W
  let weight := fun t ↦ if futureExposed memory b T t then |h t| else 0
  let Mscore := fun s ↦ (intervalCoeff memory a b s : ℝ) * |x s - x (s - 1)|
  have hC' : 1 ≤ C' := le_max_left _ _
  have hC0 : 0 ≤ C' := by linarith
  have hCmov := enlarge_movement_constant (show C ≤ C' from le_max_right _ _) hmov
  have hW : 0 < W := by dsimp [W, clippedScale]; omega
  have hνW : (ν : ℝ) ≤ W := by
    exact_mod_cast (show ν ≤ W by dsimp [ν, W, clippedScale]; omega)
  have hWQ : (W : ℝ) ≤ Q := clippedScale_le_certificate memory h cuts hbT hlegal hM
  have hQ0 : 0 ≤ Q := by linarith [show 0 ≤ (W : ℝ) by positivity]
  have hS0 : 0 ≤ exposedSlopes memory h a b T := sum_nonneg (fun _ _ ↦ by split <;> positivity)
  have hWνjoin : ∀ s ∈ Ioc a b, Mscore s ≤ 2 * (ν : ℝ) := by
    intro s hs
    have hclip := clipped_le_cap memory (Ioc_subset_Icc_self hs)
    have hcast : (intervalCoeff memory a b s : ℝ) ≤ ν := by exact_mod_cast hclip
    dsimp [Mscore]
    exact (mul_le_mul_of_nonneg_left (displacement_le hx s) (by positivity)).trans
      (by linarith)
  have hband (j : ℕ) (_ : j ∈ range (bandBudget T)) (l r : ℕ)
      (hlr : l ≤ r) (hf : fiber label a b j = Icc l r) :
      movementScore (intervalCoeff memory a b) x h u l r ≤
        (16 * C' * Q) + ∑ t ∈ Icc l r, (16 * C' * weight t) := by
    have hs (s : ℕ) (ht : s ∈ Icc l r) : s ∈ Icc a b ∧ label s = j := by
      have ht' := mem_fiber.mp (hf.symm ▸ ht)
      exact ⟨mem_Icc.mpr ht'.1, ht'.2⟩
    have hrT : r ≤ T := ((mem_Icc.mp (hs r (mem_Icc.mpr ⟨hlr, le_rfl⟩)).1).2).trans hbT
    by_cases hj : j = 0
    · have hnone (s : ℕ) (ht : s ∈ Icc l r) : ¬ futureExposed memory b T s :=
        band_zero_unexposed ((hs s ht).2.trans hj)
      have hscore := prefix_score_le memory x h cuts hC0 hbT hlegal hslope hCmov hu hlr
        (fun s ht ↦ (hs s ht).1) hM hnone
      have hsum : (∑ t ∈ Icc l r, (16 * C' * weight t)) = 0 :=
        sum_eq_zero (fun s ht ↦ by simp [weight, hnone s ht])
      rw [hsum, add_zero]
      exact hscore.trans (mul_le_mul_of_nonneg_right (by linarith) hQ0)
    · have hexp (s : ℕ) (ht : s ∈ Icc l r) : futureExposed memory b T s :=
        band_nonzero_exposed (fun heq ↦ hj ((hs s ht).2.symm.trans heq))
      have hsum : (∑ t ∈ Icc l r, (16 * C' * weight t)) =
          16 * C' * (∑ s ∈ Icc l r, |h s|) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl (fun s ht ↦ by simp [weight, hexp s ht])
      rw [hsum, ← mul_add]
      suffices hbound : movementScore (intervalCoeff memory a b) x h u l r ≤
          16 * C' * ((W : ℝ) + ∑ s ∈ Icc l r, |h s|) from
        hbound.trans (mul_le_mul_of_nonneg_left (add_le_add_right hWQ _) (by positivity))
      by_cases hlo : j = 1
      · have hcap (s : ℕ) (ht : s ∈ Icc l r) : fullCoeff memory T s ≤ 2 * W := by
          have hL := low_band_lt ((hs s ht).2.trans hlo)
          have hF := full_le_scale_plus_future memory hbT hlegal (hs s ht).1
          change fullCoeff memory T s + 1 ≤ W + futureCoeff memory b T s at hF
          omega
        exact exposed_low_score hC' hW hlr hrT hu hslope hCmov hcap
          (fun _ _ ↦ intervalCoeff_le_fullCoeff memory hbT hlegal)
      · let L := W * 2 ^ (j - 2)
        have hWL : W ≤ L := by
          dsimp [L]
          simpa using Nat.mul_le_mul_left W (show 1 ≤ 2 ^ (j - 2) from Nat.two_pow_pos (j - 2))
        have hO (s : ℕ) (ht : s ∈ Icc l r) :
            L ≤ futureCoeff memory b T s ∧ futureCoeff memory b T s < 2 * L :=
          high_band_range hW (by omega) (hs s ht).2
        have hcap (s : ℕ) (ht : s ∈ Icc l r) : fullCoeff memory T s ≤ 3 * L := by
          have hF := full_le_scale_plus_future memory hbT hlegal (hs s ht).1
          change fullCoeff memory T s + 1 ≤ W + futureCoeff memory b T s at hF
          have hO' := (hO s ht).2
          omega
        have hlower (s : ℕ) (ht : s ∈ Ioc l r) : L ≤ fullCoeff memory T s := by
          have ht' := Ioc_subset_Icc_self ht
          have hO' := (hO s ht').1
          obtain ⟨ha, hb⟩ := mem_Icc.mp (hs s ht').1
          rw [coefficient_split memory ha hb hbT hlegal]
          omega
        have hclip (s : ℕ) (ht : s ∈ Ioc l r) : intervalCoeff memory a b s ≤ W := by
          have hh := clipped_le_cap memory (hs s (Ioc_subset_Icc_self ht)).1
          exact hh.trans (by dsimp [W, clippedScale]; omega)
        exact exposed_high_score hC' hW hWL hlr hrT hu hx hslope hCmov hcap hlower hclip
  have htotal := aggregate_bands label (fun t ↦ h t * (x t - u)) Mscore
    (fun t ↦ 16 * C' * weight t) (A := 16 * C' * Q) (B := 2 * (ν : ℝ)) (K := bandBudget T)
    (by positivity) (by positivity) (band_mono memory b T W)
    (fun s _ ↦ band_lt_budget (s := s) hlegal) hWνjoin hband
  rw [← Finset.mul_sum] at htotal
  change movementScore (intervalCoeff memory a b) x h u a b ≤
    (bandBudget T : ℝ) * (16 * C' * Q) + 16 * C' * exposedSlopes memory h a b T +
      (bandBudget T : ℝ) * (2 * (ν : ℝ)) at htotal
  have hjoin : 2 * (ν : ℝ) ≤ 2 * C' * Q := by
    have hCQ := mul_le_mul_of_nonneg_right hC' hQ0
    linarith
  have hjoin' := mul_le_mul_of_nonneg_left hjoin (show 0 ≤ (bandBudget T : ℝ) by positivity)
  exact htotal.trans (by
    change _ ≤ 18 * C' * ((bandBudget T : ℝ) * Q + exposedSlopes memory h a b T)
    nlinarith [mul_nonneg hC0 hS0])

/-- Coordinate Lipschitzness on the feasible scalar domain gives the finite window inequality. -/
theorem window_lipschitz_of_coordinate (loss : ℕ → (ℕ → ℝ) → ℝ) (memory : ℕ → ℕ)
    (hdepends : ∀ t (z w : ℕ → ℝ), (∀ i, |z i| ≤ 1) → (∀ i, |w i| ≤ 1) →
      (∀ i ∈ Icc (t - memory t) t, z i = w i) → loss t z = loss t w)
    (hcoordinate : ∀ t (z : ℕ → ℝ), (∀ i, |z i| ≤ 1) →
      ∀ i ∈ Icc (t - memory t) t, ∀ y : ℝ, |y| ≤ 1 →
        |loss t z - loss t (Function.update z i y)| ≤ |z i - y|) :
    ∀ t (z w : ℕ → ℝ), (∀ i, |z i| ≤ 1) → (∀ i, |w i| ≤ 1) →
      |loss t z - loss t w| ≤ ∑ i ∈ Icc (t - memory t) t, |z i - w i| := by
  intro t z w hz hw
  let X := {y : ℝ // |y| ≤ 1}
  let g : (ℕ → X) → ℝ := fun v ↦ loss t (fun i ↦ (v i : ℝ))
  let W := Icc (t - memory t) t
  have hdep (v w : ℕ → X) (heq : ∀ i ∈ W, v i = w i) : g v = g w :=
    hdepends t _ _ (fun i ↦ (v i).property) (fun i ↦ (w i).property)
      (fun i hi ↦ congrArg Subtype.val (heq i hi))
  have hcoord (v : ℕ → X) (i : ℕ) (hi : i ∈ W) (y : X) :
      |g v - g (Function.update v i y)| ≤ (1 : ℝ) * dist (v i) y := by
    have hupdate : (fun j ↦ ((Function.update v i y j : X) : ℝ)) =
        Function.update (fun j ↦ (v j : ℝ)) i (y : ℝ) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hji]
    dsimp [g]
    rw [hupdate, one_mul, Subtype.dist_eq, Real.dist_eq]
    exact hcoordinate t _ (fun j ↦ (v j).property) i hi y y.property
  let vz : ℕ → X := fun i ↦ ⟨z i, hz i⟩
  let vw : ℕ → X := fun i ↦ ⟨w i, hw i⟩
  simpa [g, W, vz, vw, Subtype.dist_eq, Real.dist_eq] using
    coordinate_sum_lipschitz g W 1 hdep hcoord vz vw

private lemma scalar_history_telescope (loss : ℕ → (ℕ → ℝ) → ℝ)
    (memory : ℕ → ℕ) (x h : ℕ → ℝ) (u : ℝ) (a b : ℕ)
    (hlegal : ∀ t, memory t ≤ t) (hx : ∀ s, |x s| ≤ 1)
    (hlip : ∀ t (z w : ℕ → ℝ), (∀ i, |z i| ≤ 1) → (∀ i, |w i| ≤ 1) →
      |loss t z - loss t w| ≤ ∑ i ∈ Icc (t - memory t) t, |z i - w i|)
    (hlin : ∀ t ∈ Icc a b, loss t (fun _ ↦ x t) - loss t (fun _ ↦ u) ≤ h t * (x t - u)) :
    (∑ t ∈ Icc a b, (loss t x - loss t (fun _ ↦ u))) ≤
      movementScore (intervalCoeff memory a b) x h u a b +
        2 * (incomingCount memory a b : ℝ) := by
  have hdiag : (∑ t ∈ Icc a b, (loss t x - loss t (fun _ ↦ u))) ≤
      (∑ t ∈ Icc a b, h t * (x t - u)) +
        ∑ t ∈ Icc a b, ∑ i ∈ Ico (t - memory t) t, |x i - x t| := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have hp := (le_abs_self _).trans (hlip t x (fun _ ↦ x t) hx (fun _ ↦ hx t))
    rw [← Nat.Ico_succ_right, Finset.sum_Ico_succ_top (Nat.sub_le t (memory t))] at hp
    simp only [sub_self, abs_zero, add_zero] at hp
    linarith [hlin t ht]
  have hdist : ∀ i j, dist (x i) (x j) ≤ 2 := by
    intro i j
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hx i, hx j])
  have hhist := history_distance_le x memory a b 2 hlegal hdist
  simp only [Real.dist_eq] at hhist
  have hmove : (∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * |x (s - 1) - x s|) =
      ∑ s ∈ Ioc a b, (intervalCoeff memory a b s : ℝ) * |x s - x (s - 1)| :=
    sum_congr rfl (fun s _ ↦ by rw [abs_sub_comm])
  rw [hmove] at hhist
  unfold movementScore
  linarith

/-- Original-history memory regret against a fixed comparator on the same trajectory.
The schedule-dependent correction uses only the absolute slopes of rounds exposed to a
future window. The benchmark may use any cut set and any upper bound on its retained
prices inside the interval. -/
theorem original_history_le_each_cut (loss : ℕ → (ℕ → ℝ) → ℝ) (memory : ℕ → ℕ)
    (x h : ℕ → ℝ) (cuts : Finset ℕ) {a b T M : ℕ} {C u : ℝ}
    (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hx : ∀ s, |x s| ≤ 1) (hslope : ∀ s, |h s| ≤ 1) (hu : |u| ≤ 1)
    (hlip : ∀ t (z w : ℕ → ℝ), (∀ i, |z i| ≤ 1) → (∀ i, |w i| ≤ 1) →
      |loss t z - loss t w| ≤ ∑ i ∈ Icc (t - memory t) t, |z i - w i|)
    (hlin : ∀ t ∈ Icc a b, loss t (fun _ ↦ x t) - loss t (fun _ ↦ u) ≤ h t * (x t - u))
    (hmov : HasLocalMovementBound (fullCoeff memory T) x h T C)
    (hM : ∀ s ∈ Icc a b, s ∉ cuts → fullCoeff memory T s ≤ M) :
    (∑ t ∈ Icc a b, (loss t x - loss t (fun _ ↦ u))) ≤
      20 * max 1 C * ((bandBudget T : ℝ) * cutCertificate memory h cuts a b T M +
        exposedSlopes memory h a b T) := by
  have hclip := clipped_score_le_each_cut memory x h cuts hbT hlegal hx hslope hu hmov hM
  have htelescope := scalar_history_telescope loss memory x h u a b hlegal hx hlip hlin
  let Q := cutCertificate memory h cuts a b T M
  let C' := max 1 C
  let B := (bandBudget T : ℝ) * Q + exposedSlopes memory h a b T
  have hQ := clippedScale_le_certificate memory h cuts hbT hlegal hM
  have hAscale : (incomingCount memory a b : ℝ) ≤ (clippedScale memory a b : ℝ) := by
    exact_mod_cast (show incomingCount memory a b ≤ clippedScale memory a b by
      unfold clippedScale
      omega)
  have hA : (incomingCount memory a b : ℝ) ≤ Q := hAscale.trans hQ
  have hQ0 : 0 ≤ Q := (Nat.cast_nonneg _).trans hA
  have hS0 : 0 ≤ exposedSlopes memory h a b T := by
    unfold exposedSlopes
    exact sum_nonneg (fun _ _ ↦ by split <;> positivity)
  have hbudget : 1 ≤ (bandBudget T : ℝ) := by
    exact_mod_cast (show 1 ≤ bandBudget T by unfold bandBudget; omega)
  have hAB : (incomingCount memory a b : ℝ) ≤ B := by
    have hQB := mul_le_mul_of_nonneg_right hbudget hQ0
    dsimp [B]
    linarith
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans hAB
  have hCB : B ≤ C' * B := by
    simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C) hB0
  change _ ≤ 18 * C' * B at hclip
  change _ ≤ 20 * C' * B
  linarith

/-- Minimizing the certificate over any nonempty finite family does not change the trajectory. -/
theorem original_history_le_best_cut (loss : ℕ → (ℕ → ℝ) → ℝ) (memory : ℕ → ℕ)
    (x h : ℕ → ℝ) (rules : Finset (Finset ℕ)) (hne : rules.Nonempty)
    (ceiling : Finset ℕ → ℕ) {a b T : ℕ} {C u : ℝ}
    (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hx : ∀ s, |x s| ≤ 1) (hslope : ∀ s, |h s| ≤ 1) (hu : |u| ≤ 1)
    (hlip : ∀ t (z w : ℕ → ℝ), (∀ i, |z i| ≤ 1) → (∀ i, |w i| ≤ 1) →
      |loss t z - loss t w| ≤ ∑ i ∈ Icc (t - memory t) t, |z i - w i|)
    (hlin : ∀ t ∈ Icc a b, loss t (fun _ ↦ x t) - loss t (fun _ ↦ u) ≤ h t * (x t - u))
    (hmov : HasLocalMovementBound (fullCoeff memory T) x h T C)
    (hceiling : ∀ F ∈ rules, ∀ s ∈ Icc a b, s ∉ F → fullCoeff memory T s ≤ ceiling F) :
    (∑ t ∈ Icc a b, (loss t x - loss t (fun _ ↦ u))) ≤
      20 * max 1 C * ((bandBudget T : ℝ) *
        rules.inf' hne (fun F ↦ cutCertificate memory h F a b T (ceiling F)) +
        exposedSlopes memory h a b T) := by
  obtain ⟨F, hF, hmin⟩ := Finset.exists_mem_eq_inf' hne
    (fun F ↦ cutCertificate memory h F a b T (ceiling F))
  rw [hmin]
  exact original_history_le_each_cut loss memory x h F hbT hlegal hx hslope hu hlip hlin hmov
    (hceiling F hF)

/-- The tightest directly observed retained ceiling on the scored interval. -/
def retainedIntervalCap (memory : ℕ → ℕ) (cuts : Finset ℕ) (T a b : ℕ) : ℕ :=
  (Icc a b).sup (retainedCoeff memory T cuts)

/-- All cut sets on the finite horizon. The edge at zero is never charged. -/
def allCuts (T : ℕ) : Finset (Finset ℕ) :=
  (Icc 0 T).powerset

theorem allCuts_nonempty (T : ℕ) : (allCuts T).Nonempty :=
  ⟨∅, mem_powerset.mpr (empty_subset _)⟩

/-- Worst-comparator regret and the minimum over every cut set on the horizon can be taken
after fixing the trajectory. The benchmark uses the local retained ceiling, which is no
larger than the ceiling of every cut component meeting the interval. -/
theorem worst_history_le_all_cuts (loss : ℕ → (ℕ → ℝ) → ℝ) (memory : ℕ → ℕ)
    (x h : ℕ → ℝ) {a b T : ℕ} {C : ℝ}
    (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hx : ∀ s, |x s| ≤ 1) (hslope : ∀ s, |h s| ≤ 1)
    (hlip : ∀ t (z w : ℕ → ℝ), (∀ i, |z i| ≤ 1) → (∀ i, |w i| ≤ 1) →
      |loss t z - loss t w| ≤ ∑ i ∈ Icc (t - memory t) t, |z i - w i|)
    (hlin : ∀ u : ℝ, |u| ≤ 1 → ∀ t ∈ Icc a b,
      loss t (fun _ ↦ x t) - loss t (fun _ ↦ u) ≤ h t * (x t - u))
    (hmov : HasLocalMovementBound (fullCoeff memory T) x h T C) :
    sSup ((fun u : ℝ ↦ ∑ t ∈ Icc a b, (loss t x - loss t (fun _ ↦ u))) ''
        {u : ℝ | |u| ≤ 1}) ≤
      20 * max 1 C * ((bandBudget T : ℝ) *
        (allCuts T).inf' (allCuts_nonempty T)
          (fun F ↦ cutCertificate memory h F a b T (retainedIntervalCap memory F T a b)) +
        exposedSlopes memory h a b T) := by
  have hdom : ({u : ℝ | |u| ≤ 1} : Set ℝ).Nonempty := ⟨0, by simp⟩
  apply csSup_le (hdom.image _)
  rintro y ⟨u, hu, rfl⟩
  exact original_history_le_best_cut loss memory x h (allCuts T) (allCuts_nonempty T)
    (fun F ↦ retainedIntervalCap memory F T a b) hbT hlegal hx hslope hu hlip (hlin u hu) hmov
    (fun F _ s hs hnot ↦ by
      have hle := le_sup (f := retainedCoeff memory T F) hs
      simpa [retainedIntervalCap, retainedCoeff, hnot] using hle)

#print axioms clipped_score_le_each_cut
#print axioms original_history_le_each_cut
#print axioms original_history_le_best_cut
#print axioms worst_history_le_all_cuts

end MovementRegret.ExposureTheorem
