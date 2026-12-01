import SharpFeeCapacity
import SimultaneousPartition

/-! Algorithm 3 on the physical round clock. We use zero-based rounds and half-open windows.
The list of target predictions can be arbitrary in the feasible set. -/

namespace CSC2421.SharpTrajectory

open Finset SharpFeeCapacity SimultaneousPartition
open scoped BigOperators
noncomputable section

/-- Capacity of the real move out of round t, zero inside a forward block. -/
def allowance (F L : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  if cutAfter 1 p t then capacity F L (blockLength 1 p t) (p (t + 1)) else 0

/-- A completed move advances the target pair and resets its starting fraction. -/
def advance (state : ℕ × ℝ) (c : ℝ) : ℕ × ℝ :=
  if 1 ≤ state.2 + c then (state.1 + 1, 0) else (state.1, state.2 + c)

/-- Group and already-used fraction at the start of the physical round. -/
def clock (F L : ℝ) (p : ℕ → ℝ) : ℕ → ℕ × ℝ
  | 0 => (0, 0)
  | t + 1 => advance (clock F L p t) (allowance F L p t)

def fraction (F L : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  min (allowance F L p t) (1 - (clock F L p t).2)

theorem allowance_nonneg {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L) {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t) (t : ℕ) : 0 ≤ allowance F L p t := by
  unfold allowance
  split
  · exact capacity_nonneg hF hL (Nat.cast_nonneg _) (hp _)
  · exact le_rfl

theorem clock_fraction_range {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L) {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t) (t : ℕ) : (clock F L p t).2 ∈ Set.Ico (0 : ℝ) 1 := by
  induction t with
  | zero => norm_num [clock]
  | succ t ih =>
    simp only [clock, advance]
    split
    · norm_num
    · rename_i h
      exact ⟨add_nonneg ih.1 (allowance_nonneg hF hL hp t), lt_of_not_ge h⟩

theorem fraction_bounds {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L) {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t) (t : ℕ) :
    0 ≤ fraction F L p t ∧ fraction F L p t ≤ allowance F L p t := by
  exact ⟨le_min (allowance_nonneg hF hL hp t)
    (sub_nonneg.mpr (clock_fraction_range hF hL hp t).2.le), min_le_left _ _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual decision in round t for a stream of targets beginning at z₀. -/
def play (F L : ℝ) (p : ℕ → ℝ) (z : ℕ → E) (t : ℕ) : E :=
  let q := clock F L p t
  (1 - q.2) • z q.1 + q.2 • z (q.1 + 1)

theorem play_mem {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L) {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t) {X : Set E} (hX : Convex ℝ X) {z : ℕ → E}
    (hz : ∀ j, z j ∈ X) (t : ℕ) : play F L p z t ∈ X := by
  have hs := clock_fraction_range hF hL hp t
  exact hX (hz _) (hz _) (sub_nonneg.mpr hs.2.le) hs.1 (by ring)

/-- This includes the transition across a group boundary: (1,z) and (0,z) at the
successive target pairs denote the same endpoint. -/
theorem play_step_norm {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L) {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t) (z : ℕ → E) (t : ℕ) :
    ‖play F L p z (t + 1) - play F L p z t‖ =
      fraction F L p t * ‖z ((clock F L p t).1 + 1) - z (clock F L p t).1‖ := by
  let q := clock F L p t
  let c := allowance F L p t
  let b := fraction F L p t
  have he : play F L p z (t + 1) =
      (1 - (q.2 + b)) • z q.1 + (q.2 + b) • z (q.1 + 1) := by
    change (1 - (advance q c).2) • z (advance q c).1 +
      (advance q c).2 • z ((advance q c).1 + 1) = _
    by_cases h : 1 ≤ q.2 + c
    · have hb : b = 1 - q.2 := min_eq_right (by linarith)
      simp [advance, h, hb]
    · have hb : b = c := min_eq_left (by linarith)
      simp [advance, h, hb]
  rw [he]
  exact move_norm _ _ _ (fraction_bounds hF hL hp t).1

def ends (T : ℕ) (p : ℕ → ℝ) : Finset ℕ := (range T).filter (endsBlock T 1 p)

def fragment (a b : ℕ) (p : ℕ → ℝ) (t : ℕ) : ℕ :=
  ((sourceBlock 1 p t) ∩ Ico a b).card

/-- Squared overlap lengths of all forward blocks with [a,b). -/
def fragmentEnergy (T a b : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ t ∈ ends T p, (fragment a b p t : ℝ) ^ 2

private theorem mass_le (T : ℕ) (p : ℕ → ℝ) :
    ∑ t ∈ ends T p, (blockLength 1 p t : ℝ) ≤ T := by
  have hd : ((ends T p : Finset ℕ) : Set ℕ).PairwiseDisjoint (sourceBlock 1 p) := by
    intro t ht s hs hne
    have ht' := (mem_filter.mp ht).2
    have hs' := (mem_filter.mp hs).2
    rcases lt_or_gt_of_ne hne with h | h
    · exact sourceBlock_disjoint ht' hs' h
    · exact (sourceBlock_disjoint hs' ht' h).symm
  have hu : (ends T p).biUnion (sourceBlock 1 p) ⊆ range T := by
    intro i hi
    obtain ⟨t, ht, hit⟩ := mem_biUnion.mp hi
    exact mem_range.mpr ((mem_Icc.mp hit).2.trans_lt (mem_filter.mp ht).2.1)
  have hc := card_le_card hu
  rw [card_range, card_biUnion hd, sum_congr rfl (fun t _ ↦ sourceBlock_card 1 p t)] at hc
  exact_mod_cast hc

/-- On every physical window, Algorithm 3's actual trades pay at most the stated multiple
of the square root of the block-overlap energy. No charge for a terminal virtual edge. -/
theorem interval_fee_bound {T a b : ℕ} (hbT : b ≤ T) {F : ℝ} (hF : 0 ≤ F)
    {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) {X : Set E} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ 1)
    (z : ℕ → E) (hz : ∀ j, z j ∈ X) :
    ∑ t ∈ Ico a (b - 1), p (t + 1) *
      ‖play F (Real.sqrt T) p z (t + 1) - play F (Real.sqrt T) p z t‖ ≤
      F * (Real.sqrt (fragmentEnergy T a b p) + 1) := by
  classical
  let L := Real.sqrt (T : ℝ)
  let edges := (Ico a (b - 1)).filter (cutAfter 1 p)
  let full := edges.filter (fun t ↦ ¬blockStart 1 p t < a)
  let w := fun t ↦ (blockLength 1 p t : ℝ)
  let dist := fun t ↦ ‖z ((clock F L p t).1 + 1) - z (clock F L p t).1‖
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hdist : ∀ t, dist t ≤ 1 := fun _ ↦ hdiam _ (hz _) _ (hz _)
  have hcharged : ∀ t ∈ edges, a < t + 1 ∧ t + 1 < b := by
    intro t ht
    obtain ⟨ha, hb⟩ := mem_Ico.mp (mem_filter.mp ht).1
    omega
  have hends : edges ⊆ ends T p := by
    intro t ht
    have hlt := (hcharged t ht).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by
      exact ⟨by omega, Or.inr (mem_filter.mp ht).2⟩⟩
  have hin : full ⊆ ends T p := fun _ h ↦ hends (mem_filter.mp h).1
  have hsumeq : (∑ t ∈ Ico a (b - 1), p (t + 1) *
      ‖play F L p z (t + 1) - play F L p z t‖) =
      ∑ t ∈ edges, p (t + 1) * (fraction F L p t * dist t) := by
    simp_rw [play_step_norm hF hL hp]
    dsimp only [edges, dist]
    symm
    apply sum_subset (filter_subset _ _)
    intro t ht hnot
    have hc : ¬ cutAfter 1 p t := fun h ↦ hnot (mem_filter.mpr ⟨ht, h⟩)
    have hfrac := fraction_bounds hF hL hp t
    have hzero : fraction F L p t = 0 := le_antisymm
      (by simpa only [allowance, if_neg hc] using hfrac.2) hfrac.1
    simp [hzero]
  rw [hsumeq]
  by_cases hne : edges.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have hb := hcharged t₀ ht₀
    have hLpos : 0 < L := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < T by omega))
    have hSep : ∀ t ∈ edges, ∀ u ∈ edges, t ≠ u →
        t + 1 ≤ blockStart 1 p u ∨ u + 1 ≤ blockStart 1 p t := by
      intro t ht u hu htu
      have hordered : ∀ i ∈ edges, ∀ j : ℕ, i < j → i + 1 ≤ blockStart 1 p j := by
        intro i hi j hij
        have hmono := blockStart_mono 1 p (show i + 1 ≤ j by omega)
        rwa [blockStart_succ, if_pos (mem_filter.mp hi).2] at hmono
      rcases lt_or_gt_of_ne htu with h | h
      · exact Or.inl (hordered _ ht _ h)
      · exact Or.inr (hordered _ hu _ h)
    have hm : ∑ t ∈ full, w t ≤ L ^ 2 := by
      change ∑ t ∈ full, w t ≤ Real.sqrt (T : ℝ) ^ 2
      rw [Real.sq_sqrt (Nat.cast_nonneg T)]
      exact (sum_le_sum_of_subset_of_nonneg hin (fun i _ _ ↦ Nat.cast_nonneg _)).trans
        (mass_le T p)
    have henergy : ∑ t ∈ full, w t ^ 2 ≤ fragmentEnergy T a b p := by
      calc
        _ = ∑ t ∈ full, (fragment a b p t : ℝ) ^ 2 := by
          apply sum_congr rfl
          intro t ht
          obtain ⟨hedge, hstart⟩ := mem_filter.mp ht
          have hend := (hcharged t hedge).2
          have hsub : sourceBlock 1 p t ⊆ Ico a b := by
            intro x hx
            obtain ⟨hl, hr⟩ := mem_Icc.mp hx
            exact mem_Ico.mpr ⟨by omega, by omega⟩
          simp [fragment, inter_eq_left.mpr hsub, sourceBlock_card, w]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ ↦ sq_nonneg _)
    let partials := edges.filter (fun t ↦ blockStart 1 p t < a)
    let fee := fun t ↦ p (t + 1) * (fraction F L p t * dist t)
    have hedge (t : ℕ) (ht : t ∈ edges) : fee t ≤ F ∧
        fee t ≤ F / L * (w t * Real.sqrt (w t)) := by
      apply edge_fee hF hLpos (Nat.cast_nonneg _) (hp _) (fraction_bounds hF hL hp t).1
        _ (hdist t)
      simpa only [allowance, if_pos (mem_filter.mp ht).2] using (fraction_bounds hF hL hp t).2
    have hcard : partials.card ≤ 1 := exposed_card edges (blockStart 1 p) (fun t ↦ t + 1) hcharged hSep
    have hleft : ∑ t ∈ partials, fee t ≤ F := by
      calc
        _ ≤ ∑ _t ∈ partials, F := sum_le_sum fun t ht ↦ (hedge t (mem_filter.mp ht).1).1
        _ = (partials.card : ℝ) * F := by simp
        _ ≤ 1 * F := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hcard) hF
        _ = F := one_mul _
    have hright : ∑ t ∈ full, fee t ≤ F * Real.sqrt (fragmentEnergy T a b p) := by
      calc
        _ ≤ ∑ t ∈ full, F / L * (w t * Real.sqrt (w t)) :=
          sum_le_sum fun t ht ↦ (hedge t (mem_filter.mp ht).1).2
        _ = F / L * ∑ t ∈ full, w t * Real.sqrt (w t) := by rw [mul_sum]
        _ ≤ F / L * (Real.sqrt (∑ t ∈ full, w t) * Real.sqrt (∑ t ∈ full, w t ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_mass_three_halves full w fun t ↦ Nat.cast_nonneg _)
            (div_nonneg hF hL)
        _ ≤ F / L * (L * Real.sqrt (fragmentEnergy T a b p)) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hF hL)
          apply mul_le_mul _ (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _) hL
          simpa only [Real.sqrt_sq hL] using Real.sqrt_le_sqrt hm
        _ = _ := by field_simp; ring
    change ∑ t ∈ edges, fee t ≤ _
    rw [← sum_filter_add_sum_filter_not edges (fun t ↦ blockStart 1 p t < a) fee]
    change ∑ t ∈ partials, fee t + ∑ t ∈ full, fee t ≤ _
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    positivity

end
end CSC2421.SharpTrajectory
