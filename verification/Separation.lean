import Mathlib

/-!
# The two separating schedules

The memory length is either zero or `m`. The coefficient of an incoming
edge at `s` is computed in lag coordinates: a memory round at `s + r`
contributes `m - r` for `r < m`. All later lags contribute zero.
The dense prefix is shared by both examples. A tail stride of `m + 1`
gives windows that are disjoint, while stride `m` gives windows that
share their endpoints.
-/

open Finset
open scoped BigOperators

namespace MovementRegret.Separation

def memoryRound (m q stride t : ℕ) : Prop :=
  (m + 1 ≤ t ∧ t ≤ 2 * m) ∨ ∃ j < q, t = 2 * m + stride * (j + 1)

noncomputable def coefficient (m q stride s : ℕ) : ℕ := by
  classical
  exact ∑ r ∈ range m, if memoryRound m q stride (s + r) then m - r else 0

def tailPos (m stride j i : ℕ) : ℕ := 2 * m + stride * j + i + 1

def triangle (m : ℕ) : ℕ := m * (m + 1) / 2

private lemma memoryRound_le_horizon {m q stride t : ℕ}
    (ht : memoryRound m q stride t) : t ≤ 2 * m + stride * q := by
  rcases ht with h | ⟨j, hj, rfl⟩
  · omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left stride (by omega)) _

/-- The binary schedule never requests an action from before the first round. -/
theorem schedule_causal {m q stride t : ℕ} (ht : memoryRound m q stride t) :
    m ≤ t - 1 := by
  rcases ht with h | ⟨j, _, rfl⟩ <;> omega

open scoped Classical in
/-- The lag-based coefficient equals the report's inclusive horizon sum. -/
theorem coefficient_eq_horizon_sum (m q stride s : ℕ) :
    coefficient m q stride s =
      ∑ t ∈ Ico s (2 * m + stride * q + 1),
        ((if memoryRound m q stride t then m else 0) - (t - s)) := by
  classical
  rw [sum_Ico_eq_sum_range]
  let f : ℕ → ℕ := fun r ↦ if memoryRound m q stride (s + r) then m - r else 0
  let n := 2 * m + stride * q + 1 - s
  calc
    coefficient m q stride s = ∑ r ∈ range n, f r := by
      change (∑ r ∈ range m, f r) = ∑ r ∈ range n, f r
      by_cases h : m ≤ n
      · apply sum_subset (range_mono h)
        intro r _ hr
        have hr' : m ≤ r := by simpa using hr
        simp [f, Nat.sub_eq_zero_of_le hr']
      · symm
        apply sum_subset (range_mono (by omega : n ≤ m))
        intro r _ hr
        have hr' : n ≤ r := by simpa using hr
        have htime : 2 * m + stride * q < s + r := by dsimp [n] at hr'; omega
        rw [show f r = 0 by
          have hmem : ¬ memoryRound m q stride (s + r) := by
            intro hmem
            exact (Nat.not_le_of_gt htime) (memoryRound_le_horizon hmem)
          simp [f, hmem]]
    _ = _ := by
      apply sum_congr rfl
      intro r _
      by_cases hr : memoryRound m q stride (s + r) <;> simp [f, hr]

private lemma sum_positive_range (m : ℕ) :
    (∑ r ∈ range m, (r + 1)) = triangle m := by
  have h := sum_range_id_mul_two (m + 1)
  rw [sum_range_succ'] at h
  simp only [Nat.add_zero, add_zero, Nat.add_sub_cancel] at h
  unfold triangle
  rw [mul_comm m (m + 1), ← h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

private lemma sum_reverse_range (m : ℕ) :
    (∑ r ∈ range m, (m - r)) = triangle m := by
  rw [← sum_positive_range, ← sum_range_reflect (fun r : ℕ ↦ r + 1) m]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  omega

lemma coefficient_le (m q stride s : ℕ) : coefficient m q stride s ≤ triangle m := by
  classical
  rw [coefficient, ← sum_reverse_range]
  exact sum_le_sum (fun r _ ↦ by split <;> omega)

lemma dense_peak (m q stride : ℕ) :
    coefficient m q stride (m + 1) = triangle m := by
  classical
  rw [coefficient, ← sum_reverse_range]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  have hm : memoryRound m q stride (m + 1 + r) := Or.inl ⟨by omega, by omega⟩
  rw [if_pos hm]

lemma dense_pos {m q stride s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 2 * m) :
    0 < coefficient m q stride s := by
  classical
  let r := (m + 1) - s
  have hr : r < m := by dsimp [r]; omega
  have hmem : memoryRound m q stride (s + r) := by
    apply Or.inl
    dsimp [r]
    omega
  unfold coefficient
  have hsums := single_le_sum
      (f := fun r ↦ if memoryRound m q stride (s + r) then m - r else 0)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hr)
  simp only [if_pos hmem] at hsums
  omega

private lemma tail_round_iff {m q stride j i r : ℕ}
    (hstride : m ≤ stride) (hj : j < q) (hi : i < stride) (hr : r < m) :
    memoryRound m q stride (tailPos m stride j i + r) ↔ r = stride - (i + 1) := by
  unfold memoryRound
  constructor
  · rintro (hdense | ⟨k, _, htime⟩)
    · unfold tailPos at hdense
      omega
    · have hkj : k = j := by
        rcases lt_trichotomy k j with hlt | heq | hgt
        · have hmul := Nat.mul_le_mul_left stride (show k + 1 ≤ j by omega)
          unfold tailPos at htime
          omega
        · exact heq
        · have hmul := Nat.mul_le_mul_left stride (show j + 2 ≤ k + 1 by omega)
          rw [show j + 2 = j + 1 + 1 by omega, Nat.mul_succ, Nat.mul_succ] at hmul
          unfold tailPos at htime
          omega
      subst k
      rw [tailPos, Nat.mul_succ] at htime
      omega
  · intro heq
    refine Or.inr ⟨j, hj, ?_⟩
    rw [tailPos, Nat.mul_succ]
    omega

lemma tail_coefficient {m q stride j i : ℕ}
    (hstride : m ≤ stride) (hj : j < q) (hi : i < stride) :
    coefficient m q stride (tailPos m stride j i) = m - (stride - (i + 1)) := by
  classical
  unfold coefficient
  calc
    _ = ∑ r ∈ range m, if r = stride - (i + 1) then m - r else 0 := by
      apply sum_congr rfl
      intro r hr
      have hiff := tail_round_iff hstride hj hi (mem_range.mp hr)
      by_cases h : r = stride - (i + 1)
      · simp only [if_pos h, if_pos (hiff.mpr h)]
      · simp only [if_neg h, if_neg (fun hmem ↦ h (hiff.mp hmem))]
    _ = _ := by
      by_cases h : stride - (i + 1) < m
      · rw [sum_eq_single (stride - (i + 1))]
        · simp
        · intro r _ hr
          simp [hr]
        · simp [h]
      · rw [sum_eq_zero]
        · omega
        · intro r hr
          have hr' := mem_range.mp hr
          simp [show r ≠ stride - (i + 1) by omega]

/-- In the first tail the first edge of each block is free, and the remaining weights rise to m. -/
theorem separated_tail_edge {m q j i : ℕ} (hj : j < q) (hi : i < m + 1) :
    coefficient m q (m + 1) (tailPos m (m + 1) j i) = i := by
  rw [tail_coefficient (Nat.le_succ m) hj hi]
  omega

/-- In the second tail the first edge has weight one, and the weights rise to m. -/
theorem shared_tail_edge {m q j i : ℕ} (hj : j < q) (hi : i < m) :
    coefficient m q m (tailPos m m j i) = i + 1 := by
  rw [tail_coefficient (le_refl m) hj hi]
  omega

/-- Cutting weight-one edges of the shared tail zeros exactly the first edge of each block. -/
theorem shared_retained_edge {m q j i : ℕ} (hj : j < q) (hi : i < m) :
    (if coefficient m q m (tailPos m m j i) ≤ 1 then 0
      else coefficient m q m (tailPos m m j i)) = if i = 0 then 0 else i + 1 := by
  rw [shared_tail_edge hj hi]
  by_cases hz : i = 0
  · simp [hz]
  · have hp : ¬ i + 1 ≤ 1 := by omega
    simp [hz, hp]

/-- The complete separated tail has q blocks of total weight m(m + 1)/2 each. -/
theorem separated_tail_sum (m q : ℕ) :
    (∑ j ∈ range q, ∑ i ∈ range (m + 1),
      coefficient m q (m + 1) (tailPos m (m + 1) j i)) = q * triangle m := by
  calc
    _ = ∑ _ ∈ range q, ∑ i ∈ range (m + 1), i := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      exact separated_tail_edge (mem_range.mp hj) (mem_range.mp hi)
    _ = _ := by simp [sum_range_id, triangle, Nat.mul_comm]

/-- The complete shared tail before the positive cuts has the same total weight. -/
theorem shared_tail_sum (m q : ℕ) :
    (∑ j ∈ range q, ∑ i ∈ range m, coefficient m q m (tailPos m m j i)) =
      q * triangle m := by
  calc
    _ = ∑ _ ∈ range q, ∑ i ∈ range m, (i + 1) := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      exact shared_tail_edge (mem_range.mp hj) (mem_range.mp hi)
    _ = _ := by simp [sum_positive_range]

/-- The complete shared tail loses one unit of weight per block after cutting. -/
theorem shared_retained_sum {m q : ℕ} (hm : 0 < m) :
    (∑ j ∈ range q, ∑ i ∈ range m,
      if coefficient m q m (tailPos m m j i) ≤ 1 then 0
      else coefficient m q m (tailPos m m j i)) = q * (triangle m - 1) := by
  have hone : (∑ i ∈ range m, if i = 0 then (1 : ℕ) else 0) = 1 := by simp [hm]
  have htotal : (∑ i ∈ range m, if i = 0 then (0 : ℕ) else i + 1) + 1 =
      triangle m := by
    calc
      _ = (∑ i ∈ range m, if i = 0 then (0 : ℕ) else i + 1) +
          (∑ i ∈ range m, if i = 0 then (1 : ℕ) else 0) := by rw [hone]
      _ = ∑ i ∈ range m, (i + 1) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hi : i = 0 <;> simp [hi]
      _ = _ := sum_positive_range m
  calc
    _ = ∑ _ ∈ range q, ∑ i ∈ range m, if i = 0 then 0 else i + 1 := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      exact shared_retained_edge (mem_range.mp hj) (mem_range.mp hi)
    _ = _ := by
      have hinner :
          (∑ i ∈ range m, if i = 0 then (0 : ℕ) else i + 1) = triangle m - 1 := by omega
      simp [hinner]

private lemma sum_tail_blocks (f : ℕ → ℕ) (m stride q : ℕ) :
    (∑ s ∈ Ico (2 * m + 1) (2 * m + stride * q + 1), f s) =
      ∑ j ∈ range q, ∑ i ∈ range stride, f (tailPos m stride j i) := by
  rw [sum_Ico_eq_sum_range,
    show 2 * m + stride * q + 1 - (2 * m + 1) = stride * q by omega]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold tailPos
    congr 1
    omega

/-- Exact coefficient total on the original interval for the separated-window example. -/
theorem separated_interval_sum (m q : ℕ) :
    (∑ s ∈ Ico (2 * m + 1) (2 * m + (m + 1) * q + 1),
      coefficient m q (m + 1) s) = q * triangle m := by
  rw [sum_tail_blocks, separated_tail_sum]

/-- Exact retained coefficient total on the original interval after the positive cuts. -/
theorem shared_interval_retained_sum {m q : ℕ} (hm : 0 < m) :
    (∑ s ∈ Ico (2 * m + 1) (2 * m + m * q + 1),
      if coefficient m q m s ≤ 1 then 0 else coefficient m q m s) =
      q * (triangle m - 1) := by
  rw [sum_tail_blocks, shared_retained_sum hm]

/-- Every one-indexed tail round has a block and an offset. -/
lemma tail_cover {m q stride s : ℕ} (hstride : 0 < stride)
    (hstart : 2 * m < s) (hend : s ≤ 2 * m + stride * q) :
    ∃ j < q, ∃ i < stride, s = tailPos m stride j i := by
  let v := s - (2 * m + 1)
  have hv : v < stride * q := by dsimp [v]; omega
  have hj : v / stride < q := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hv)
  have hi := Nat.mod_lt v hstride
  refine ⟨v / stride, hj, v % stride, hi, ?_⟩
  have hmod := Nat.mod_add_div v stride
  unfold tailPos
  dsimp [v] at hmod ⊢
  omega

/-- No edge after the initial round is free in the shared-window example. -/
theorem shared_all_edges_pos {m q s : ℕ} (hm : 0 < m) (hs : 2 ≤ s)
    (horizon : s ≤ 2 * m + m * q) : 0 < coefficient m q m s := by
  by_cases hd : s ≤ 2 * m
  · exact dense_pos hs hd
  · obtain ⟨j, hj, i, hi, rfl⟩ := tail_cover hm (Nat.lt_of_not_ge hd) horizon
    rw [shared_tail_edge hj hi]
    omega

private def deficit (m a t : ℕ) : ℕ :=
  m - min m (t - a)

/-- Every scored memory window in the separated tail begins in the tail. -/
theorem separated_inherited_deficit (m q : ℕ) :
    (∑ j ∈ range q, deficit m (2 * m + 1) (2 * m + (m + 1) * (j + 1))) = 0 := by
  apply sum_eq_zero
  intro j _
  unfold deficit
  rw [Nat.mul_succ]
  omega

/-- Exactly one inherited coordinate is used in the shared-window tail. -/
theorem shared_inherited_deficit {m q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    (∑ j ∈ range q, deficit m (2 * m + 1) (2 * m + m * (j + 1))) = 1 := by
  rw [sum_eq_single 0]
  · simp only [Nat.zero_add, mul_one, deficit]
    omega
  · intro j _ hj
    have hmj : m ≤ m * j := by
      simpa using Nat.mul_le_mul_left m (show 1 ≤ j by omega)
    simp only [deficit, Nat.mul_succ]
    omega
  · simp [hq]

/-- After omitting the entering edge, the q block-leading cuts cost q - 1. -/
theorem shared_internal_cuts {m q : ℕ} (hm : 0 < m) :
    (∑ j ∈ range q, if j = 0 then 0 else coefficient m q m (tailPos m m j 0)) = q - 1 := by
  have hcount : (∑ j ∈ range q, if j = 0 then (0 : ℕ) else 1) = q - 1 := by
    cases q with
    | zero => simp
    | succ q => simp [sum_range_succ']
  rw [← hcount]
  apply sum_congr rfl
  intro j hj
  rw [shared_tail_edge (mem_range.mp hj) hm]

/-- The maximum separated-tail edge is m in every block. -/
theorem separated_block_ceiling {m q j : ℕ} (hj : j < q) :
    (∀ i < m + 1, coefficient m q (m + 1) (tailPos m (m + 1) j i) ≤ m) ∧
      coefficient m q (m + 1) (tailPos m (m + 1) j m) = m := by
  constructor
  · intro i hi
    rw [separated_tail_edge hj hi]
    omega
  · exact separated_tail_edge hj (Nat.lt_succ_self m)

/-- The maximum shared-tail edge after the prescribed cut is m in every block. -/
theorem shared_block_ceiling {m q j : ℕ} (hm : 2 ≤ m) (hj : j < q) :
    (∀ i < m, (if coefficient m q m (tailPos m m j i) ≤ 1 then 0
      else coefficient m q m (tailPos m m j i)) ≤ m) ∧
    (if coefficient m q m (tailPos m m j (m - 1)) ≤ 1 then 0
      else coefficient m q m (tailPos m m j (m - 1))) = m := by
  constructor
  · intro i hi
    rw [shared_retained_edge hj hi]
    split <;> omega
  · rw [shared_retained_edge hj (show m - 1 < m by omega)]
    split <;> omega

section Bounds

variable {q : ℝ}

/-- Substitute m = q² in the separated tail; this is its exact unit-slope variance expression. -/
noncomputable def separatedVariance (q : ℝ) : ℝ :=
  q * (q ^ 2 + 1) + q * (q ^ 2 * (q ^ 2 + 1) / 2)

/-- Substitute m = q² in the shared tail with one removed weight per block. -/
noncomputable def sharedVariance (q : ℝ) : ℝ :=
  q * q ^ 2 + q * (q ^ 2 * (q ^ 2 + 1) / 2 - 1)

/-- The exact global ceiling, even without replacing it by m², is at least q⁴/2. -/
theorem exact_global_ceiling_lower (q : ℝ) :
    q ^ 4 / 2 ≤ q ^ 2 * (q ^ 2 + 1) / 2 := by
  nlinarith [sq_nonneg q]

/-- Both new leading terms are at most a constant times sqrt(q⁵). -/
theorem variance_upper (hq : 1 ≤ q) :
    separatedVariance q ≤ 3 * q ^ 5 ∧ sharedVariance q ≤ 3 * q ^ 5 := by
  have h13 : q ≤ q ^ 3 := by
    simpa using (pow_le_pow_right₀ hq (show 1 ≤ (3 : ℕ) by decide))
  have h35 : q ^ 3 ≤ q ^ 5 := pow_le_pow_right₀ hq (by decide)
  have hq0 : 0 ≤ q := by linarith
  constructor <;> dsimp [separatedVariance, sharedVariance] <;> nlinarith

/-- A finite comparison of the normalized expressions, prior to suppressing logarithms. -/
theorem new_expressions_upper (hq : 1 ≤ q) :
    1 + q ^ 2 + Real.sqrt (separatedVariance q) ≤ 5 * Real.sqrt (q ^ 5) ∧
    1 + q ^ 2 + Real.sqrt (sharedVariance q) + q ≤ 5 * Real.sqrt (q ^ 5) := by
  have hq0 : 0 ≤ q := by linarith
  have h45 : q ^ 4 ≤ q ^ 5 := pow_le_pow_right₀ hq (by decide)
  have hroot : q ^ 2 ≤ Real.sqrt (q ^ 5) := by
    have h := Real.sqrt_le_sqrt h45
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h
    exact h
  have hq2 : q ≤ q ^ 2 := by
    simpa using (pow_le_pow_right₀ hq (show 1 ≤ (2 : ℕ) by decide))
  have hone : 1 ≤ q ^ 2 := by
    simpa using (pow_le_pow_right₀ hq (show 0 ≤ (2 : ℕ) by decide))
  have hsqrt (e : ℝ) (he : e ≤ 3 * q ^ 5) : Real.sqrt e ≤ 2 * Real.sqrt (q ^ 5) := by
    have h : e ≤ 4 * q ^ 5 := le_trans he (by nlinarith [show 0 ≤ q ^ 5 by positivity])
    have hr := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num] at hr
    exact hr
  obtain ⟨hsep, hshared⟩ := variance_upper hq
  exact ⟨by linarith [hsqrt _ hsep], by linarith [hsqrt _ hshared]⟩

end Bounds

end MovementRegret.Separation
