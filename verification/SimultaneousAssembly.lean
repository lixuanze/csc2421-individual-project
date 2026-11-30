import Mathlib

/-!
# Interval accounting for the simultaneous minimax upper bound

The index sets describe the blocks of the announced schedule, the complete groups
of light blocks, and the light blocks in the at-most-two endpoint groups.
-/

namespace MovementRegret.SimultaneousAssembly

open Finset

noncomputable section

section Sums

variable {ι κ : Type*}

/-- Cauchy--Schwarz with any upper bound on the number of summands and their squared sum. -/
theorem sum_le_sqrt_mul_sqrt (s : Finset ι) (d : ι → ℝ) {N S : ℝ}
    (hN : (s.card : ℝ) ≤ N) (hS : (∑ i ∈ s, d i ^ 2) ≤ S) :
    (∑ i ∈ s, d i) ≤ Real.sqrt N * Real.sqrt S := by
  have hCard : (0 : ℝ) ≤ s.card := by positivity
  have hSquares : 0 ≤ ∑ i ∈ s, d i ^ 2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hn := hCard.trans hN
  have hs := hSquares.trans hS
  have hsq : (∑ i ∈ s, d i) ^ 2 ≤ N * S :=
    (sq_sum_le_card_mul_sum_sq).trans (mul_le_mul hN hS hSquares hn)
  have hright : (Real.sqrt N * Real.sqrt S) ^ 2 = N * S := by
    rw [mul_pow, Real.sq_sqrt hn, Real.sq_sqrt hs]
  have habs : |∑ i ∈ s, d i| ≤ Real.sqrt N * Real.sqrt S := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rwa [sq_abs, hright]
  exact (le_abs_self _).trans habs

/-- A block longer than M consumes at least M units of the horizon. -/
theorem heavy_card_le (blocks : Finset ι) (w : ι → ℝ) {M T : ℝ}
    (hM : 0 < M) (hw : ∀ i ∈ blocks, 0 ≤ w i) (hT : (∑ i ∈ blocks, w i) ≤ T) :
    (((blocks.filter (fun i ↦ M < w i)).card : ℝ) ≤ T / M) := by
  let heavy := blocks.filter (fun i ↦ M < w i)
  have hmass : (∑ i ∈ heavy, M) ≤ ∑ i ∈ blocks, w i := by
    calc
      _ ≤ ∑ i ∈ heavy, w i := sum_le_sum (fun i hi ↦ (mem_filter.mp hi).2.le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ ↦ hw i hi)
  have hmul : (heavy.card : ℝ) * M ≤ T := by
    simpa only [sum_const, nsmul_eq_mul] using hmass.trans hT
  exact (le_div_iff₀ hM).mpr hmul

theorem discarded_heavy_le (blocks : Finset ι) (w d : ι → ℝ) {M T : ℝ}
    (hM : 0 < M) (hw : ∀ i ∈ blocks, 0 ≤ w i) (hT : (∑ i ∈ blocks, w i) ≤ T) :
    (∑ i ∈ blocks.filter (fun i ↦ M < w i), d i) ≤
      Real.sqrt (T / M) * Real.sqrt (∑ i ∈ blocks, d i ^ 2) := by
  apply sum_le_sqrt_mul_sqrt _ _ (heavy_card_le blocks w hM hw hT)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ ↦ sq_nonneg (d i))

/-- Every complete group has at most K light blocks, each counted once in the interval energy. -/
theorem complete_group_squares_le [DecidableEq ι] (blocks : Finset ι) (complete : Finset κ)
    (members : κ → Finset ι) (w d : ι → ℝ) (K : ℕ)
    (hDisjoint : (complete : Set κ).PairwiseDisjoint members)
    (hSubset : ∀ j ∈ complete, members j ⊆ blocks)
    (hCard : ∀ j ∈ complete, (members j).card ≤ K)
    (hFull : ∀ j ∈ complete, ∀ i ∈ members j, w i = d i) :
    (∑ j ∈ complete, (∑ i ∈ members j, w i) ^ 2) ≤
      (K : ℝ) * ∑ i ∈ blocks, d i ^ 2 := by
  have hc : ∀ j ∈ complete, (∑ i ∈ members j, w i) ^ 2 ≤
      (K : ℝ) * ∑ i ∈ members j, d i ^ 2 := by
    intro j hj
    have hw : (∑ i ∈ members j, w i) = ∑ i ∈ members j, d i :=
      sum_congr rfl (hFull j hj)
    rw [hw]
    apply (sq_sum_le_card_mul_sum_sq).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard j hj)
      (sum_nonneg (fun i _ ↦ sq_nonneg (d i)))
  calc
    _ ≤ ∑ j ∈ complete, (K : ℝ) * ∑ i ∈ members j, d i ^ 2 := sum_le_sum hc
    _ = (K : ℝ) * ∑ i ∈ complete.biUnion members, d i ^ 2 := by
      rw [sum_biUnion hDisjoint, mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ sq_nonneg (d i))
      intro i hi
      obtain ⟨j, hj, hmem⟩ := mem_biUnion.mp hi
      exact hSubset j hj hmem

/-- The at-most-two partially visible original blocks pay the exceptional edge budget. -/
theorem endpoint_score_le (blocks endpoint : Finset ι) (d : ι → ℝ)
    {K : ℕ} (hK : 1 ≤ K) {M : ℝ}
    (hSubset : endpoint ⊆ blocks) (hCard : endpoint.card ≤ 2 * K)
    {E B : ℝ} (hB : B ≤ 2 * M / (K : ℝ))
    (hScore : E ≤ ∑ i ∈ endpoint, (d i + d i / (K : ℝ)) + B)
    (hd : ∀ i ∈ endpoint, 0 ≤ d i) :
    E ≤ 2 * Real.sqrt (2 * (K : ℝ)) * Real.sqrt (∑ i ∈ blocks, d i ^ 2) +
      2 * M / (K : ℝ) := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs : (∑ i ∈ endpoint, d i) ≤
      Real.sqrt (2 * (K : ℝ)) * Real.sqrt (∑ i ∈ blocks, d i ^ 2) := by
    apply sum_le_sqrt_mul_sqrt _ _
    · exact_mod_cast hCard
    exact sum_le_sum_of_subset_of_nonneg hSubset (fun i _ _ ↦ sq_nonneg (d i))
  have hdbl : (∑ i ∈ endpoint, (d i + d i / (K : ℝ))) ≤
      2 * ∑ i ∈ endpoint, d i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hdK : d i / (K : ℝ) ≤ d i := by
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < K)).mpr
      have hm := mul_le_mul_of_nonneg_left hKR (hd i hi)
      simpa using hm
    linarith only [hdK]
  linarith only [hs, hdbl, hScore, hB]

theorem boundary_debit_le (boundary : Finset ι) (debit : ι → ℝ) {K M : ℝ}
    (hK : 0 < K) (hM : 0 ≤ M) (hCard : boundary.card ≤ 2)
    (hDebit : ∀ i ∈ boundary, debit i ≤ M / K) :
    (∑ i ∈ boundary, debit i) ≤ 2 * M / K := by
  calc
    _ ≤ ∑ _i ∈ boundary, M / K := sum_le_sum hDebit
    _ ≤ 2 * (M / K) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (div_nonneg hM hK.le)
    _ = _ := by rw [mul_div_assoc]

end Sums

section Groups

/-- Put adjacent indices of the compressed light-block sequence in groups of size K. -/
def groupMembers (n K j : ℕ) : Finset ℕ :=
  (range n).filter (fun i ↦ i / K = j)

theorem groupMembers_card_le (n K j : ℕ) (hK : 0 < K) :
    (groupMembers n K j).card ≤ K := by
  calc
    _ ≤ (range K).card := by
      apply card_le_card_of_injOn (fun i ↦ i % K)
      · intro i _
        exact mem_range.mpr (Nat.mod_lt i hK)
      · intro i hi l hl he
        change i % K = l % K at he
        have hij := (mem_filter.mp hi).2
        have hlj := (mem_filter.mp hl).2
        have hai := Nat.mod_add_div i K
        have hal := Nat.mod_add_div l K
        rw [hij, he] at hai
        rw [hlj] at hal
        exact hai.symm.trans hal
    _ = K := card_range K

theorem groupMembers_disjoint (n K : ℕ) (groups : Finset ℕ) :
    (groups : Set ℕ).PairwiseDisjoint (groupMembers n K) := by
  intro j _ l _ hjl
  apply disjoint_left.mpr
  intro i hi hl
  exact hjl ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hl).2)

/-- Every member of a group strictly between the endpoint groups is fully interior. -/
theorem groupMembers_interior {n K lo hi j : ℕ}
    (hlo : lo / K < j) (hhi : j < hi / K) :
    groupMembers n K j ⊆ Ioo lo hi := by
  intro i hi'
  have hij := (mem_filter.mp hi').2
  apply mem_Ioo.mpr
  constructor
  · by_contra! h
    exact (not_le_of_gt hlo) (hij ▸ Nat.div_le_div_right h)
  · by_contra! h
    exact (not_le_of_gt hhi) (hij ▸ Nat.div_le_div_right h)

/-- Visible light indices belonging to groups with at least one block that is not full. -/
def partialLightIndices (n K lo hi : ℕ) (full : ℕ → Prop) : Finset ℕ := by
  classical
  exact ((Icc lo hi) ∩ range n).filter
    (fun i ↦ ¬ ∀ j ∈ groupMembers n K (i / K), full j)

theorem partial_light_card_le_two_mul {n K lo hi : ℕ} (hK : 0 < K) {full : ℕ → Prop}
    (hFull : ∀ i, lo < i → i < hi → full i) :
    (partialLightIndices n K lo hi full).card ≤ 2 * K := by
  classical
  let left := groupMembers n K (lo / K)
  let right := groupMembers n K (hi / K)
  have hs : partialLightIndices n K lo hi full ⊆ left ∪ right := by
    intro i hi'
    obtain ⟨hvis, hpartial⟩ := mem_filter.mp hi'
    obtain ⟨hI, hn⟩ := mem_inter.mp hvis
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
    by_cases hleft : i / K = lo / K
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, hleft⟩)
    by_cases hright : i / K = hi / K
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, hright⟩)
    have hlow : lo / K < i / K :=
      lt_of_le_of_ne (Nat.div_le_div_right hlo) (Ne.symm hleft)
    have hhigh : i / K < hi / K :=
      lt_of_le_of_ne (Nat.div_le_div_right hhi) hright
    apply False.elim
    apply hpartial
    intro j hj
    obtain ⟨hl, hh⟩ := mem_Ioo.mp (groupMembers_interior hlow hhigh hj)
    exact hFull j hl hh
  calc
    _ ≤ (left ∪ right).card := card_le_card hs
    _ ≤ left.card + right.card := card_union_le _ _
    _ ≤ K + K := add_le_add (groupMembers_card_le n K _ hK) (groupMembers_card_le n K _ hK)
    _ = 2 * K := by omega

/-- Only the two boundary positions can be visible but not full in an ordinary block list. -/
theorem partial_block_card_le_two (lo hi : ℕ) (full : ℕ → Prop) [DecidablePred full]
    (hFull : ∀ i, lo < i → i < hi → full i) :
    ((Icc lo hi).filter (fun i ↦ ¬ full i)).card ≤ 2 := by
  calc
    _ ≤ ({lo, hi} : Finset ℕ).card := by
      apply card_le_card
      intro i hi'
      obtain ⟨hI, hn⟩ := mem_filter.mp hi'
      obtain ⟨hl, hh⟩ := mem_Icc.mp hI
      simp only [mem_insert, mem_singleton]
      by_contra! he
      exact hn (hFull i (lt_of_le_of_ne hl he.1.symm) (lt_of_le_of_ne hh he.2))
    _ ≤ 2 := (card_insert_le _ _).trans (by simp)

end Groups

private theorem sum_successor_interval (f : ℕ → ℝ) (p q : ℕ) :
    (∑ j ∈ Ico p q, f (j + 1)) = ∑ j ∈ Ioc p q, f j := by
  apply sum_bij (fun j _ ↦ j + 1)
  · intro j hj
    have h := mem_Ico.mp hj
    exact mem_Ioc.mpr (by omega)
  · intro i _ j _ he
    omega
  · intro j hj
    have h := mem_Ioc.mp hj
    exact ⟨j - 1, mem_Ico.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- Switch outgoing to incoming virtual scores by paying the two endpoint terms. -/
theorem complete_virtual_score_le (W linear movement : ℕ → ℝ) {p q : ℕ} (hpq : p ≤ q)
    (hW : 0 ≤ W p) (hLast : linear q ≤ W q) (hFirst : movement p ≤ 1) {B : ℝ}
    (hOutgoing : (∑ j ∈ Ico p q, (linear j + 2 * W (j + 1) * movement (j + 1))) ≤ B) :
    (∑ j ∈ Icc p q, (linear j + 2 * W j * movement j)) ≤ B + W q + 2 * W p := by
  have hLastSet : Icc p q = insert q (Ico p q) := by
    ext j
    simp only [mem_Icc, mem_insert, mem_Ico]
    omega
  have hFirstSet : Icc p q = insert p (Ioc p q) := by
    ext j
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  have hl : (∑ j ∈ Icc p q, linear j) = linear q + ∑ j ∈ Ico p q, linear j := by
    rw [hLastSet, sum_insert (by simp)]
  have hm : (∑ j ∈ Icc p q, 2 * W j * movement j) =
      2 * W p * movement p + ∑ j ∈ Ioc p q, 2 * W j * movement j := by
    rw [hFirstSet, sum_insert (by simp)]
  have hFirstCost := mul_le_mul_of_nonneg_left hFirst (show 0 ≤ 2 * W p by positivity)
  rw [sum_add_distrib, sum_successor_interval (fun j ↦ 2 * W j * movement j)] at hOutgoing
  rw [sum_add_distrib, hl, hm]
  linarith only [hOutgoing, hFirstCost, hLast]

/-- Energy with group caps W_j and outgoing prices 2 W_{j+1}. -/
theorem complete_virtual_energy_le (W g : ℕ → ℝ) (p q : ℕ)
    (hW : ∀ j ∈ Icc p q, 0 ≤ W j) (hg : ∀ j ∈ Ico p q, |g j| ≤ W j) :
    (∑ j ∈ Ico p q, (g j ^ 2 + 2 * W (j + 1) * |g j|)) ≤
      3 * ∑ j ∈ Icc p q, W j ^ 2 := by
  have hc : Ico p q ⊆ Icc p q := fun j hj ↦
    mem_Icc.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.le⟩
  have hd : Ioc p q ⊆ Icc p q := fun j hj ↦
    mem_Icc.mpr ⟨(mem_Ioc.mp hj).1.le, (mem_Ioc.mp hj).2⟩
  have hsum : (∑ j ∈ Ico p q, (g j ^ 2 + 2 * W (j + 1) * |g j|)) ≤
      ∑ j ∈ Ico p q, (2 * W j ^ 2 + W (j + 1) ^ 2) := by
    apply sum_le_sum
    intro j hj
    have h' := mem_Ico.mp hj
    have hn := hW (j + 1) (mem_Icc.mpr (by omega))
    have hsq : g j ^ 2 ≤ W j ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (hW j (hc hj))).mpr (hg j hj)
    have hmul := mul_le_mul_of_nonneg_left (hg j hj) (show 0 ≤ 2 * W (j + 1) by positivity)
    nlinarith only [hsq, hmul, sq_nonneg (W j - W (j + 1))]
  have hdecomp : (∑ j ∈ Ico p q, (2 * W j ^ 2 + W (j + 1) ^ 2)) =
      2 * (∑ j ∈ Ico p q, W j ^ 2) + ∑ j ∈ Ioc p q, W j ^ 2 := by
    rw [sum_add_distrib, ← mul_sum, sum_successor_interval (fun j ↦ W j ^ 2)]
  rw [hdecomp] at hsum
  have hfirst := sum_le_sum_of_subset_of_nonneg (f := fun j ↦ W j ^ 2) hc
    (fun j _ _ ↦ sq_nonneg (W j))
  have hsecond := sum_le_sum_of_subset_of_nonneg (f := fun j ↦ W j ^ 2) hd
    (fun j _ _ ↦ sq_nonneg (W j))
  linarith only [hsum, hfirst, hsecond]

/-- Sum the complete, endpoint, and heavy charges, absorbing boundary costs by sqrt(S). -/
theorem assemble_interval_budget {T M K L C S complete endpoint heavy score : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hS : 1 ≤ S)
    (hComplete : complete ≤ C * L * (Real.sqrt K * Real.sqrt S))
    (hPartial : endpoint ≤ 2 * Real.sqrt (2 * K) * Real.sqrt S + 2 * M / K)
    (hHeavy : heavy ≤ Real.sqrt (T / M) * Real.sqrt S)
    (hScore : score ≤ complete + endpoint + heavy) :
    score ≤ (Real.sqrt (T / M) + (C * L + 3) * Real.sqrt K + 2 * M / K) * Real.sqrt S := by
  have hSroot : 1 ≤ Real.sqrt S := by simpa using Real.sqrt_le_sqrt hS
  have hTwo : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hp := Real.sqrt_nonneg (2 : ℝ)
    exact (sq_le_sq₀ hp (show (0 : ℝ) ≤ 3 / 2 by norm_num)).mp (by rw [hsq]; norm_num)
  have hpart : 2 * Real.sqrt (2 * K) * Real.sqrt S ≤
      3 * Real.sqrt K * Real.sqrt S := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h := mul_le_mul_of_nonneg_right hTwo
      (show 0 ≤ Real.sqrt K * Real.sqrt S by positivity)
    nlinarith only [h]
  have hbd := mul_le_mul_of_nonneg_left hSroot
    (show 0 ≤ 2 * M / K by positivity)
  nlinarith only [hScore, hComplete, hPartial, hHeavy, hpart, hbd]

section Interval

variable {ι κ : Type*} [DecidableEq ι]

/-- A complete finite interval bound from its three classes of block scores. -/
theorem interval_score_le
    (blocks endpoint : Finset ι) (complete : Finset κ) (members : κ → Finset ι)
    (w d : ι → ℝ) {K : ℕ} (hK : 1 ≤ K) {T M L C : ℝ}
    (hM : 0 < M) (hCL : 0 ≤ C * L)
    (hW : ∀ i ∈ blocks, 0 ≤ w i) (hD : ∀ i ∈ endpoint, 0 ≤ d i)
    (hT : (∑ i ∈ blocks, w i) ≤ T) (hS : 1 ≤ ∑ i ∈ blocks, d i ^ 2)
    (hDisjoint : (complete : Set κ).PairwiseDisjoint members)
    (hGroupSubset : ∀ j ∈ complete, members j ⊆ blocks)
    (hGroupCard : ∀ j ∈ complete, (members j).card ≤ K)
    (hGroupFull : ∀ j ∈ complete, ∀ i ∈ members j, w i = d i)
    (hPartialSubset : endpoint ⊆ blocks) (hPartialCard : endpoint.card ≤ 2 * K)
    {completeScore partialScore heavyScore score boundaryCost : ℝ}
    (hComplete : completeScore ≤ C * L * Real.sqrt
      (∑ j ∈ complete, (∑ i ∈ members j, w i) ^ 2))
    (hBoundary : boundaryCost ≤ 2 * M / (K : ℝ))
    (hPartial : partialScore ≤ ∑ i ∈ endpoint, (d i + d i / (K : ℝ)) + boundaryCost)
    (hHeavy : heavyScore ≤ ∑ i ∈ blocks.filter (fun i ↦ M < w i), d i)
    (hScore : score ≤ completeScore + partialScore + heavyScore) :
    score ≤
      (Real.sqrt (T / M) + (C * L + 3) * Real.sqrt (K : ℝ) + 2 * M / (K : ℝ)) *
        Real.sqrt (∑ i ∈ blocks, d i ^ 2) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hg := complete_group_squares_le blocks complete members w d K
    hDisjoint hGroupSubset hGroupCard hGroupFull
  have hg' := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_mul hKR.le] at hg'
  exact assemble_interval_budget hM hKR hS
    (hComplete.trans (mul_le_mul_of_nonneg_left hg' hCL))
    (endpoint_score_le blocks endpoint d hK hPartialSubset hPartialCard hBoundary hPartial hD)
    (hHeavy.trans (discarded_heavy_le blocks w d hM hW hT)) hScore

end Interval

/-- M = ρ³ and K = ρ² balance the three powers whenever T ≤ ρ⁵. -/
theorem fifth_root_parameters (T ρ : ℕ) (hρ : 1 ≤ ρ) (hT : T ≤ ρ ^ 5) :
    Real.sqrt ((T : ℝ) / (ρ : ℝ) ^ 3) ≤ (ρ : ℝ) ∧
      Real.sqrt ((ρ ^ 2 : ℕ) : ℝ) = (ρ : ℝ) ∧
      (ρ : ℝ) ^ 3 / ((ρ ^ 2 : ℕ) : ℝ) = (ρ : ℝ) := by
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have hT' : (T : ℝ) ≤ (ρ : ℝ) ^ 5 := by exact_mod_cast hT
  constructor
  · have hd : (T : ℝ) / (ρ : ℝ) ^ 3 ≤ (ρ : ℝ) ^ 2 := by
      apply (div_le_iff₀ (pow_pos hρR _)).mpr
      rwa [← pow_add]
    exact (Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_sq hρR.le)
  push_cast
  refine ⟨Real.sqrt_sq hρR.le, ?_⟩
  apply (div_eq_iff (pow_ne_zero _ hρR.ne')).mpr
  ring

/-- Instantiating the integer parameters leaves a fifth-root factor times the chosen logarithm. -/
theorem fifth_root_interval_score (T ρ : ℕ) (hρ : 1 ≤ ρ) (hT : T ≤ ρ ^ 5)
    {L C S score : ℝ}
    (hScore : score ≤ (Real.sqrt ((T : ℝ) / (ρ : ℝ) ^ 3) +
      (C * L + 3) * Real.sqrt ((ρ ^ 2 : ℕ) : ℝ) +
      2 * (ρ : ℝ) ^ 3 / ((ρ ^ 2 : ℕ) : ℝ)) * Real.sqrt S) :
    score ≤ (ρ : ℝ) * (C * L + 6) * Real.sqrt S := by
  obtain ⟨hHeavy, hGroup, hEdge⟩ := fifth_root_parameters T ρ hρ hT
  rw [hGroup, mul_div_assoc, hEdge] at hScore
  refine hScore.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg S))
  nlinarith only [hHeavy]

/-- The ceiling of the real fifth root supplies an admissible integer parameter. -/
theorem integer_fifth_root_exists (T : ℕ) (hT : 1 ≤ T) :
    ∃ ρ : ℕ, 1 ≤ ρ ∧ T ≤ ρ ^ 5 ∧ (ρ : ℝ) < (T : ℝ) ^ ((5 : ℝ)⁻¹) + 1 := by
  let A := (T : ℝ) ^ ((5 : ℝ)⁻¹)
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hA : 1 ≤ A := Real.one_le_rpow hTR (by norm_num)
  have hp : A ^ (5 : ℕ) = (T : ℝ) :=
    Real.rpow_inv_natCast_pow (n := 5) (by positivity) (by decide)
  have hc : (0 : ℝ) < A := zero_lt_one.trans_le hA
  have hceil := Nat.le_ceil A
  refine ⟨⌈A⌉₊, Nat.one_le_ceil_iff.mpr hc, ?_, Nat.ceil_lt_add_one hc.le⟩
  have hpow := pow_le_pow_left₀ hc.le hceil (5 : ℕ)
  rw [hp] at hpow
  exact_mod_cast hpow

def tunedLog (T : ℝ) : ℝ := 1 + Real.log (2 * T)

def tunedRoot (T : ℝ) : ℝ := (T * tunedLog T ^ 2) ^ ((5 : ℝ)⁻¹)

def tunedCutoff (T : ℝ) : ℝ := max 1 (T / tunedRoot T ^ 2)

def tunedGroupSize (T : ℝ) : ℕ := ⌈tunedCutoff T / tunedRoot T⌉₊

private theorem tunedLog_ge_one {T : ℝ} (hT : 1 ≤ T) : 1 ≤ tunedLog T := by
  have hp := Real.log_nonneg (show 1 ≤ 2 * T by linarith)
  unfold tunedLog
  linarith

private theorem tunedLog_cube_le {T : ℝ} (hT : 1 ≤ T) : tunedLog T ^ 3 ≤ 128 * T := by
  let U := (2 * T) ^ ((3 : ℝ)⁻¹)
  have hU : 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hUcube : U ^ (3 : ℕ) = 2 * T :=
    Real.rpow_inv_natCast_pow (n := 3) (by linarith) (by decide)
  have hlog := Real.log_le_rpow_div (show 0 ≤ 2 * T by linarith) (by norm_num : 0 < (3 : ℝ)⁻¹)
  have hL : tunedLog T ≤ 4 * U := by
    change Real.log (2 * T) ≤ U / (3 : ℝ)⁻¹ at hlog
    norm_num at hlog
    unfold tunedLog
    linarith
  calc
    _ ≤ (4 * U) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (zero_le_one.trans (tunedLog_ge_one hT)) hL _
    _ = 128 * T := by rw [mul_pow, hUcube]; ring

/-- The tuned scale A = (T(1+log(2T))²)^(1/5) bounds all three terms after ceiling. -/
theorem logarithmic_parameters (T : ℝ) (hT : 1 ≤ T) :
    1 ≤ tunedCutoff T ∧ 1 ≤ tunedGroupSize T ∧
    Real.sqrt (T / tunedCutoff T) ≤ tunedRoot T ∧
    tunedCutoff T / (tunedGroupSize T : ℝ) ≤ tunedRoot T ∧
    tunedLog T * Real.sqrt (tunedGroupSize T : ℝ) ≤ 5 * tunedRoot T := by
  let A := tunedRoot T
  let L := tunedLog T
  let M := tunedCutoff T
  let K := tunedGroupSize T
  have hL : 1 ≤ L := tunedLog_ge_one hT
  have hL0 : 0 ≤ L := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hbase : 1 ≤ T * L ^ 2 := by
    calc
      1 = 1 * (1 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := mul_le_mul hT (pow_le_pow_left₀ (by norm_num) hL _) (by norm_num) hT0
  have hA : 1 ≤ A := Real.one_le_rpow hbase (by norm_num)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hApow : A ^ (5 : ℕ) = T * L ^ 2 :=
    Real.rpow_inv_natCast_pow (n := 5) (by positivity) (by decide)
  have hLrel : L ≤ 3 * A := by
    have hc : L ^ 3 ≤ 128 * T := tunedLog_cube_le hT
    have hh : L ^ 5 ≤ (3 * A) ^ 5 := by
      calc
        L ^ 5 = L ^ 3 * L ^ 2 := by ring
        _ ≤ (128 * T) * L ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg L)
        _ = 128 * A ^ 5 := by rw [hApow]; ring
        _ ≤ 3 ^ (5 : ℕ) * A ^ 5 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hA0.le _)
        _ = _ := by rw [mul_pow]
    exact (pow_le_pow_iff_left₀ hL0 (by positivity) (by decide : (5 : ℕ) ≠ 0)).mp hh
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : T / A ^ 2 ≤ M := le_max_right _ _
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hK : 1 ≤ K := Nat.one_le_ceil_iff.mpr (div_pos hM0 hA0)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hCeil : M / A ≤ (K : ℝ) := Nat.le_ceil _
  have hHeavy : Real.sqrt (T / M) ≤ A := by
    have hp := (div_le_iff₀ (pow_pos hA0 2)).mp hM'
    have hl : T / M ≤ A ^ 2 :=
      (div_le_iff₀ hM0).mpr (by simpa only [mul_comm] using hp)
    exact (Real.sqrt_le_sqrt hl).trans_eq (Real.sqrt_sq hA0.le)
  have hEdge : M / (K : ℝ) ≤ A := by
    have hp := (div_le_iff₀ hA0).mp hCeil
    exact (div_le_iff₀ hK0).mpr (by simpa only [mul_comm] using hp)
  have hKupper : (K : ℝ) ≤ 2 + T / A ^ 3 := by
    have hm : M ≤ 1 + T / A ^ 2 := by
      apply max_le
      · linarith [div_nonneg hT0 (sq_nonneg A)]
      · linarith
    have hm' := div_le_div_of_nonneg_right hm hA0.le
    rw [add_div] at hm'
    have hOne : 1 / A ≤ 1 := (div_le_iff₀ hA0).mpr (by simpa using hA)
    have hEq : T / A ^ 2 / A = T / A ^ 3 := by rw [div_div, ← pow_succ]
    rw [hEq] at hm'
    have hu : (K : ℝ) < M / A + 1 := Nat.ceil_lt_add_one (div_nonneg hM0.le hA0.le)
    linarith only [hm', hOne, hu]
  have hAux : T / A ^ 3 * L ^ 2 = A ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 hA0.ne'), ← pow_add]
    exact hApow.symm
  have hGroupSq : (L * Real.sqrt (K : ℝ)) ^ 2 ≤ (5 * A) ^ 2 := by
    have hp := mul_le_mul_of_nonneg_right hKupper (sq_nonneg L)
    have hl := pow_le_pow_left₀ hL0 hLrel (2 : ℕ)
    rw [mul_pow, Real.sq_sqrt hK0.le]
    have hA' := sq_nonneg A
    nlinarith only [hp, hl, hAux, hA']
  have hGroup := (sq_le_sq₀ (show 0 ≤ L * Real.sqrt (K : ℝ) by positivity)
    (show 0 ≤ 5 * A by positivity)).mp hGroupSq
  exact ⟨hM, hK, hHeavy, hEdge, hGroup⟩

/-- Exact logarithmic tuning turns the finite accounting into the claimed competitive factor. -/
theorem logarithmic_interval_score (T : ℝ) (hT : 1 ≤ T) {C S score : ℝ} (hC : 0 ≤ C)
    (hScore : score ≤
      (Real.sqrt (T / tunedCutoff T) +
        (C * tunedLog T + 3) * Real.sqrt (tunedGroupSize T : ℝ) +
        2 * tunedCutoff T / (tunedGroupSize T : ℝ)) * Real.sqrt S) :
    score ≤ (5 * C + 18) * tunedRoot T * Real.sqrt S := by
  obtain ⟨_, _, hHeavy, hEdge, hGroup⟩ := logarithmic_parameters T hT
  have hM := mul_le_mul_of_nonneg_left hGroup hC
  have hsmall : Real.sqrt (tunedGroupSize T : ℝ) ≤ 5 * tunedRoot T := by
    have h' := mul_le_mul_of_nonneg_right (tunedLog_ge_one hT)
      (Real.sqrt_nonneg (tunedGroupSize T : ℝ))
    simpa only [one_mul] using h'.trans hGroup
  refine hScore.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg S))
  rw [mul_div_assoc]
  nlinarith only [hHeavy, hEdge, hM, hsmall]

end

end MovementRegret.SimultaneousAssembly
