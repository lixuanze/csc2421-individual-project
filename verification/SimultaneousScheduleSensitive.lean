import SimultaneousPartition
import SimultaneousInterpolation
import SimultaneousAssembly

/-!
# Simultaneous regret with an outgoing-price cutoff

The finite accounting keeps the count of expensive forward joins and the
actual cutoff on moves out of retained blocks. Rounds are indexed from zero.
-/

namespace MovementRegret.SimultaneousScheduleSensitive

open Finset SimultaneousPartition SimultaneousInterpolation SimultaneousAssembly

noncomputable section

/-- The endpoints of all forward blocks, including the terminal block. -/
def blockEnds (T : ℕ) (G : ℝ) (price : ℕ → ℝ) : Finset ℕ :=
  (range T).filter (endsBlock T G price)

theorem mem_blockEnds {T t : ℕ} {G : ℝ} {price : ℕ → ℝ} :
    t ∈ blockEnds T G price ↔ endsBlock T G price t := by
  simp [blockEnds, endsBlock, and_assoc]

/-- The terminal block has no outgoing movement charge. -/
def exitPrice (T : ℕ) (price : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t + 1 < T then price (t + 1) else 0

/-- Ignore the source blocks of expensive forward joins. -/
def expensiveEnds (T : ℕ) (G : ℝ) (price : ℕ → ℝ) (ρ : ℝ) : Finset ℕ :=
  (blockEnds T G price).filter (fun t ↦ G * ρ < exitPrice T price t)

/-- The interpolation flag marks the end of a retained block. -/
def retainedEnd (T : ℕ) (G : ℝ) (price : ℕ → ℝ) (ρ : ℝ) (t : ℕ) : Bool :=
  decide (endsBlock T G price t ∧ exitPrice T price t ≤ G * ρ)

/-- The gradient is retained precisely when its block's exit is cheap enough. -/
def retainedRound (T : ℕ) (G : ℝ) (price : ℕ → ℝ) (ρ : ℝ) (t : ℕ) : Bool :=
  decide (t < T ∧ exitPrice T price (blockEnd T G price t) ≤ G * ρ)

theorem retainedEnd_eq_true {T t : ℕ} {G ρ : ℝ} {price : ℕ → ℝ} :
    retainedEnd T G price ρ t = true ↔
      endsBlock T G price t ∧ exitPrice T price t ≤ G * ρ :=
  decide_eq_true_iff

theorem retainedRound_of_mem_source {T t s : ℕ} {G ρ : ℝ} {price : ℕ → ℝ}
    (ht : endsBlock T G price t) (hs : s ∈ sourceBlock G price t) :
    retainedRound T G price ρ s = retainedEnd T G price ρ t := by
  have hlt := (mem_Icc.mp hs).2.trans_lt ht.1
  simp [retainedRound, retainedEnd, hlt, ht, blockEnd_of_mem_source ht hs]

theorem expensiveEnds_iff_join {T t : ℕ} {G ρ : ℝ} {price : ℕ → ℝ}
    (hcap : 0 ≤ G * ρ) :
    t ∈ expensiveEnds T G price ρ ↔
      t + 1 < T ∧ cutAfter G price t ∧ G * ρ < price (t + 1) := by
  by_cases ht : t + 1 < T
  · have hne : t + 1 ≠ T := ne_of_lt ht
    have htt : t < T := by omega
    simp [expensiveEnds, mem_blockEnds, endsBlock, exitPrice, ht, hne, htt]
  · simp [expensiveEnds, exitPrice, ht, not_lt.mpr hcap]

/-- The total source mass of the forward blocks is bounded by the horizon. -/
theorem source_mass_le_horizon (T : ℕ) (G : ℝ) (price : ℕ → ℝ) :
    (∑ t ∈ blockEnds T G price, (blockLength G price t : ℝ)) ≤ T := by
  let ends := blockEnds T G price
  have hd : (ends : Set ℕ).PairwiseDisjoint (sourceBlock G price) := by
    intro t ht s hs hne
    have ht' := mem_blockEnds.mp ht
    have hs' := mem_blockEnds.mp hs
    rcases lt_or_gt_of_ne hne with h | h
    · exact sourceBlock_disjoint ht' hs' h
    · exact (sourceBlock_disjoint hs' ht' h).symm
  have hu : ends.biUnion (sourceBlock G price) ⊆ range T := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := mem_biUnion.mp hs
    exact mem_range.mpr ((mem_Icc.mp hst).2.trans_lt (mem_blockEnds.mp ht).1)
  have hn : (∑ t ∈ ends, blockLength G price t) ≤ T := by
    have hc := card_le_card hu
    rwa [card_range, card_biUnion hd, sum_congr rfl
      (fun t _ ↦ sourceBlock_card G price t)] at hc
  exact_mod_cast hn

/-- The actual expensive-join count satisfies the universal horizon-over-cutoff bound. -/
theorem expensive_count_le (T : ℕ) {G ρ : ℝ} (hG : 0 < G) (hρ : 0 < ρ)
    (price : ℕ → ℝ) :
    ((expensiveEnds T G price ρ).card : ℝ) ≤ (T : ℝ) / ρ := by
  have hsub : expensiveEnds T G price ρ ⊆
      (blockEnds T G price).filter (fun t ↦ ρ < (blockLength G price t : ℝ)) := by
    intro t ht
    obtain ⟨hreal, hcut, hprice⟩ :=
      (expensiveEnds_iff_join (show 0 ≤ G * ρ by positivity)).mp ht
    refine mem_filter.mpr ⟨mem_blockEnds.mpr ⟨by omega, Or.inr hcut⟩, ?_⟩
    exact (mul_lt_mul_left hG).mp (hprice.trans hcut)
  exact (show ((expensiveEnds T G price ρ).card : ℝ) ≤ _ by
    exact_mod_cast card_le_card hsub).trans
      (heavy_card_le (blockEnds T G price) (fun t ↦ (blockLength G price t : ℝ))
        hρ (fun _ _ ↦ by positivity) (source_mass_le_horizon T G price))

theorem ignored_fragments_le (T : ℕ) (G : ℝ) (price : ℕ → ℝ) (ρ : ℝ) (d : ℕ → ℝ) :
    (∑ t ∈ expensiveEnds T G price ρ, d t) ≤
      Real.sqrt (expensiveEnds T G price ρ).card *
        Real.sqrt (∑ t ∈ blockEnds T G price, d t ^ 2) := by
  apply sum_le_sqrt_mul_sqrt _ _ le_rfl
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ ↦ sq_nonneg (d t))

section Moves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every interpolation edge has the announced cap in original units. -/
theorem retained_edge_cost_le {T K t : ℕ} (hK : 0 < K) {G ρ D : ℝ}
    (hcap : 0 ≤ G * ρ) (hD : 0 ≤ D) (price : ℕ → ℝ) (z : ℕ → E)
    (ht : t + 1 < T) (hp : 0 ≤ price (t + 1))
    (hdiam : ∀ j, ‖z (j + 1) - z j‖ ≤ D) :
    price (t + 1) *
      ‖action K (retainedEnd T G price ρ) z (t + 1) -
        action K (retainedEnd T G price ρ) z t‖ ≤ G * ρ * D / (K : ℝ) := by
  apply action_edge_cost_le hK _ z t hp hcap hD _ hdiam
  intro h
  simpa [exitPrice, ht] using (retainedEnd_eq_true.mp h).2

/-- An interval-internal exit whose source block is only partially visible. -/
def boundaryExits (T : ℕ) (G : ℝ) (price : ℕ → ℝ) (ρ : ℝ) (a b : ℕ) : Finset ℕ :=
  (blockEnds T G price).filter (fun t ↦
    blockStart G price t < a ∧ a ≤ t ∧ t < b ∧ retainedEnd T G price ρ t = true)

theorem boundary_exits_card_le_one (T : ℕ) (G : ℝ) (price : ℕ → ℝ) (ρ : ℝ)
    (a b : ℕ) : (boundaryExits T G price ρ a b).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht s hs
  obtain ⟨htEnd, htStart, hat, _, _⟩ := mem_filter.mp ht
  obtain ⟨hsEnd, hsStart, has, _, _⟩ := mem_filter.mp hs
  obtain h | h | h := lt_trichotomy t s
  · exact False.elim ((disjoint_left.mp
      (sourceBlock_disjoint (mem_blockEnds.mp htEnd) (mem_blockEnds.mp hsEnd) h))
        (mem_Icc.mpr ⟨htStart.le, hat⟩) (mem_Icc.mpr ⟨hsStart.le, has⟩))
  · exact h
  · exact False.elim ((disjoint_left.mp
      (sourceBlock_disjoint (mem_blockEnds.mp hsEnd) (mem_blockEnds.mp htEnd) h))
        (mem_Icc.mpr ⟨hsStart.le, has⟩) (mem_Icc.mpr ⟨htStart.le, hat⟩))

theorem boundary_debit_le {T K a b : ℕ} (hK : 0 < K) (hb : b < T) {G ρ D : ℝ}
    (hcap : 0 ≤ G * ρ) (hD : 0 ≤ D) (price : ℕ → ℝ) (z : ℕ → E)
    (hp : ∀ t, 0 ≤ price t) (hdiam : ∀ j, ‖z (j + 1) - z j‖ ≤ D) :
    (∑ t ∈ boundaryExits T G price ρ a b, price (t + 1) *
      ‖action K (retainedEnd T G price ρ) z (t + 1) -
        action K (retainedEnd T G price ρ) z t‖) ≤ G * ρ * D / (K : ℝ) := by
  calc
    _ ≤ ∑ _t ∈ boundaryExits T G price ρ a b, G * ρ * D / (K : ℝ) := by
      apply sum_le_sum
      intro t ht
      have htb := (mem_filter.mp ht).2.2.2.1
      exact retained_edge_cost_le hK hcap hD price z (by omega) (hp _) hdiam
    _ ≤ _ := by
      simpa [nsmul_eq_mul] using
        (mul_le_mul_of_nonneg_right
          (show ((boundaryExits T G price ρ a b).card : ℝ) ≤ 1 by
            exact_mod_cast boundary_exits_card_le_one T G price ρ a b)
          (show 0 ≤ G * ρ * D / (K : ℝ) by positivity))

end Moves

/-- A schedule has only finitely many different outgoing-price cutoffs. -/
def cutoffCandidates (T : ℕ) (G : ℝ) (price : ℕ → ℝ) : Finset ℝ :=
  insert 0 ((blockEnds T G price).image (fun t ↦ exitPrice T price t / G))

theorem cutoff_candidates_reduce (T : ℕ) {G ρ : ℝ} (hG : 0 < G) (hρ : 0 ≤ ρ)
    (price : ℕ → ℝ) :
    ∃ r ∈ cutoffCandidates T G price, r ≤ ρ ∧
      expensiveEnds T G price r = expensiveEnds T G price ρ := by
  let viable := (cutoffCandidates T G price).filter (fun r ↦ r ≤ ρ)
  have hzero : 0 ∈ viable := mem_filter.mpr ⟨mem_insert_self _ _, hρ⟩
  let r := viable.max' ⟨0, hzero⟩
  obtain ⟨hrCandidates, hr⟩ := mem_filter.mp (max'_mem viable ⟨0, hzero⟩)
  refine ⟨r, hrCandidates, hr, ?_⟩
  ext t
  simp only [expensiveEnds, mem_filter]
  constructor
  · rintro ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    by_contra! h
    have hnorm : exitPrice T price t / G ≤ ρ :=
      (div_le_iff₀ hG).mpr (by simpa only [mul_comm] using h)
    have hin : exitPrice T price t / G ∈ viable := mem_filter.mpr
      ⟨mem_insert_of_mem (mem_image.mpr ⟨t, ht, rfl⟩), hnorm⟩
    have hmax : exitPrice T price t / G ≤ r := le_max' _ _ hin
    exact (not_le_of_gt hx) (by simpa only [mul_comm] using (div_le_iff₀ hG).mp hmax)
  · rintro ⟨ht, hx⟩
    exact ⟨ht, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr hG.le) hx⟩

/-- This is the finite, normalized interval score estimate after routing complete and
partial groups. The score hypotheses record the obligations of the auxiliary learner
and of the original-to-group comparison. -/
theorem outgoing_cutoff_interval_score_le
    (T : ℕ) (G : ℝ) (price : ℕ → ℝ) (endpoint : Finset ℕ)
    {κ : Type*} (complete : Finset κ) (members : κ → Finset ℕ) (d : ℕ → ℝ)
    {K : ℕ} (hK : 1 ≤ K) {ρ L C : ℝ} (hρ : 0 ≤ ρ) (hCL : 0 ≤ C * L)
    (hD : ∀ i ∈ endpoint, 0 ≤ d i) (hS : 1 ≤ ∑ i ∈ blockEnds T G price, d i ^ 2)
    (hDisjoint : (complete : Set κ).PairwiseDisjoint members)
    (hGroupSubset : ∀ j ∈ complete, members j ⊆ blockEnds T G price)
    (hGroupCard : ∀ j ∈ complete, (members j).card ≤ K)
    (hGroupFull : ∀ j ∈ complete, ∀ i ∈ members j, (blockLength G price i : ℝ) = d i)
    (hPartialSubset : endpoint ⊆ blockEnds T G price) (hPartialCard : endpoint.card ≤ 2 * K)
    {completeScore partialScore ignoredScore score boundaryCost : ℝ}
    (hComplete : completeScore ≤ C * L * Real.sqrt
      (∑ j ∈ complete, (∑ i ∈ members j, (blockLength G price i : ℝ)) ^ 2))
    (hBoundary : boundaryCost ≤ ρ / (K : ℝ))
    (hPartial : partialScore ≤ ∑ i ∈ endpoint, (d i + d i / (K : ℝ)) + boundaryCost)
    (hIgnored : ignoredScore ≤ ∑ i ∈ expensiveEnds T G price ρ, d i)
    (hScore : score ≤ completeScore + partialScore + ignoredScore) :
    score ≤ (Real.sqrt (expensiveEnds T G price ρ).card +
      (C * L + 3) * Real.sqrt (K : ℝ) + ρ / (K : ℝ)) *
        Real.sqrt (∑ i ∈ blockEnds T G price, d i ^ 2) := by
  let S := ∑ i ∈ blockEnds T G price, d i ^ 2
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hgroup := complete_group_squares_le (blockEnds T G price) complete members
    (fun i ↦ (blockLength G price i : ℝ)) d K hDisjoint hGroupSubset hGroupCard hGroupFull
  have hgroup' := Real.sqrt_le_sqrt hgroup
  rw [Real.sqrt_mul hKR.le] at hgroup'
  have hComplete' := hComplete.trans (mul_le_mul_of_nonneg_left hgroup' hCL)
  have hEq : 2 * (ρ / 2) / (K : ℝ) = ρ / (K : ℝ) := by ring
  rw [← hEq] at hBoundary
  have hPart := endpoint_score_le (blockEnds T G price) endpoint d hK hPartialSubset
    hPartialCard hBoundary hPartial hD
  rw [hEq] at hPart
  have hRoot : 1 ≤ Real.sqrt S := by simpa using Real.sqrt_le_sqrt hS
  have hTwo : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [hs]; norm_num)
  have hPartSq : 2 * Real.sqrt (2 * (K : ℝ)) * Real.sqrt S ≤
      3 * Real.sqrt (K : ℝ) * Real.sqrt S := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h := mul_le_mul_of_nonneg_right hTwo
      (show 0 ≤ Real.sqrt (K : ℝ) * Real.sqrt S by positivity)
    nlinarith only [h]
  have hBoundary' := mul_le_mul_of_nonneg_left hRoot
    (show 0 ≤ ρ / (K : ℝ) by positivity)
  have hIgnored' := hIgnored.trans (ignored_fragments_le T G price ρ d)
  change partialScore ≤ 2 * Real.sqrt (2 * (K : ℝ)) * Real.sqrt S + ρ / (K : ℝ) at hPart
  change completeScore ≤ C * L * (Real.sqrt (K : ℝ) * Real.sqrt S) at hComplete'
  change ignoredScore ≤ Real.sqrt (expensiveEnds T G price ρ).card * Real.sqrt S at hIgnored'
  change score ≤ _ * Real.sqrt S
  nlinarith only [hScore, hComplete', hPart, hPartSq, hBoundary', hIgnored']

theorem tuned_group_size_le_horizon (T : ℕ) (hT : 1 ≤ T) :
    tunedGroupSize (T : ℝ) ≤ T := by
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog : 1 ≤ tunedLog (T : ℝ) := by
    unfold tunedLog
    linarith [Real.log_nonneg (show 1 ≤ 2 * (T : ℝ) by linarith)]
  have hroot : 1 ≤ tunedRoot (T : ℝ) := by
    unfold tunedRoot
    apply Real.one_le_rpow _ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le hTR (one_le_pow₀ hlog)
  have hroot2 := one_le_pow₀ (n := 2) hroot
  have hM : tunedCutoff (T : ℝ) ≤ T := by
    apply max_le hTR
    exact (div_le_iff₀ (by positivity)).mpr
      (le_mul_of_one_le_right (by positivity) hroot2)
  unfold tunedGroupSize
  apply Nat.ceil_le.mpr
  exact (div_le_iff₀ (by linarith)).mpr
    (hM.trans (le_mul_of_one_le_right (by positivity) hroot))

/-- The previous worst-case logarithmic fifth-root factor follows from the sharper count. -/
theorem tuned_outgoing_score (T : ℕ) (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G)
    (price : ℕ → ℝ) {C S score : ℝ} (hC : 0 ≤ C)
    (hScore : score ≤
      (Real.sqrt (expensiveEnds T G price (tunedCutoff (T : ℝ))).card +
        (C * tunedLog (T : ℝ) + 3) * Real.sqrt (tunedGroupSize (T : ℝ) : ℝ) +
        tunedCutoff (T : ℝ) / (tunedGroupSize (T : ℝ) : ℝ)) * Real.sqrt S) :
    score ≤ (5 * C + 18) * tunedRoot (T : ℝ) * Real.sqrt S := by
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hcut, hK, _, _, _⟩ := logarithmic_parameters (T : ℝ) hTR
  have hCount := Real.sqrt_le_sqrt
    (expensive_count_le T (ρ := tunedCutoff (T : ℝ)) hG (by linarith) price)
  have hK0 : (0 : ℝ) < tunedGroupSize (T : ℝ) := by
    exact_mod_cast (show 0 < tunedGroupSize (T : ℝ) by omega)
  have hEdge : 0 ≤ tunedCutoff (T : ℝ) / (tunedGroupSize (T : ℝ) : ℝ) :=
    div_nonneg (by linarith) hK0.le
  apply logarithmic_interval_score (T : ℝ) hTR hC
  refine hScore.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg S))
  rw [mul_div_assoc]
  linarith only [hCount, hEdge]

/-- A candidate formed only from announced prices attains the worst-case tuned bound. -/
theorem tuned_candidate_factor (T : ℕ) (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G)
    (price : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ ρ ∈ cutoffCandidates T G price, ∃ K : ℕ, 1 ≤ K ∧ K ≤ T ∧
      Real.sqrt (expensiveEnds T G price ρ).card +
        (C * tunedLog (T : ℝ) + 3) * Real.sqrt (K : ℝ) + ρ / (K : ℝ) ≤
          (5 * C + 18) * tunedRoot (T : ℝ) := by
  let M := tunedCutoff (T : ℝ)
  let K := tunedGroupSize (T : ℝ)
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hM, hK, _, _, _⟩ := logarithmic_parameters (T : ℝ) hTR
  obtain ⟨ρ, hρ, hle, heq⟩ := cutoff_candidates_reduce T hG (show 0 ≤ M by linarith) price
  let F := Real.sqrt (expensiveEnds T G price M).card +
    (C * tunedLog (T : ℝ) + 3) * Real.sqrt (K : ℝ) + M / (K : ℝ)
  have hF : F ≤ (5 * C + 18) * tunedRoot (T : ℝ) := by
    have ht := tuned_outgoing_score T hT hG price (S := 1) (score := F) hC
      (by simp [F, M, K])
    simpa using ht
  refine ⟨ρ, hρ, K, hK, tuned_group_size_le_horizon T hT, ?_⟩
  rw [heq]
  exact (add_le_add_left (div_le_div_of_nonneg_right hle (by positivity)) _).trans hF

/-- The linear and adaptive score bounds give the constant-price competitive factor. -/
theorem constant_price_fallback {n q L C score : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hLinear : score ≤ C * n)
    (hAdaptive : score ≤ C * (q * L + Real.sqrt (q * n * L))) :
    score ≤ 2 * C * Real.sqrt L * min n (Real.sqrt (q * n)) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hRoot : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hLinear' : score ≤ 2 * C * Real.sqrt L * n := by
    have h := mul_le_mul_of_nonneg_left hRoot (show 0 ≤ C * n by positivity)
    have hnonneg : 0 ≤ C * Real.sqrt L * n := by positivity
    nlinarith only [hLinear, h, hnonneg]
  have hFactor : Real.sqrt (q * n * L) = Real.sqrt L * Real.sqrt (q * n) := by
    rw [mul_comm (q * n) L, Real.sqrt_mul hL0]
  have hRoot' : score ≤ 2 * C * Real.sqrt L * Real.sqrt (q * n) := by
    rcases le_total n (q * L) with hSmall | hLarge
    · have hbound : n ≤ Real.sqrt (q * n * L) := by
        apply Real.le_sqrt_of_sq_le
        calc
          n ^ 2 = n * n := by ring
          _ ≤ (q * L) * n := mul_le_mul_of_nonneg_right hSmall hn.le
          _ = q * n * L := by ring
      have h := mul_le_mul_of_nonneg_left hbound hC
      rw [hFactor] at h
      have hnonneg : 0 ≤ C * Real.sqrt L * Real.sqrt (q * n) := by positivity
      nlinarith only [hLinear, h, hnonneg]
    · have hbound : q * L ≤ Real.sqrt (q * n * L) := by
        apply Real.le_sqrt_of_sq_le
        calc
          (q * L) ^ 2 = (q * L) * (q * L) := by ring
          _ ≤ n * (q * L) := mul_le_mul_of_nonneg_right hLarge (by positivity)
          _ = q * n * L := by ring
      have h := mul_le_mul_of_nonneg_left hbound hC
      rw [hFactor] at hAdaptive h
      nlinarith only [hAdaptive, h]
  rcases le_total n (Real.sqrt (q * n)) with h | h
  · simpa only [min_eq_left h] using hLinear'
  · simpa only [min_eq_right h] using hRoot'

#print axioms expensiveEnds_iff_join
#print axioms expensive_count_le
#print axioms retainedRound_of_mem_source
#print axioms ignored_fragments_le
#print axioms retained_edge_cost_le
#print axioms boundary_debit_le
#print axioms cutoff_candidates_reduce
#print axioms outgoing_cutoff_interval_score_le
#print axioms tuned_group_size_le_horizon
#print axioms tuned_outgoing_score
#print axioms tuned_candidate_factor
#print axioms constant_price_fallback

end

end MovementRegret.SimultaneousScheduleSensitive
