import SharpTrajectory

/-! Actual forward blocks grouped by Algorithm 3's saturation clock. -/

namespace CSC2421.SharpTrajectory

open Finset SharpFeeCapacity SimultaneousPartition
noncomputable section

def groupBlocks (T : ℕ) (F L : ℝ) (p : ℕ → ℝ) (j : ℕ) : Finset ℕ :=
  (ends T p).filter fun t ↦ (clock F L p t).1 = j

def groupMass (T : ℕ) (F L : ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ t ∈ groupBlocks T F L p j, (blockLength 1 p t : ℝ)

theorem group_index_mono (F L : ℝ) (p : ℕ → ℝ) :
    Monotone (fun t ↦ (clock F L p t).1) := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [clock, advance]
  split <;> simp

theorem group_index_le_round (F L : ℝ) (p : ℕ → ℝ) (t : ℕ) : (clock F L p t).1 ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [clock, advance]
    split <;> dsimp <;> omega

/-- The cumulative untrimmed allowance on earlier exits of the current group is its
current interpolation weight, by induction through resets. -/
theorem prefix_allowance (F L : ℝ) (p : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ (range t).filter (fun i ↦ (clock F L p i).1 = (clock F L p t).1),
      allowance F L p i = (clock F L p t).2 := by
  induction t with
  | zero => simp [clock]
  | succ t ih =>
    let q := clock F L p t
    let c := allowance F L p t
    by_cases h : 1 ≤ q.2 + c
    · have hn : clock F L p (t + 1) = (q.1 + 1, 0) := if_pos h
      rw [hn]
      apply sum_eq_zero
      intro i hi
      obtain ⟨hit, he⟩ := mem_filter.mp hi
      have hle : (clock F L p i).1 ≤ q.1 := group_index_mono F L p (by
        have := mem_range.mp hit
        omega)
      dsimp only at he
      omega
    · have hn : clock F L p (t + 1) = (q.1, q.2 + c) := if_neg h
      rw [hn]
      simp only [sum_filter, sum_range_succ] at *
      simpa [q, c] using congrArg (fun x ↦ x + allowance F L p t) ih

theorem group_mass_pos {T j : ℕ} {F L : ℝ} {p : ℕ → ℝ}
    (hne : (groupBlocks T F L p j).Nonempty) : 1 ≤ groupMass T F L p j := by
  obtain ⟨i,hi⟩ := hne
  calc
    (1:ℝ) ≤ (blockLength 1 p i : ℝ) := by exact_mod_cast blockLength_pos 1 p i
    _ ≤ _ := single_le_sum (fun t _ ↦ Nat.cast_nonneg (blockLength 1 p t)) hi

/-- Every nonempty physical group satisfies its local block count bound, including the
last (virtual closing) group. Inputs are only nonnegative fees and positive F,L. -/
theorem actual_group_card {T j : ℕ} {F L : ℝ} (hF : 0 < F) (hL : 0 < L)
    {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) (hne : (groupBlocks T F L p j).Nonempty) :
    ((groupBlocks T F L p j).card : ℝ) ≤
      1 + L / F + Real.sqrt (groupMass T F L p j / F) := by
  classical
  let group := groupBlocks T F L p j
  let r := group.max' hne
  let earlier := group.erase r
  let w := fun i ↦ (blockLength 1 p i : ℝ)
  let price := fun i ↦ p (i + 1)
  have hr : r ∈ group := max'_mem _ _
  have hrT := (mem_filter.mp (mem_filter.mp hr).1).2.1
  have hrj := (mem_filter.mp hr).2
  have hcut : ∀ i ∈ earlier, cutAfter 1 p i := by
    intro i hi
    obtain ⟨hne', hmem⟩ := mem_erase.mp hi
    have hi' := (mem_filter.mp (mem_filter.mp hmem).1).2
    have hlt : i < r := lt_of_le_of_ne (le_max' group _ hmem) hne'
    exact hi'.2.resolve_left (by omega)
  have hpre : ∑ i ∈ earlier, capacity F L (w i) (price i) < 1 := by
    calc
      _ = ∑ i ∈ earlier, allowance F L p i := by
        apply sum_congr rfl
        intro i hi
        simp only [allowance, if_pos (hcut i hi), w, price]
      _ ≤ ∑ i ∈ (range r).filter (fun i ↦ (clock F L p i).1 = (clock F L p r).1),
          allowance F L p i := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ allowance_nonneg hF.le hL.le hp i)
        intro i hi
        obtain ⟨hne',hmem⟩ := mem_erase.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (le_max' group _ hmem) hne'),
          (mem_filter.mp hmem).2.trans hrj.symm⟩
      _ = _ := prefix_allowance F L p r
      _ < 1 := (clock_fraction_range hF.le hL.le hp r).2
  have hm : ∑ i ∈ earlier, w i ≤ groupMass T F L p j :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hc := group_card earlier w price hF hL (fun i ↦ by
    change (1:ℝ) ≤ (blockLength 1 p i : ℝ)
    exact_mod_cast blockLength_pos 1 p i)
    (fun i ↦ hp _) (fun i hi ↦ by simpa [w, price, cutAfter] using (hcut i hi).le) hm hpre
  have hcard := card_erase_add_one hr
  have hr' : ((earlier.card:ℝ) + 1) = (group.card:ℝ) := by exact_mod_cast hcard
  rwa [hr'] at hc

/-- Every physical round belongs to the forward block ending at its first subsequent cut. -/
theorem mem_own_source {T t : ℕ} (ht : t < T) (p : ℕ → ℝ) :
    t ∈ sourceBlock 1 p (blockEnd T 1 p t) := by
  let r := blockEnd T 1 p t
  have hr := blockEnd_spec (G := (1:ℝ)) (price := p) ht
  have hstart : ∀ s, t ≤ s → s ≤ r → blockStart 1 p s = blockStart 1 p t := by
    intro s hts
    induction s, hts using Nat.le_induction with
    | base => intro; rfl
    | succ s hts ih =>
      intro hsr
      have hnc : ¬ cutAfter 1 p s := by
        intro h
        have hs : endsBlock T 1 p s := ⟨by have := hr.2.1; change s + 1 ≤ blockEnd T 1 p t at hsr; omega, Or.inr h⟩
        have hu : r ≤ s := blockEnd_le hts hs
        omega
      rw [blockStart_succ, if_neg hnc, ih (by omega)]
  exact mem_Icc.mpr ⟨(hstart r hr.1 le_rfl).le.trans (blockStart_le 1 p t), hr.1⟩

/-- All forward blocks together contain exactly T rounds. -/
theorem full_mass (T : ℕ) (p : ℕ → ℝ) :
    ∑ t ∈ ends T p, (blockLength 1 p t : ℝ) = T := by
  have hd : ((ends T p : Finset ℕ) : Set ℕ).PairwiseDisjoint (sourceBlock 1 p) := by
    intro t ht s hs hne
    have ht' := (mem_filter.mp ht).2
    have hs' := (mem_filter.mp hs).2
    rcases lt_or_gt_of_ne hne with h | h
    · exact sourceBlock_disjoint ht' hs' h
    · exact (sourceBlock_disjoint hs' ht' h).symm
  have hu : (ends T p).biUnion (sourceBlock 1 p) = range T := by
    ext i
    constructor
    · intro hi
      obtain ⟨t,ht,hit⟩ := mem_biUnion.mp hi
      exact mem_range.mpr ((mem_Icc.mp hit).2.trans_lt (mem_filter.mp ht).2.1)
    · intro hi
      have hi' := mem_range.mp hi
      have he := (blockEnd_spec (G := (1:ℝ)) (price := p) hi').2
      exact mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨mem_range.mpr he.1, he⟩, mem_own_source hi' p⟩
  have hc := congrArg (fun s : Finset ℕ ↦ s.card) hu
  simp only [card_biUnion hd, sourceBlock_card, card_range] at hc
  exact_mod_cast hc

/-- Summing the physical group weights counts every round exactly once. -/
theorem sum_group_mass (T : ℕ) (F L : ℝ) (p : ℕ → ℝ) :
    ∑ j ∈ range T, groupMass T F L p j = T := by
  have hm : ∀ i ∈ ends T p, (clock F L p i).1 ∈ range T := by
    intro i hi
    exact mem_range.mpr ((group_index_le_round F L p i).trans_lt (mem_filter.mp hi).2.1)
  unfold groupMass groupBlocks
  rw [sum_fiberwise_of_maps_to hm, full_mass]

/-- The play and mixture fractions are constant throughout each forward block. -/
theorem clock_on_block {r i : ℕ} {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L)
    {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) (hi : i ∈ sourceBlock 1 p r) :
    clock F L p i = clock F L p r := by
  obtain ⟨hi0,hir⟩ := mem_Icc.mp hi
  have hstep : ∀ k, i ≤ k → k ≤ r → clock F L p k = clock F L p i := by
    intro k hik
    induction k, hik using Nat.le_induction with
    | base => intro; rfl
    | succ k hik ih =>
      intro hkr
      have hn := not_cut_inside_source (hi0.trans hik) (show k < r by omega)
      have hz : allowance F L p k = 0 := by simp only [allowance, if_neg hn]
      have hfrac := (clock_fraction_range hF hL hp k).2
      simp only [clock, hz, advance, add_zero, if_neg (not_le.mpr hfrac), Prod.mk.eta]
      exact ih (by omega)
  exact (hstep r hir le_rfl).symm

def groupCount (T : ℕ) (F L : ℝ) (p : ℕ → ℝ) : ℕ :=
  if T = 0 then 0 else (clock F L p (T - 1)).1 + 1

/-- The greedy groups have consecutive indices; every index less than J occurs. -/
theorem group_nonempty_iff {T j : ℕ} {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L)
    {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) :
    (groupBlocks T F L p j).Nonempty ↔ j < groupCount T F L p := by
  by_cases hT : T = 0
  · subst T
    simp [groupBlocks, groupCount, ends]
  rw [groupCount, if_neg hT]
  constructor
  · rintro ⟨i,hi⟩
    have hj := (mem_filter.mp hi).2
    have hiT := (mem_filter.mp (mem_filter.mp hi).1).2.1
    rw [← hj]
    exact Nat.lt_succ_of_le (group_index_mono F L p (by omega))
  · intro hj
    have visits (t k : ℕ) (hkt : k ≤ (clock F L p t).1) :
        ∃ i ≤ t, (clock F L p i).1 = k := by
      induction t with
      | zero =>
        exact ⟨0, le_rfl, by simpa [clock, eq_comm] using hkt⟩
      | succ t ih =>
        by_cases eq : (clock F L p (t+1)).1 = k
        · exact ⟨_, le_rfl, eq⟩
        · have step : (clock F L p (t+1)).1 ≤ (clock F L p t).1+1 := by
            simp only [clock, advance]
            split <;> simp
          obtain ⟨i,hit,he⟩ := ih (by omega)
          exact ⟨i, Nat.le_succ_of_le hit, he⟩
    obtain ⟨i,hi,hj'⟩ := visits (T-1) j (by omega)
    have hiT : i < T := by omega
    have hr := (blockEnd_spec (G := (1:ℝ)) (price := p) hiT).2
    have hmem := mem_own_source hiT p
    have hclock := clock_on_block hF hL hp hmem
    exact ⟨_, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hr.1, hr⟩,
      ((congrArg Prod.fst hclock).symm.trans hj')⟩⟩

theorem mass_by_groupCount (T : ℕ) {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L)
    (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) : ∑ j ∈ range (groupCount T F L p),
      groupMass T F L p j = T := by
  have hm : ∀ i ∈ ends T p, (clock F L p i).1 ∈ range (groupCount T F L p) := by
    intro i hi
    exact mem_range.mpr ((group_nonempty_iff hF hL hp).mp ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩)
  unfold groupMass groupBlocks
  rw [sum_fiberwise_of_maps_to hm, full_mass]

/-- The local construction gives the uniform bound of three times the squared fifth root on the count. -/
theorem uniform_group_card {T : ℕ} (hT : 1 ≤ T) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) (j : ℕ) :
    let F := (T:ℝ) ^ (1/5:ℝ)
    ((groupBlocks T F (Real.sqrt T) p j).card:ℝ) ≤ 3 * F^2 := by
  intro F
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hF : 1 ≤ F := Real.one_le_rpow ht (by norm_num)
  have hF' : 0 < F := lt_of_lt_of_le zero_lt_one hF
  have hF5 : F ^ 5 = T := by
    dsimp [F]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T)]
    norm_num
  have hsqrt : Real.sqrt (T:ℝ) / F ≤ F^2 := by
    apply (div_le_iff₀ hF').mpr
    apply (Real.sqrt_le_left (by positivity)).2
    rw [← hF5]
    calc
      F^5 ≤ F^6 := pow_le_pow_right₀ hF (by omega)
      _ = _ := by ring
  let L := Real.sqrt (T:ℝ)
  let W := groupMass T F L p j
  have hL : 0 < L := Real.sqrt_pos.mpr (by linarith)
  have hW : W ≤ (T:ℝ) := by
    rw [← full_mass T p]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hroot : Real.sqrt (W/F) ≤ F^2 := by
    apply (Real.sqrt_le_left (sq_nonneg F)).2
    rw [div_le_iff₀ hF']
    exact hW.trans_eq (by rw [← hF5]; ring)
  by_cases he : (groupBlocks T F L p j).Nonempty
  · have hc := actual_group_card hF' hL hp he
    change (↑((groupBlocks T F L p j).card):ℝ) ≤ 1 + L/F + Real.sqrt (W/F) at hc
    change L/F ≤ F^2 at hsqrt
    linarith only [hc, hsqrt, hroot, one_le_pow₀ hF (n := 2)]
  · change (↑((groupBlocks T F L p j).card):ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    positivity

end
end CSC2421.SharpTrajectory
