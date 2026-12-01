import SharpFeedbackStream
import SharpTargetFeedback

/-! Physical windows of an Algorithm 3 run. Block indices are ending rounds. -/

namespace CSC2421.SharpWindow

open Finset SharpTrajectory SimultaneousPartition
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def windowRegret (a b : ℕ) (F L : ℝ) (p : ℕ → ℝ) (z : ℕ → E) (u : E)
    (f : ℕ → E → ℝ) : ℝ :=
  (∑ t ∈ Ico a b, (f t (play F L p z t) - f t u)) +
  ∑ t ∈ Ico a (b-1), p (t+1) * ‖play F L p z (t+1) - play F L p z t‖

def groupEnergy (T : ℕ) (F L : ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ groupBlocks T F L p j, (blockLength 1 p i : ℝ)^2

theorem blocks_in_window (T a b : ℕ) (p : ℕ → ℝ) (hbT : b ≤ T) :
    (ends T p).biUnion (fun i ↦ sourceBlock 1 p i ∩ Ico a b) = Ico a b := by
  ext t
  constructor
  · intro ht
    obtain ⟨_, _, h⟩ := mem_biUnion.mp ht
    exact (mem_inter.mp h).2
  · intro ht
    have hT := (mem_Ico.mp ht).2.trans_le hbT
    have he := (blockEnd_spec (G := (1:ℝ)) (price := p) hT).2
    exact mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨mem_range.mpr he.1, he⟩,
      mem_inter.mpr ⟨mem_own_source hT p, ht⟩⟩

/-- Every nonempty physical interval contributes at least one squared overlap. -/
theorem fragment_one {T a b : ℕ} (hab : a < b) (hbT : b ≤ T) (p : ℕ → ℝ) :
    1 ≤ fragmentEnergy T a b p := by
  have hT := hab.trans_le hbT
  let r := blockEnd T 1 p a
  have h := (blockEnd_spec (G := (1:ℝ)) (price := p) hT).2
  have hr : r ∈ ends T p := mem_filter.mpr ⟨mem_range.mpr h.1, h⟩
  have hm : a ∈ sourceBlock 1 p r ∩ Ico a b :=
    mem_inter.mpr ⟨mem_own_source hT p, mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  have hc : 0 < fragment a b p r := card_pos.mpr ⟨_,hm⟩
  have hc' : (1:ℝ) ≤ fragment a b p r := by exact_mod_cast hc
  exact (one_le_pow₀ hc' (n := 2)).trans
    (single_le_sum (f := fun i ↦ (fragment a b p i:ℝ)^2) (fun _ _ ↦ sq_nonneg _) hr)

private theorem blocks_disjoint (T a b : ℕ) (p : ℕ → ℝ) :
    ((ends T p : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i ↦ sourceBlock 1 p i ∩ Ico a b) := by
  intro i hi j hj hne
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hj).2
  refine Disjoint.mono (inter_subset_left ..) (inter_subset_left ..) ?_
  rcases lt_or_gt_of_ne hne with h | h
  · exact sourceBlock_disjoint h₁ h₂ h
  · exact (sourceBlock_disjoint h₂ h₁ h).symm

theorem sum_blocks (T a b : ℕ) (p : ℕ → ℝ) (hbT : b ≤ T) (f : ℕ → ℝ) :
    ∑ t ∈ Ico a b, f t =
      ∑ i ∈ ends T p, ∑ t ∈ sourceBlock 1 p i ∩ Ico a b, f t := by
  conv_lhs => rw [← blocks_in_window T a b p hbT, sum_biUnion (blocks_disjoint T a b p)]

/-- Any q physical groups cover at most sqrt(q n S) rounds of an interval, where n bounds
the number of blocks per group and S is its concrete squared overlap energy. -/
theorem visible_mass (T a b : ℕ) (F L : ℝ) (p : ℕ → ℝ) (js : Finset ℕ) {nodes : ℝ}
    (hn : ∀ j ∈ js, ((groupBlocks T F L p j).card : ℝ) ≤ nodes) :
    (∑ i ∈ (ends T p).filter (fun i ↦ (clock F L p i).1 ∈ js), (fragment a b p i : ℝ)) ≤
      Real.sqrt ((js.card:ℝ) * nodes * fragmentEnergy T a b p) := by
  let B := (ends T p).filter fun i ↦ (clock F L p i).1 ∈ js
  have hc : (B.card:ℝ) ≤ (js.card:ℝ)*nodes := by
    have hf (j : ℕ) (hj : j ∈ js) :
        B.filter (fun i ↦ (clock F L p i).1 = j) = groupBlocks T F L p j := by
      ext i
      simp only [B, groupBlocks, mem_filter]
      aesop
    have he : (∑ j ∈ js, ((B.filter (fun i ↦ (clock F L p i).1 = j)).card:ℝ)) = B.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise (s:=B) (t:=js)
        (f:=fun i ↦ (clock F L p i).1) (fun _ hi ↦ (mem_filter.mp hi).2)).symm
    rw [← he]
    calc
      _ ≤ ∑ _j ∈ js, nodes := sum_le_sum fun j hj ↦ by rw [hf _ hj]; exact hn _ hj
      _ = _ := by simp
  have he : (∑ i ∈ B, (fragment a b p i:ℝ)^2) ≤ fragmentEnergy T a b p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  have hs : (∑ i ∈ B, (fragment a b p i:ℝ))^2 ≤ (B.card:ℝ)*∑ i ∈ B, (fragment a b p i:ℝ)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1:ℝ)) (fun i ↦ (fragment a b p i:ℝ))
  exact Real.le_sqrt_of_sq_le <| hs.trans (mul_le_mul hc he (by positivity) ((Nat.cast_nonneg _).trans hc))

def firstInterior (a : ℕ) (F L : ℝ) (p : ℕ → ℝ) := (clock F L p a).1 + 1

def pastInterior (b : ℕ) (F L : ℝ) (p : ℕ → ℝ) := (clock F L p (b-1)).1

def fullScore (p : ℕ → ℝ) (F L : ℝ) (v z : ℕ → E) (u : E) (i : ℕ) :=
  ⟪blockGradient p v i, play F L p z i-u⟫

private theorem inside_block {a b i : ℕ} {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L)
    {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (hj : (clock F L p i).1 ∈ Ico (firstInterior a F L p) (pastInterior b F L p)) :
    sourceBlock 1 p i ⊆ Ico a b := by
  have h := mem_Ico.mp hj
  change (clock F L p a).1 + 1 ≤ _ ∧ _ < (clock F L p (b-1)).1 at h
  intro t ht
  have he := congrArg Prod.fst (clock_on_block hF hL hp ht)
  apply mem_Ico.mpr
  constructor
  · by_contra! hh
    have hm := group_index_mono F L p hh.le
    change (clock F L p t).1 ≤ (clock F L p a).1 at hm
    omega
  · by_contra! hh
    have hm := group_index_mono F L p (show b-1 ≤ t by omega)
    change (clock F L p (b-1)).1 ≤ (clock F L p t).1 at hm
    omega

/-- All groups strictly between the window's endpoint groups contribute their full physical
block energy; together this is bounded by the physical fragment energy. -/
theorem interior_energy {T a b : ℕ} {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L)
    {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) :
    ∑ j ∈ Ico (firstInterior a F L p) (pastInterior b F L p), groupEnergy T F L p j ≤
      fragmentEnergy T a b p := by
  unfold groupEnergy groupBlocks
  rw [sum_fiberwise_eq_sum_filter]
  let s := (ends T p).filter fun i ↦ (clock F L p i).1 ∈
    Ico (firstInterior a F L p) (pastInterior b F L p)
  have he (i : ℕ) (hi : i ∈ s) : fragment a b p i = blockLength 1 p i := by
    rw [fragment, inter_eq_left.mpr (inside_block hF hL hp (mem_filter.mp hi).2), sourceBlock_card]
  refine le_trans (b := ∑ i ∈ s, (fragment a b p i : ℝ)^2) ?_ ?_
  · exact le_of_eq (sum_congr rfl fun i hi ↦ by rw [he i hi])
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

/-- Discarding the two endpoint groups costs at most their visible number of rounds. The
remaining loss is bounded by the full block scores in the intermediate complete groups. -/
theorem group_window {T a b : ℕ} (_hab : a < b) (hbT : b ≤ T)
    {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L) {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    {X : Set E} (hX : Convex ℝ X) (hd : ∀ x ∈ X, ∀ y ∈ X, ‖x-y‖ ≤ 1)
    (v z : ℕ → E) (hz : ∀ j, z j ∈ X) {u : E} (hu : u ∈ X)
    (hv : ∀ t < T, ‖v t‖ ≤ 1) (f : ℕ → E → ℝ)
    (hf : ∀ t ∈ Ico a b, f t (play F L p z t)-f t u ≤ ⟪v t, play F L p z t-u⟫)
    {nodes : ℝ} (hn : ∀ j, ((groupBlocks T F L p j).card : ℝ) ≤ nodes) :
    (∑ t ∈ Ico a b, (f t (play F L p z t)-f t u)) ≤
      Real.sqrt 2 * Real.sqrt (nodes * fragmentEnergy T a b p) +
      ∑ j ∈ Ico (firstInterior a F L p) (pastInterior b F L p),
        ∑ i ∈ groupBlocks T F L p j, fullScore p F L v z u i := by
  let Q := fun t ↦ (clock F L p t).1
  let boundary : Finset ℕ := {Q a, Q (b-1)}
  let middle := Ico (firstInterior a F L p) (pastInterior b F L p)
  let loss := fun t ↦ f t (play F L p z t) - f t u
  let cost := fullScore p F L v z u
  have hcost (i : ℕ) (_hi : i ∈ ends T p) :
      (∑ t ∈ sourceBlock 1 p i ∩ Ico a b, loss t) ≤
      (if Q i ∈ boundary then (fragment a b p i:ℝ) else 0) +
      (if Q i ∈ middle then cost i else 0) := by
    have h_one (t : ℕ) (ht : t ∈ Ico a b) : loss t ≤ 1 := by
      have hv' := hv t (lt_of_lt_of_le (mem_Ico.mp ht).2 hbT)
      have hnorm := hd _ (play_mem hF hL hp hX hz t) _ hu
      exact (hf t ht).trans ((real_inner_le_norm _ _).trans (by
        simpa using mul_le_mul hv' hnorm (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)))
    by_cases hm : Q i ∈ middle
    · have hbd : Q i ∉ boundary := by
        intro hx
        simp only [boundary, mem_insert, mem_singleton] at hx
        have hh := mem_Ico.mp hm
        change Q a + 1 ≤ Q i ∧ Q i < Q (b-1) at hh
        omega
      rw [if_pos hm, if_neg hbd, zero_add]
      have hsub := inside_block hF hL hp hm
      rw [inter_eq_left.mpr hsub]
      calc
        _ ≤ ∑ t ∈ sourceBlock 1 p i, ⟪v t, play F L p z i-u⟫ := by
          apply sum_le_sum
          intro t ht
          have he : play F L p z t = play F L p z i := by
            simp only [play, clock_on_block hF hL hp ht]
          simpa only [← he] using hf t (hsub ht)
        _ = _ := by simp only [cost, fullScore, blockGradient, sum_inner]
    · rw [if_neg hm, add_zero]
      by_cases hb : Q i ∈ boundary
      · rw [if_pos hb]
        calc
          _ ≤ ∑ _t ∈ sourceBlock 1 p i ∩ Ico a b, (1:ℝ) :=
            sum_le_sum (fun t ht ↦ h_one t (mem_inter.mp ht).2)
          _ = _ := by simp [fragment]
      · rw [if_neg hb]
        have he : sourceBlock 1 p i ∩ Ico a b = ∅ := by
          apply eq_empty_iff_forall_not_mem.mpr
          intro t ht
          obtain ⟨hsrc,hint⟩ := mem_inter.mp ht
          obtain ⟨hat,htb⟩ := mem_Ico.mp hint
          have hq : Q t = Q i := congrArg Prod.fst (clock_on_block hF hL hp hsrc)
          have hleft : Q a ≤ Q t := group_index_mono F L p hat
          have hright : Q t ≤ Q (b-1) := group_index_mono F L p (by omega)
          have hbd : Q i ≠ Q a ∧ Q i ≠ Q (b-1) := by simpa [boundary] using hb
          exact hm (mem_Ico.mpr (show Q a+1 ≤ Q i ∧ Q i < Q (b-1) by omega))
        simp [he]
  have hnodes : 0 ≤ nodes := (Nat.cast_nonneg _).trans (hn 0)
  have hcard : (boundary.card : ℝ) ≤ 2 := by
    exact_mod_cast (show boundary.card ≤ 2 from card_le_two)
  have hbound := visible_mass T a b F L p boundary (fun j _ ↦ hn j)
  have he : 0 ≤ fragmentEnergy T a b p := sum_nonneg (fun i _ ↦ sq_nonneg _)
  have hsqrt : Real.sqrt ((boundary.card:ℝ)*nodes*fragmentEnergy T a b p) ≤
      Real.sqrt 2*Real.sqrt (nodes*fragmentEnergy T a b p) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    rw [← mul_assoc]
    gcongr
  rw [sum_blocks T a b p hbT]
  calc
    _ ≤ _ := sum_le_sum hcost
    _ = (∑ i ∈ (ends T p).filter (fun i ↦ Q i ∈ boundary), (fragment a b p i:ℝ)) +
        ∑ j ∈ middle, ∑ i ∈ groupBlocks T F L p j, cost i := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      simp only [groupBlocks, sum_fiberwise_eq_sum_filter, Q]
    _ ≤ _ := add_le_add_right (hbound.trans hsqrt) _

private theorem complete_mass {T a b j : ℕ} {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L)
    {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (hj : j ∈ Ico (firstInterior a F L p) (pastInterior b F L p)) {nodes : ℝ}
    (hn : ((groupBlocks T F L p j).card : ℝ) ≤ nodes) :
    groupMass T F L p j ≤ Real.sqrt (nodes*fragmentEnergy T a b p) := by
  have h := visible_mass T a b F L p {j} (nodes := nodes) (by simpa using hn)
  simp only [mem_singleton, card_singleton, Nat.cast_one, one_mul] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i hi
  have hg := (mem_filter.mp hi).2
  rw [fragment, inter_eq_left.mpr (inside_block hF hL hp (hg ▸ hj)), sourceBlock_card]

private theorem endpoint_norms {T j : ℕ} {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L)
    {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) (v : ℕ → E) (hv : ∀ t < T, ‖v t‖ ≤ 1) :
    ‖left T F L p v j‖ ≤ groupMass T F L p j ∧
    ‖right T F L p v j‖ ≤ groupMass T F L p j := by
  have hg (i : ℕ) (hi : i ∈ groupBlocks T F L p j) : ‖blockGradient p v i‖ ≤ blockLength 1 p i := by
    have he := (mem_filter.mp (mem_filter.mp hi).1).2.1
    calc
      _ ≤ ∑ t ∈ sourceBlock 1 p i, ‖v t‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ sourceBlock 1 p i, (1:ℝ) :=
        sum_le_sum (fun _ ht ↦ hv _ ((mem_Icc.mp ht).2.trans_lt he))
      _ = _ := by simp [sourceBlock_card]
  have hright (i : ℕ) : (clock F L p i).2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(clock_fraction_range hF hL hp i).1, (clock_fraction_range hF hL hp i).2.le⟩
  have hleft (i : ℕ) : 1-(clock F L p i).2 ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨h1,h2⟩ := hright i
    exact ⟨by linarith, by linarith⟩
  exact ⟨SharpTargetFeedback.weighted_gradient_norm _ _ _ _ (fun i _ ↦ hleft i) hg,
    SharpTargetFeedback.weighted_gradient_norm _ _ _ _ (fun i _ ↦ hright i) hg⟩

/-- Window loss and actual charged fees of Algorithm 3. Empty or singleton sets of interior
groups are included via natural subtraction. Every complete target uses its actual feedback. -/
theorem window_score {T a b : ℕ} (hab : a < b) (hbT : b ≤ T)
    {F : ℝ} (hF : 0 ≤ F) {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    {X : Set E} (hX : Convex ℝ X) (hd : ∀ x ∈ X, ∀ y ∈ X, ‖x-y‖ ≤ 1)
    (v z : ℕ → E) (hz : ∀ j, z j ∈ X) {u : E} (hu : u ∈ X)
    (hv : ∀ t < T, ‖v t‖ ≤ 1) (f : ℕ → E → ℝ)
    (hf : ∀ t ∈ Ico a b, f t (play F (Real.sqrt T) p z t)-f t u ≤
      ⟪v t, play F (Real.sqrt T) p z t-u⟫) {nodes : ℝ}
    (hn : ∀ j, ((groupBlocks T F (Real.sqrt T) p j).card : ℝ) ≤ nodes) :
    let L := Real.sqrt (T:ℝ)
    let S := fragmentEnergy T a b p
    let l := firstInterior a F L p
    let q := pastInterior b F L p
    windowRegret a b F L p z u f ≤ F*(Real.sqrt S+1) +
      (2+Real.sqrt 2)*Real.sqrt (nodes*S) +
      ∑ k ∈ range (q-l-1), ⟪feedback T F L p v (l+k), z (l+k+1)-u⟫ := by
  intro L S l q
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hloss := group_window hab hbT hF hL hp hX hd v z hz hu hv f hf hn
  have hfee := interval_fee_bound (a := a) hbT hF hp hd z hz
  let A := fun j ↦ left T F L p v j
  let C := fun j ↦ right T F L p v j
  let score := fun j ↦ ∑ i ∈ groupBlocks T F L p j, fullScore p F L v z u i
  change _ ≤ Real.sqrt 2 * Real.sqrt (nodes*S) + ∑ j ∈ Ico l q, score j at hloss
  change (∑ t ∈ Ico a b, (f t (play F L p z t) - f t u)) +
      (∑ t ∈ Ico a (b-1), p (t+1)*‖play F L p z (t+1)-play F L p z t‖) ≤ _
  by_cases hq : l < q
  · let n := q-l-1
    have hl : q-l = n+1 := by dsimp [n]; omega
    have hs (j : ℕ) : score j = ⟪A j, z j-u⟫ + ⟪C j,z (j+1)-u⟫ := by
      have hm (i : ℕ) (hi : i ∈ groupBlocks T F L p j) :
          fullScore p F L v z u i = ⟪blockGradient p v i,
            (1-(clock F L p i).2) • z j + (clock F L p i).2 • z (j+1) -u⟫ := by
        simp only [fullScore, play, (mem_filter.mp hi).2]
      exact (sum_congr rfl hm).trans (SharpTargetFeedback.split_group _ _ _ _ _ _)
    have heq : ∑ j ∈ Ico l q, score j = ⟪A l,z l-u⟫ +
        (∑ k ∈ range n, ⟪feedback T F L p v (l+k), z (l+k+1)-u⟫) +
        ⟪C (l+n), z (l+n+1)-u⟫ := by
      rw [sum_Ico_eq_sum_range, hl]
      simp_rw [hs]
      exact SharpTargetFeedback.split_window A C z u l n
    have bound (x : E) (j s : ℕ) (hj : j ∈ Ico l q) (hx : ‖x‖ ≤ groupMass T F L p j) :
        ⟪x,z s-u⟫ ≤ Real.sqrt (nodes*S) := by
      exact (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hd _ (hz _) _ hu)).trans
        (hx.trans (complete_mass hF hL hp hj (hn j))))
    have hleft := bound (A l) l l (mem_Ico.mpr ⟨le_rfl,hq⟩) (endpoint_norms hF hL hp v hv).1
    have hright := bound (C (l+n)) (l+n) (l+n+1) (mem_Ico.mpr (by dsimp [n]; omega))
      (endpoint_norms hF hL hp v hv).2
    rw [heq] at hloss
    change _ ≤ F*(Real.sqrt S+1) at hfee
    change _ ≤ _ + _ + ∑ k ∈ range n, _
    linarith only [hloss,hfee,hleft,hright]
  · have he : Ico l q = ∅ := Ico_eq_empty (by omega)
    rw [he, sum_empty, add_zero] at hloss
    rw [show q-l-1=0 by omega, range_zero, sum_empty, add_zero]
    change _ ≤ F*(Real.sqrt S+1) at hfee
    nlinarith only [hloss,hfee,Real.sqrt_nonneg (nodes*S)]

end
end CSC2421.SharpWindow
