import AlgoTwoPartitionGeometry

/-! Charge actual rounds and actual internal edges to disjoint physical block fragments.
The only paid exit with a truncated source on the left can contribute the full cutoff / K. -/
namespace CSC2421.AlgoTwoScore
open Finset AlgoTwoPartition AlgoTwoGeometry SharpTrajectory SimultaneousPartition
open MovementRegret.SimultaneousScheduleSensitive
noncomputable section

def groupScore (T K a b : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (loss move : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ t ∈ rounds T K p ρ j, loss t) +
    ∑ i ∈ blocks T K p ρ j ∩ Ico a (b-1), move i

private theorem moves_by_end {T a b : ℕ} {p : ℕ → ℝ} {ρ : ℝ} {move : ℕ → ℝ}
    (hm : ∀ i ∈ Ico a (b-1), ret T p ρ i ≠ true → move i = 0) :
    (∑ i ∈ Ico a (b-1), move i) =
      ∑ i ∈ ends T p, if i ∈ Ico a (b-1) then move i else 0 := by
  let M := Ico a (b-1)
  let E := ends T p
  have hz : (∑ i ∈ M.filter (fun i ↦ i ∉ E), move i) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨hM,hE⟩ := mem_filter.mp hi
    apply hm i hM
    intro he
    have h := (of_decide_eq_true he).1
    exact hE (mem_filter.mpr ⟨mem_range.mpr h.1,h⟩)
  have hf : M.filter (fun i ↦ i ∈ E) = E.filter (fun i ↦ i ∈ M) := by
    ext i; simp [and_comm]
  rw [← sum_filter_add_sum_filter_not M (fun i ↦ i ∈ E) move, hz, add_zero,hf, sum_filter]

private theorem boundary_cost {T K a b : ℕ} {p : ℕ → ℝ} {ρ : ℝ} (hρ : 0≤ρ) :
    (∑ i ∈ ends T p, if i ∈ boundaryExits T 1 p ρ a (b-1) then ρ/(K:ℝ) else 0) ≤
      ρ/(K:ℝ) := by
  have hsub : boundaryExits T 1 p ρ a (b-1) ⊆ ends T p := filter_subset _ _
  rw [← sum_filter]
  have heq : (ends T p).filter (fun i ↦ i ∈ boundaryExits T 1 p ρ a (b-1)) =
      boundaryExits T 1 p ρ a (b-1) := by ext i; simp only [mem_filter]; exact ⟨And.right,fun h ↦ ⟨hsub h,h⟩⟩
  rw [heq,sum_const,nsmul_eq_mul]
  have hc : ((boundaryExits T 1 p ρ a (b-1)).card:ℝ) ≤ 1 := by
    exact_mod_cast boundary_exits_card_le_one T 1 p ρ a (b-1)
  simpa using mul_le_mul_of_nonneg_right hc (div_nonneg hρ (Nat.cast_nonneg K))

/-- A physical score on [a,b) splits into complete groups, ignored fragments, and at most
two endpoint groups. The hypotheses on moves are one-step properties of the actual action. -/
theorem partition_score {T K a b : ℕ} (hK : 0<K) (hb : b ≤ T) (p : ℕ → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (loss move : ℕ → ℝ)
    (hloss : ∀ t ∈ Ico a b, loss t ≤ 1)
    (hhold : ∀ i ∈ Ico a (b-1), ret T p ρ i ≠ true → move i = 0)
    (hmove : ∀ i ∈ Ico a (b-1), ret T p ρ i = true → move i ≤ exitFee T p i/(K:ℝ)) :
    (∑ t ∈ Ico a b, loss t) + (∑ t ∈ Ico a (b-1), move t) ≤
      (∑ j ∈ interior T K a b p ρ, groupScore T K a b p ρ loss move j) +
      Real.sqrt (expensiveEnds T 1 p ρ).card * Real.sqrt (fragmentEnergy T a b p) +
      2*Real.sqrt (2*(K:ℝ)*fragmentEnergy T a b p) + ρ/(K:ℝ) := by
  let E := ends T p
  let J := interior T K a b p ρ
  let Q := idx T K p ρ
  let R := (ends T p).filter (fun i ↦ ret T p ρ i = true)
  let I := Ico a b
  let edges := Ico a (b-1)
  let B := sideBlocks T K a b p ρ
  let A := expensiveEnds T 1 p ρ
  let D := boundaryExits T 1 p ρ a (b-1)
  let d := fun i ↦ (fragment a b p i : ℝ)
  let m := fun i ↦ if i ∈ edges then move i else 0
  let full := fun i ↦ (∑ t ∈ sourceBlock 1 p i, loss t) + m i
  have grouped (j : ℕ) : groupScore T K a b p ρ loss move j =
      ∑ i ∈ blocks T K p ρ j, full i := by
    rw [groupScore,AlgoTwoPartition.sum_blocks, sum_add_distrib]
    congr 1
    change (∑ i ∈ _ ∩ edges, move i) = ∑ i ∈ _, if i ∈ edges then move i else 0
    rw [←sum_filter]; congr 1
  have hg : ∑ j ∈ J, groupScore T K a b p ρ loss move j =
      ∑ i ∈ E, if ret T p ρ i = true ∧ Q i ∈ J then full i else 0 := by
    have F (j : ℕ) : blocks T K p ρ j = R.filter (fun i ↦ Q i=j) := by
      ext i; simp only [blocks,R,Q,mem_filter]; tauto
    simp_rw [grouped,F]
    rw [sum_fiberwise_eq_sum_filter,sum_filter,sum_filter]
    apply sum_congr rfl; intro i _
    by_cases h : ret T p ρ i = true <;> simp [h]
  have hA : A ⊆ E := filter_subset _ _
  have hB : B ⊆ E := filter_subset _ _
  have expanded (s : Finset ℕ) (hs : s ⊆ E) (f : ℕ → ℝ) :
      (∑ i ∈ s, f i) = ∑ i ∈ E, if i ∈ s then f i else 0 := by
    rw [←sum_filter]; congr 1; ext i; simp only [mem_filter]; exact ⟨fun h ↦ ⟨hs h,h⟩,And.right⟩
  have hs : (∑ t ∈ I, loss t) + (∑ t ∈ edges, move t) ≤
      (∑ j ∈ J, groupScore T K a b p ρ loss move j) + (∑ i ∈ A, d i) +
      2*(∑ i ∈ B, d i) + (∑ i ∈ E, if i ∈ D then ρ/(K:ℝ) else 0) := by
    rw [SharpWindow.sum_blocks T a b p hb loss, moves_by_end hhold,hg,expanded A hA d,
      expanded B hB d, mul_sum]
    simp only [←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    change (∑ t ∈ sourceBlock 1 p i ∩ I, loss t) + (if i ∈ edges then move i else 0) ≤
      (if ret T p ρ i = true ∧ Q i ∈ J then full i else 0) + (if i ∈ A then d i else 0) +
      2*(if i ∈ B then d i else 0) + (if i ∈ D then ρ/(K:ℝ) else 0)
    have he := (mem_filter.mp hi).2
    have hdi : 0 ≤ d i := Nat.cast_nonneg _
    have hedge : 0 ≤ (if i ∈ D then ρ/(K:ℝ) else 0) := by split <;> positivity
    have hclip : (∑ t ∈ sourceBlock 1 p i ∩ I, loss t) ≤ d i := by
      calc
        _ ≤ ∑ _t ∈ sourceBlock 1 p i ∩ I, (1:ℝ) :=
          sum_le_sum fun t ht ↦ hloss _ (mem_inter.mp ht).2
        _ = _ := by simp [d,fragment,I]
    by_cases hret : ret T p ρ i = true
    · have hnotA : i ∉ A := by
        intro hx
        exact (not_lt_of_ge (of_decide_eq_true hret).2) (mem_filter.mp hx).2
      rw [if_neg hnotA]
      by_cases hJ : Q i ∈ J
      · have hsub := inside he hJ
        have hsides : i ∉ B := by
          intro hx
          have hh := (mem_filter.mp hx).2.2
          have hh' := mem_Ico.mp hJ
          simp only [boundary,mem_insert,mem_singleton] at hh
          change idx T K p ρ a+1 ≤ idx T K p ρ i ∧ idx T K p ρ i < idx T K p ρ (b-1) at hh'
          omega
        have hfull : ret T p ρ i = true ∧ Q i ∈ J := ⟨hret,hJ⟩
        rw [if_pos hfull, if_neg hsides, inter_eq_left.mpr hsub]
        dsimp only [full,m]
        linarith only [hedge]
      · have hfull : ¬(ret T p ρ i = true ∧ Q i ∈ J) := fun h ↦ hJ h.2
        rw [if_neg hfull]
        by_cases hside : i ∈ B
        · rw [if_pos hside]
          by_cases hm : i ∈ edges
          · rw [if_pos hm]
            obtain ⟨hai,hib⟩ := mem_Ico.mp hm
            have hT : i+1<T := by omega
            have hprice := hmove i hm hret
            by_cases hstart : blockStart 1 p i < a
            · have hD : i ∈ D := mem_filter.mpr ⟨hi,hstart,hai,hib,hret⟩
              rw [if_pos hD]
              have hc : exitFee T p i ≤ ρ := by simpa using (of_decide_eq_true hret).2
              linarith only [hclip,hdi,hprice.trans (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _))]
            · have hsub : sourceBlock 1 p i ⊆ I := fun t ht ↦ mem_Ico.mpr
                ⟨by have := (mem_Icc.mp ht).1; omega, by have := (mem_Icc.mp ht).2; omega⟩
              have hlen : d i = blockLength 1 p i := by simp [d,fragment,I,inter_eq_left.mpr hsub,sourceBlock_card]
              have hf : exitFee T p i ≤ d i := by
                rw [hlen,exitFee,if_pos hT]
                simpa using (outgoing_price_lt_length hT he).le
              have hz : move i ≤ d i := hprice.trans ((div_le_div_of_nonneg_right hf (Nat.cast_nonneg _)).trans
                (div_le_self hdi (by exact_mod_cast hK)))
              linarith only [hclip,hz,hedge]
          · rw [if_neg hm]; linarith only [hclip,hdi,hedge]
        · rw [if_neg hside]
          have hempty : sourceBlock 1 p i ∩ I = ∅ := by
            apply eq_empty_iff_forall_not_mem.mpr
            intro t ht
            obtain h | h := group_of_hit (ρ:=ρ) (K:=K) he ht
            · exact hJ h
            · exact hside (mem_filter.mpr ⟨hi,hret,h⟩)
          have hnot : i ∉ edges := by
            intro hm
            obtain ⟨h1,h2⟩ := mem_Ico.mp hm
            have hh : i ∈ sourceBlock 1 p i ∩ I :=
              mem_inter.mpr ⟨mem_Icc.mpr ⟨blockStart_le ..,le_rfl⟩,mem_Ico.mpr ⟨h1,by omega⟩⟩
            simp [hempty] at hh
          rw [hempty,sum_empty,if_neg hnot]
          linarith only [hedge]
    · have hA' : i ∈ A := by
        refine mem_filter.mpr ⟨hi, ?_⟩
        change 1*ρ < exitFee T p i
        by_contra! h
        exact hret (decide_eq_true ⟨he,h⟩)
      have hnB : i ∉ B := fun h ↦ hret (mem_filter.mp h).2.1
      have hfull : ¬(ret T p ρ i = true ∧ Q i ∈ J) := fun h ↦ hret h.1
      rw [if_neg hfull,if_pos hA',if_neg hnB]
      by_cases hm : i ∈ edges
      · rw [if_pos hm,hhold i hm hret]; linarith only [hclip,hedge]
      · rw [if_neg hm]; linarith only [hclip,hedge]
  have hig := ignored_fragments_le T 1 p ρ d
  change (∑ i ∈ A, d i) ≤ Real.sqrt A.card * Real.sqrt (fragmentEnergy T a b p) at hig
  have hpart := partial_mass (T:=T) (a:=a) (b:=b) hK p ρ
  have hdebit := boundary_cost (T:=T) (a:=a) (b:=b) (p:=p) (K:=K) hρ
  linarith only [hs,hig,hpart,hdebit]

end
end CSC2421.AlgoTwoScore
