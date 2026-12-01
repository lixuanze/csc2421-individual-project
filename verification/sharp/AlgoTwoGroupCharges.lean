import AlgoTwoGroups

/-! Charge physical losses and outgoing moves to the target of each complete group. -/
namespace CSC2421.AlgoTwoGroupCharges

open Finset AlgoTwoPartition AlgoTwoGroups SimultaneousPartition SharpLearner
open MovementRegret.SimultaneousInterpolation
open scoped RealInnerProductSpace

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def loss (d : Domain E) (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (v : ℕ → E) (u : E) (t : ℕ) :=
  ⟪v t,play d T K p ρ v t-u⟫

def paid (d : Domain E) (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (v : ℕ → E) (t : ℕ) :=
  p (t+1)*‖play d T K p ρ v (t+1)-play d T K p ρ v t‖

theorem loss_le (d : Domain E) {T K : ℕ} (hT : 0<T) (hK : 0<K) (p : ℕ → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (v : ℕ → E) (hv : ∀ t < T, ‖v t‖ ≤ 1)
    (u : E) (hu : u ∈ d.X) (t : ℕ) (ht : t<T) : loss d T K p ρ v u t ≤ 1 := by
  exact (real_inner_le_norm _ _).trans ((mul_le_mul (hv t ht)
    (d.diam _ (play_mem d hT hK p hρ v hv t) _ hu) (norm_nonneg _) (by norm_num)).trans_eq
      (one_mul _))

theorem paid_inactive (d : Domain E) {T K : ℕ} (hK : 0<K) (p : ℕ → ℝ)
    (ρ : ℝ) (v : ℕ → E) (t : ℕ) (ht : ret T p ρ t=false) : paid d T K p ρ v t=0 := by
  simp only [paid,play,action_step_eq hK,ht,Bool.false_eq_true,if_false,norm_zero,mul_zero]

theorem paid_retained (d : Domain E) {T K : ℕ} (hT : 0<T) (hK : 0<K) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) {ρ : ℝ} (hρ : 0 ≤ ρ) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ 1)
    (t : ℕ) (ht : t+1<T) (_he : ret T p ρ t=true) : paid d T K p ρ v t ≤ exitFee T p t/K := by
  have hz := z_mem d hT hK p hρ v hv
  simpa only [play,paid,exitFee,if_pos ht,mul_one] using
    (action_edge_cost_le hK (ret T p ρ) (z d T K p ρ v) t (hp (t+1)) (hp (t+1)) zero_le_one
      (fun _ ↦ le_refl (p (t+1))) (fun j ↦ d.diam _ (hz (j+1)) _ (hz j)))

/-- The loss and charged exits of this group come from the actual interpolated path.
A scoring window can omit the last outgoing edge. -/
theorem one_group (d : Domain E) {T K : ℕ} (hK : 0<K) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (ρ : ℝ) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ 1) (u : E)
    (j : ℕ) (U : Finset ℕ) (hU : U ⊆ blocks T K p ρ j) (hedge : ∀ t ∈ U, t+1<T) :
    (∑ t ∈ rounds T K p ρ j, loss d T K p ρ v u t) + (∑ t ∈ U, paid d T K p ρ v t) ≤
      ⟪gradient T K p ρ v j,z d T K p ρ v (j+1)-u⟫ +
        2*mass T K p ρ j*‖z d T K p ρ v (j+1)-z d T K p ρ v j‖ := by
  have endp {t} (ht : t ∈ U) : endsBlock T 1 p t := (mem_filter.mp (mem_filter.mp (hU ht)).1).2
  have hsum := attributable_price_sum_le (rounds T K p ρ j) U (sourceBlock 1 p)
    (fun t ↦ p (t+1)) (G:=1) (by norm_num)
    (fun t ht s hs hne ↦ by
      rcases lt_or_gt_of_ne hne with h | h
      · exact sourceBlock_disjoint (endp ht) (endp hs) h
      · exact (sourceBlock_disjoint (endp hs) (endp ht) h).symm)
    (fun t ht ↦ by
      intro s hs
      have hst := mem_Icc.mp hs
      have hh := (mem_filter.mp (hU ht)).2
      exact mem_filter.mpr ⟨mem_range.mpr (hst.2.trans_lt (endp ht).1),
        (kept_on_block (endp ht) hs).trans hh.1, (index_on_block (endp ht) hs).trans hh.2⟩)
    (fun t ht ↦ by rw [sourceBlock_card]; exact (outgoing_price_lt_length (hedge t ht) (endp ht)).le)
  have hnorm : ∑ t ∈ rounds T K p ρ j, ‖v t‖ ≤ mass T K p ρ j := by
    calc
      _ ≤ ∑ _t ∈ rounds T K p ρ j, (1:ℝ) :=
        sum_le_sum fun t ht ↦ hv t (mem_range.mp (mem_filter.mp ht).1)
      _ = _ := by simp [mass]
  exact original_group_regret_le hK (ret T p ρ) (rounds T K p ρ j) U (z d T K p ρ v)
    v u (fun t ↦ p (t+1)) (mass T K p ρ j) (fun t ht ↦ (mem_filter.mp ht).2.2)
    (fun t ht ↦ (mem_filter.mp (hU ht)).2) (fun t _ ↦ hp (t+1)) hnorm (by simpa [mass] using hsum)

/-- The complete-group bill after applying Lemma B.1 to their vector sums. -/
theorem complete_groups (d : Domain E) {T K : ℕ} (hT : 0<T) (hK : 0<K) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) {ρ : ℝ} (hρ : 0 ≤ ρ) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ 1)
    (u : E) (hu : u ∈ d.X) (U : Finset ℕ) (hedge : ∀ t ∈ U, t+1<T)
    {a b : ℕ} (hb : b ≤ number T K p ρ) :
    (∑ j ∈ Ico a b, ((∑ t ∈ rounds T K p ρ j, loss d T K p ρ v u t) +
      ∑ t ∈ blocks T K p ρ j ∩ U, paid d T K p ρ v t)) ≤
      153000*SharpNoticeBaseTune.budget T*Real.sqrt (∑ j ∈ Ico a b, (mass T K p ρ j)^2) := by
  refine (sum_le_sum (s:=Ico a b) fun j _ ↦ one_group d hK p hp ρ v hv u j _ inter_subset_left
    (fun t ht ↦ hedge t (mem_inter.mp ht).2)).trans ?_
  exact AlgoTwoGroupTarget.complete d hT (number_le T K p ρ) _ _
    (fun _ hj ↦ mass_bounds hT hK p hρ hj) (fun j _ ↦ gradient_le T K p ρ v hv j) u hu hb

end
end CSC2421.AlgoTwoGroupCharges
