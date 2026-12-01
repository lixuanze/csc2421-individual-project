import AlgoTwoGroupTarget
import AlgoTwoPartition

/-! The grouped branch of Algorithm 2 on an announced fee schedule. -/
namespace CSC2421.AlgoTwoGroups

open Finset SimultaneousPartition AlgoTwoPartition
open MovementRegret.SimultaneousInterpolation
open scoped RealInnerProductSpace
noncomputable section

def number (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) : ℕ :=
  if T=0 then 0 else idx T K p ρ (T-1)+1

theorem index_le_time (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (t : ℕ) : idx T K p ρ t ≤ t :=
  (Nat.div_le_self _ _).trans ((card_le_card (filter_subset _ (range t))).trans_eq (card_range t))

theorem number_le (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) : number T K p ρ ≤ T := by
  have := index_le_time T K p ρ (T-1)
  unfold number
  split <;> omega

theorem index_lt {T K t : ℕ} (p : ℕ → ℝ) (ρ : ℝ) (ht : t<T) :
    idx T K p ρ t < number T K p ρ := by
  rw [number, if_neg (by omega)]
  exact Nat.lt_succ_of_le (idx_mono T K p ρ (by omega))

private theorem rank_reached (e : ℕ → Bool) (T : ℕ) (m : ℕ) (hm : m < lightCount e T) :
    ∃ t < T, e t=true ∧ lightCount e t = m := by
  induction T with
  | zero => simp [lightCount] at hm
  | succ t ih =>
    rw [lightCount_succ] at hm
    by_cases h : m < lightCount e t
    · obtain ⟨r,hr,he,hv⟩ := ih h
      exact ⟨r,by omega,he,hv⟩
    · cases he : e t <;> simp [he] at hm
      · omega
      · exact ⟨t,by omega,he,by omega⟩

theorem mass_bounds {T K : ℕ} (hT : 0 < T) (hK : 0<K) (p : ℕ → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {j : ℕ} (hj : j < number T K p ρ) :
    1 ≤ mass T K p ρ j ∧ mass T K p ρ j ≤ T := by
  have hterm : ret T p ρ (T-1) = true := by
    apply decide_eq_true
    refine ⟨⟨by omega,Or.inl (by omega)⟩, ?_⟩
    simp [exitFee, show ¬ T-1+1<T by omega,hρ]
  have hcnt := lightCount_succ (ret T p ρ) (T-1)
  rw [show T-1+1=T by omega,if_pos hterm] at hcnt
  rw [number,if_neg (by omega)] at hj
  have hmul : j*K ≤ lightCount (ret T p ρ) (T-1) :=
    (Nat.le_div_iff_mul_le hK).mp (Nat.le_of_lt_succ hj)
  obtain ⟨t,ht,he,hc⟩ := rank_reached (ret T p ρ) T (j*K) (by omega)
  have hend : endsBlock T 1 p t := (of_decide_eq_true he).1
  have hsame := kept_on_block (ρ := ρ) hend (mem_Icc.mpr ⟨blockStart_le _ _ _, le_rfl⟩)
  have hmem : t ∈ rounds T K p ρ j := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr ht,hsame.trans he,by rw [hc,Nat.mul_div_cancel _ hK]⟩
  constructor
  · change (1:ℝ) ≤ ((rounds T K p ρ j).card:ℝ)
    exact_mod_cast (show 1 ≤ (rounds T K p ρ j).card from card_pos.mpr ⟨t,hmem⟩)
  · change ((rounds T K p ρ j).card:ℝ) ≤ T
    exact_mod_cast ((card_le_card (filter_subset _ (range T))).trans_eq (card_range T) :
      (rounds T K p ρ j).card ≤ T)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gradient (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (v : ℕ → E) (j : ℕ) : E :=
  ∑ t ∈ rounds T K p ρ j, v t

omit [InnerProductSpace ℝ E] in
theorem gradient_le (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (v : ℕ → E)
    (hv : ∀ t < T, ‖v t‖ ≤ 1) (j : ℕ) : ‖gradient T K p ρ v j‖ ≤ mass T K p ρ j := by
  simpa only [one_mul] using group_gradient_norm_le (rounds T K p ρ j) v 1
    (fun t ht ↦ hv t (mem_range.mp (mem_filter.mp ht).1))

def z (d : SharpLearner.Domain E) (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (v : ℕ → E) :=
  AlgoTwoGroupTarget.reference d T (number T K p ρ) (mass T K p ρ) (gradient T K p ρ v)

def play (d : SharpLearner.Domain E) (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (v : ℕ → E) :=
  action K (ret T p ρ) (z d T K p ρ v)

theorem z_mem (d : SharpLearner.Domain E) {T K : ℕ} (hT : 0<T) (hK : 0<K)
    (p : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ 1) (j : ℕ) :
    z d T K p ρ v j ∈ d.X :=
  AlgoTwoGroupTarget.target_mem d hT (number_le T K p ρ) _ _
    (fun _ hj ↦ mass_bounds hT hK p hρ hj) (fun k _ ↦ gradient_le T K p ρ v hv k) j

theorem play_mem (d : SharpLearner.Domain E) {T K : ℕ} (hT : 0<T) (hK : 0<K)
    (p : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ 1) (t : ℕ) :
    play d T K p ρ v t ∈ d.X := action_mem hK _ d.convex (z_mem d hT hK p hρ v hv) t

theorem play_causal (d : SharpLearner.Domain E) (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ)
    (v w : ℕ → E) (t : ℕ) (h : ∀ s<t, v s=w s) : play d T K p ρ v t = play d T K p ρ w t := by
  let N := number T K p ρ
  let W := mass T K p ρ
  let predict := fun (g : ℕ → E) j ↦ if j<N then
    SharpLemmaB1.algorithm d T N W (AlgoTwoGroupTarget.outgoing N W) g j else d.start
  have heq (g : ℕ → E) : z d T K p ρ g =
      reference T K (ret T p ρ) (kept T p ρ) d.start predict g := by
    funext j
    cases j <;> rfl
  unfold play
  rw [heq,heq]
  apply action_causal _ _ _ _ _ predict _ _ _ t h
  intro v w j h
  dsimp only [predict]
  split_ifs
  · exact SharpLemmaB1.causal d T N j (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun k _ hk ↦ h k hk)
  · rfl

end
end CSC2421.AlgoTwoGroups
