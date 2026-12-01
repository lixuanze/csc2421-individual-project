import SharpLemmaB1
import SimultaneousGroups

/-! Apply the varying-cap learner to vector sums from retained groups. The shift
from outgoing to incoming fees leaves just the first move and last score to pay. -/

namespace CSC2421.AlgoTwoGroupTarget

open Finset SharpLearner SharpNoticeBaseTune MovementRegret.SimultaneousGroups
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The last group has no outgoing fee. -/
def outgoing (N : ℕ) (W : ℕ → ℝ) (s : ℕ) : ℝ := if s < N then 2*W s else 0

/-- The starting point before the first group is the fixed feasible start; target j+1
is the B.1 prediction made before the gradients of group j are observed. -/
def reference (d : Domain E) (T N : ℕ) (W : ℕ → ℝ) (g : ℕ → E) : ℕ → E
  | 0 => d.start
  | j+1 => if j < N then SharpLemmaB1.algorithm d T N W (outgoing N W) g j else d.start

theorem target_mem (d : Domain E) {T N : ℕ} (hT : 0 < T) (hN : N ≤ T)
    (W : ℕ → ℝ) (g : ℕ → E) (hW : ∀ j < N, 1 ≤ W j ∧ W j ≤ T)
    (hg : ∀ j < N, ‖g j‖ ≤ W j) (j : ℕ) : reference d T N W g j ∈ d.X := by
  have hp (k : ℕ) (_ : k<N) : 0 ≤ outgoing N W (k+1) ∧ outgoing N W (k+1) ≤ 2*T := by
    unfold outgoing
    split_ifs with ht
    · have := hW _ ht; constructor <;> linarith
    · constructor <;> positivity
  cases j with
  | zero => exact d.start_mem
  | succ j =>
    by_cases hj : j < N
    · simpa only [reference,if_pos hj] using
        (SharpLemmaB1.variable_outgoing d hT hN W _ g hW hp hg).2.1 j hj.le
    · simpa only [reference,if_neg hj] using d.start_mem

/-- On a consecutive run of complete groups, all the masses used in the B.1 estimate
belong to those same groups. In particular there is no fee from the following group. -/
theorem complete (d : Domain E) {T N : ℕ} (hT : 0 < T) (hN : N ≤ T)
    (W : ℕ → ℝ) (g : ℕ → E) (hW : ∀ j < N, 1 ≤ W j ∧ W j ≤ T)
    (hg : ∀ j < N, ‖g j‖ ≤ W j) (u : E) (hu : u ∈ d.X) {a b : ℕ} (hb : b ≤ N) :
    let z := reference d T N W g
    (∑ j ∈ Ico a b, (⟪g j, z (j+1)-u⟫ + 2*W j*‖z (j+1)-z j‖)) ≤
      153000*(budget T)*Real.sqrt (∑ j ∈ Ico a b, (W j)^2) := by
  intro z
  by_cases hab : a < b
  swap
  · simp [Ico_eq_empty hab]
  let q := b-1
  have hq : a ≤ q := by dsimp [q]; omega
  have hqb : q+1=b := by dsimp [q]; omega
  have hi : Icc a q = Ico a b := by rw [← Nat.Ico_succ_right,show q.succ=b by omega]
  let score := fun j ↦ ⟪g j,z (j+1)-u⟫
  let move := fun j ↦ ‖z (j+1)-z j‖
  have hp (k : ℕ) (_ : k<N) : 0 ≤ outgoing N W (k+1) ∧ outgoing N W (k+1) ≤ 2*T := by
    unfold outgoing
    split_ifs with ht
    · have := hW _ ht; constructor <;> linarith
    · constructor <;> positivity
  have hz (j : ℕ) : z j ∈ d.X := target_mem d hT hN W g hW hg j
  have hlast : score q ≤ W q := by
    have h := (real_inner_le_norm (g q) _).trans
      (mul_le_mul_of_nonneg_left (d.diam _ (hz (q+1)) _ hu) (norm_nonneg _))
    exact (h.trans_eq (mul_one _)).trans (hg _ (by omega))
  have hm : move a ≤ 1 := d.diam _ (hz _) _ (hz _)
  have h := group_cost_of_outgoing W (fun j ↦ ‖g j‖) score move hq
    (C:=17000) (L:=budget T) (by norm_num) (budget_one T)
    (fun j hj ↦ (hW j (by have := (mem_Icc.mp hj).2; omega)).1)
    (fun j hj ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hg j (by have := (mem_Ico.mp hj).2; omega))
    hlast hm
  have hbound (A : ℝ) (hA : 1 ≤ A) (hmax : ∀ t ∈ Ico a q, W t + 2*W (t+1) ≤ A) :
      (∑ t ∈ Ico a q, (score t + 2*W (t+1)*move (t+1))) ≤
        17000*(budget T*A + Real.sqrt (budget T * energy W (fun j ↦ ‖g j‖) a q)+1) := by
    rcases hq.eq_or_lt with he | hlt
    · subst a
      simp [energy]
      have := budget_one T
      positivity
    have raw := (SharpLemmaB1.variable_outgoing d hT hN W _ g hW hp hg).2.2
      a q hlt (by omega) u hu
    have fee (t : ℕ) (ht : t ∈ Ico a q) : outgoing N W (t+1)=2*W (t+1) := by
      apply if_pos; have := (mem_Ico.mp ht).2; omega
    have htarg (j : ℕ) (hj : j < N) : z (j+1) = SharpLemmaB1.algorithm d T N W (outgoing N W) g j :=
      if_pos hj
    have peak : VarCapInterval.peak W (outgoing N W) a q hlt ≤ A := by
      apply sup'_le
      intro t ht
      rw [fee t ht]
      exact hmax t ht
    have he : ∑ t ∈ Ico a q, (‖g t‖^2 + outgoing N W (t+1)*‖g t‖) =
        energy W (fun j ↦ ‖g j‖) a q := by
      apply sum_congr rfl
      intro t ht
      rw [fee _ ht,abs_of_nonneg (norm_nonneg _)]
    have hs : (∑ t ∈ Ico a q, (score t + 2*W (t+1)*move (t+1))) =
        ∑ t ∈ Ico a q, (⟪g t,SharpLemmaB1.algorithm d T N W (outgoing N W) g t-u⟫ +
          outgoing N W (t+1)*dist (SharpLemmaB1.algorithm d T N W (outgoing N W) g t)
            (SharpLemmaB1.algorithm d T N W (outgoing N W) g (t+1))) := by
      apply sum_congr rfl
      intro t ht
      have ht' := (mem_Ico.mp ht).2
      dsimp only [score,move]
      rw [fee _ ht,htarg _ (by omega),htarg _ (by omega),dist_eq_norm,norm_sub_rev]
    rw [hs]
    refine raw.trans ?_
    dsimp only
    rw [he]
    gcongr
    exact zero_le_one.trans (budget_one T)
  specialize h hbound
  simpa only [massSq,hi,show (9:ℝ)*17000=153000 by norm_num] using h

end
end CSC2421.AlgoTwoGroupTarget
