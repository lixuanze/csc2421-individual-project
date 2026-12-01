import SharpWindow
import SharpController

/-! # The physical regret guarantee of Algorithm 3 -/
namespace CSC2421.SharpUpper

open Finset SharpTrajectory SimultaneousPartition SharpController SharpWindow SharpTargetRun
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The constant does not depend on the decision set, the fees or the horizon. -/
def upperConstant := 2 + (2+Real.sqrt 2)*Real.sqrt 3 + middleConstant

theorem upperConstant_pos : 0 < upperConstant := by
  have h := (@middle_bound ℝ _ _).1
  dsimp [upperConstant]
  positivity

/-- No movement, endpoint, group-count, specialist, class-score or benchmark hypothesis occurs in
the bound by the actual squared overlap lengths. The feedback is bounded and supports the loss at
the action actually played, as specified by the online problem. -/
theorem physical_upper (d : SharpLearner.Domain E) {T a b : ℕ} (hab : a<b) (hbT : b≤T)
    (p : ℕ → ℝ) (hp : ∀ t, 0≤p t) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖≤1)
    (f : ℕ → E → ℝ) (u : E) (hu : u ∈ d.X)
    (hsupport : ∀ t ∈ Ico a b, f t (action d T p v t)-f t u ≤
      ⟪v t, action d T p v t-u⟫) :
    windowRegret a b (fifth T) (Real.sqrt T) p (targets d T p v) u f ≤
      upperConstant*fifth T*Real.sqrt (fragmentEnergy T a b p) := by
  let F := fifth T
  let L := Real.sqrt (T:ℝ)
  let S := fragmentEnergy T a b p
  let l := firstInterior a F L p
  let q := pastInterior b F L p
  let n := q-l-1
  let z := targets d T p v
  have hT : 0<T := by omega
  have hF : 0 < F := Real.rpow_pos_of_pos (by exact_mod_cast hT) _
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hS : 1 ≤ S := fragment_one hab hbT p
  have hSq : 1 ≤ Real.sqrt S := by
    simpa using Real.sqrt_le_sqrt hS
  have hbound := window_score hab hbT hF.le hp d.convex d.diam v z (targets_mem d hT p hp v hv)
    hu hv f hsupport (uniform_group_card hT p hp)
  have hmid : (∑ i ∈ range n, ⟪gradient T p v (l+i), z (l+i+1)-u⟫) ≤
      middleConstant*F*Real.sqrt S := by
    by_cases hn : n = 0
    · rw [hn,sum_range_zero]
      exact mul_nonneg (mul_nonneg ((@middle_bound E _ _).1.le) hF.le) (Real.sqrt_nonneg _)
    have hn' : q-l = n+1 := by dsimp [n] at *; omega
    have hqJ : q < number T p := by
      change (clock F L p (b-1)).1 < groupCount T F L p
      rw [groupCount, if_neg hT.ne']
      have h := group_index_mono F L p (show b-1 ≤ T-1 by omega)
      exact Nat.lt_succ_of_le h
    have hen : l+n ≤ number T p := by omega
    have he := @interior_energy T a b F L hF.le hL p hp
    change ∑ j ∈ Ico l q, groupEnergy T F L p j ≤ S at he
    rw [sum_Ico_eq_sum_range, hn'] at he
    exact (@physical_middle E _ _).2 d T l n p v u S hT hp hv hu hen he
  have hmove : F*(Real.sqrt S+1) ≤ 2*F*Real.sqrt S := by nlinarith [mul_le_mul_of_nonneg_left hSq hF.le]
  have heq : Real.sqrt ((3*F^2)*S) = Real.sqrt 3 * F * Real.sqrt S := by
    rw [Real.sqrt_mul (by positivity : (0:ℝ)≤3*F^2),Real.sqrt_mul (by norm_num : (0:ℝ)≤3),
      Real.sqrt_sq hF.le]
  change windowRegret a b F L p z u f ≤ F*(Real.sqrt S+1) +
    (2+Real.sqrt 2)*Real.sqrt ((3*F^2)*S) +
      ∑ i ∈ range n, ⟪gradient T p v (l+i), z (l+i+1)-u⟫ at hbound
  rw [heq] at hbound
  change _ ≤ (2+(2+Real.sqrt 2)*Real.sqrt 3+middleConstant)*F*Real.sqrt S
  linarith only [hbound,hmove,hmid]

end
end CSC2421.SharpUpper
