import AlgoTwoPrice
import AlgoTwoGroupedBound

/-! Choose the branch once from the announced schedule. Its normalized physical score is
bounded on every interval of the same run. -/
namespace CSC2421.AlgoTwoPolicy

open MovementRegret.SimultaneousAssembly AlgoTwoSelection
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def capFactor (T : ℕ) (p : ℕ → ℝ) := Real.sqrt (AlgoTwoPrice.kappa T p * tunedLog T)

def multiplier (T : ℕ) (p : ℕ → ℝ) :=
  min (capFactor T p) (factor T p (choice T p))

/-- Ties use the price-cap branch as in the displayed algorithm. -/
def play (d : SharpLearner.Domain E) (T : ℕ) : SharpNoticeUnits.Policy E := fun p v ↦
  if capFactor T p ≤ factor T p (choice T p) then AlgoTwoPrice.action d T p v
  else AlgoTwoGroups.play d T (choice T p).2 p (choice T p).1 v

theorem causal (d : SharpLearner.Domain E) (T : ℕ) (p : ℕ → ℝ) (v w : ℕ → E) (t : ℕ)
    (h : ∀ k<t, v k = w k) : play d T p v t = play d T p w t := by
  unfold play
  split
  · exact AlgoTwoPrice.causal d T p v w t h
  · exact AlgoTwoGroups.play_causal d T _ p _ v w t h

theorem feasible (d : SharpLearner.Domain E) {T : ℕ} (hT : 1 ≤ T) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (v : ℕ → E) (hv : ∀ k<T, ‖v k‖ ≤ 1) (t : ℕ) (ht : t<T) :
    play d T p v t ∈ d.X := by
  have hvp := admissible hT hp (choice_mem T p)
  unfold play
  split
  · exact AlgoTwoPrice.feasible d T hT p hp v hv t ht.le
  · exact AlgoTwoGroups.play_mem d hT hvp.2.1 p hvp.1 v hv t

theorem multiplier_nonneg {T : ℕ} (hT : 1 ≤ T) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) :
    0 ≤ multiplier T p := le_min (Real.sqrt_nonneg _) (factor_nonneg hT hp (choice_mem T p))

theorem multiplier_fifth {T : ℕ} (hT : 1 ≤ T) (p : ℕ → ℝ) :
    multiplier T p ≤ 23 * tunedRoot T := (min_le_right ..).trans (fifth_root hT p)

theorem window (d : SharpLearner.Domain E) {T a b : ℕ} (hab : a<b) (hb : b≤T) (p : ℕ → ℝ)
    (hp : ∀ t, 0≤p t) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ 1) (u : E) (hu : u ∈ d.X) :
    AlgoTwoBenchmark.linear a b p v (play d T p v) u ≤
      46000000 * multiplier T p * Real.sqrt (SharpTrajectory.fragmentEnergy T a b p) := by
  have hT : 1 ≤ T := by omega
  have hvp := admissible hT hp (choice_mem T p)
  by_cases h : capFactor T p ≤ factor T p (choice T p)
  · simp only [play, h, if_true, multiplier, min_eq_left h]
    apply (AlgoTwoPrice.cap_window d hab hb p hp v hv u hu).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  · simp only [play, h, if_false, multiplier, min_eq_right (le_of_not_ge h)]
    exact AlgoTwoGroupedBound.grouped d hT hvp.2.1 hab hb p hp hvp.1 v hv u hu

end
end CSC2421.AlgoTwoPolicy
