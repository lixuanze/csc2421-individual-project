import CappedOutgoing
import PriceContraction

/-!
# A single causal learner for interval-local movement regret
-/

namespace MovementRegret.LocalMovement

open DelaySchedule MovementBudgets CappedOutgoing PriceContraction

noncomputable section

theorem capped_interval_local_movement (price : ℕ → ℝ) (T : ℕ)
    (hPrice : ∀ s, 0 ≤ price s) (hCap : ∀ s, price s ≤ ((T : ℝ) + 1) ^ 2)
    (hTerminal : price (T + 1) = 0) :
    ∃ A : Policy, LocalGuarantee A price T (logBudget T) 83000 := by
  let μ : ℕ → ℝ := fun s ↦ ((levelCount T : ℝ) + 1) * price s
  have hμ (t : ℕ) : 0 ≤ μ (t + 1) := mul_nonneg (by positivity) (hPrice _)
  have hmCap (t : ℕ) : μ (t + 1) ≤ auxiliaryCap T :=
    (mul_le_mul_of_nonneg_left (hCap _) (by positivity)).trans (auxiliary_cap T)
  have hOut := outgoing_guarantee T μ hμ hmCap
  simpa only [show (10 : ℝ) * 8300 = 83000 by norm_num] using
    bounded_local_movement_of_outgoing price T (fun s _ ↦ hPrice s) (fun s _ ↦ hCap s)
      hTerminal (level_le_logBudget T) (by norm_num : (1 : ℝ) ≤ 8300) ⟨_, hOut⟩

/-- For every finite nonnegative schedule, one deterministic causal policy
satisfies the interval-local bound for every bounded feedback stream and every
fixed scalar comparator, with no price-scale dependence in the logarithm. -/
theorem scalar_interval_local_movement (price : ℕ → ℝ) (T : ℕ)
    (hPrice : ∀ s ≤ T, 0 ≤ price s) :
    ∃ A : Policy, LocalGuarantee A price T (logBudget T) 664000 := by
  let K : ℝ := (T : ℝ) + 1
  let p := compressedPrice price K T
  have hK : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hp (s : ℕ) : 0 ≤ p s := compressedPrice_nonneg hPrice s
  have hcap (s : ℕ) : p s ≤ ((T : ℝ) + 1) ^ 2 := by
    have hh := compressedPrice_le (price := price) (T := T) (show 0 ≤ K by linarith) s
    change p s ≤ K at hh
    have hKK : K ≤ K ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ K - 1 by linarith) (show 0 ≤ K by linarith)]
    exact hh.trans hKK
  obtain ⟨A, hA⟩ := capped_interval_local_movement p T hp hcap
    (compressedPrice_after_horizon price K T)
  have hL : 1 ≤ logBudget T := by
    unfold logBudget
    have ht : (1 : ℝ) ≤ (height T : ℝ) := by exact_mod_cast height_pos T
    linarith
  refine ⟨lift price K T A, ?_⟩
  simpa only [show (8 : ℝ) * 83000 = 664000 by norm_num] using
    localGuarantee_of_capped hPrice hL (by norm_num : (1 : ℝ) ≤ 83000) hA

#print axioms scalar_interval_local_movement

end

end MovementRegret.LocalMovement
