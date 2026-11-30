import LocalMovementTheorem
import DelaySchedule

/-!
# The concrete causal reduction to interval-local movement regret
-/

namespace MovementRegret.LocalMovement

open Finset DelayedMovement DelaySchedule

noncomputable section

theorem levelCount_positive (T : ℕ) : 1 ≤ levelCount T := by
  unfold levelCount
  omega

/-- The dyadic thresholds and earliest release themselves are provided by Lean's construction. -/
def dyadicKernel (price : ℕ → ℝ) (T : ℕ)
    (hPrice : ∀ s ≤ T, 0 ≤ price s) (hCap : ∀ s ≤ T, price s ≤ ((T : ℝ) + 1) ^ 2)
    (hTerminal : price (T + 1) = 0) :
    DelayKernel price T (levelCount T) (floorTerm T) where
  threshold h := DelaySchedule.threshold price h T
  release h := DelaySchedule.release price h T hTerminal
  legal h hSlope := by
    let input : BoundedInput price h T := ⟨hPrice, hCap, hSlope, hTerminal⟩
    refine ⟨release_rule price h T hTerminal, ?_, ?_, ?_⟩
    · intro s hs
      have hl := (threshold_bounds price h T s (hPrice s hs)).1
      linarith [hPrice s hs, (floorTerm_pos T).le]
    · intro s hs
      exact (threshold_bounds price h T s (hPrice s hs)).2.le
    · intro s hs
      exact concrete_pending_card_le input hs
  feedback_causal h h' t hagree :=
    gradient_causal_all price h h' T hTerminal hagree

/-- With a causal outgoing-price guarantee, the constructed delayed learner
works simultaneously on all intervals for every allowed input stream. -/
theorem bounded_local_movement_of_outgoing
    (price : ℕ → ℝ) (T : ℕ) {L C : ℝ}
    (hPrice : ∀ s ≤ T, 0 ≤ price s) (hCap : ∀ s ≤ T, price s ≤ ((T : ℝ) + 1) ^ 2)
    (hTerminal : price (T + 1) = 0) (hL : (levelCount T : ℝ) ≤ L) (hC : 1 ≤ C)
    (hOut : ∃ A : Policy, OutgoingGuarantee A
      (fun s ↦ ((levelCount T : ℝ) + 1) * price s) T (levelCount T) L C) :
    ∃ A : Policy, LocalGuarantee A price T L (10 * C) := by
  obtain ⟨A, hA⟩ := hOut
  exact ⟨_, causal_local_of_outgoing (dyadicKernel price T hPrice hCap hTerminal)
    (floorTerm_pos T).le (floorTerm_mul_le_one T) (levelCount_positive T) hL hC hPrice hA⟩

end

end MovementRegret.LocalMovement
