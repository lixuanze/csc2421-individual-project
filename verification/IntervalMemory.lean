import IntervalMovement
import MemoryPolicy

/-!
# Online learning with varying memory and the exposure-only best-cut bound
-/

namespace MovementRegret

open MemoryPolicy MovementBudgets

noncomputable section

/-- For a known legal memory schedule, one causal policy attains the
exposure-only bound on every interval for every coordinate-Lipschitz loss stream
with convex, 1-Lipschitz diagonals. The oracle is evaluated on the slopes
actually revealed along that policy's trajectory. -/
theorem exposure_only_memory (memory : ℕ → ℕ) (T : ℕ) (hlegal : ∀ t, memory t ≤ t) :
    ∃ (X : LossPolicy) (H : LossStream → ℕ → ℝ),
      Causal X ∧ (∀ loss t, |X loss t| ≤ 1) ∧
      (∀ loss t, |H loss t| ≤ 1) ∧
      (∀ loss loss' t, (∀ s ≤ t, loss s = loss' s) → H loss t = H loss' t) ∧
      (∀ loss, (∀ t ≤ T, RegularDiagonal (diagonal (loss t))) →
        ∀ t ≤ T, IsSupportingSlope (diagonal (loss t)) (X loss t) (H loss t)) ∧
      ∀ (loss : LossStream), CoordinateWindow memory loss →
        (∀ t ≤ T, RegularDiagonal (diagonal (loss t))) →
        ∀ a b, b ≤ T → worstHistoryRegret loss (X loss) a b ≤
          exposureOracleBound memory (H loss) T a b (664000 * logBudget T ^ 2) := by
  have hL : 1 ≤ logBudget T :=
    (by exact_mod_cast (LocalMovement.levelCount_positive T) :
      (1 : ℝ) ≤ (DelaySchedule.levelCount T : ℝ)).trans (level_le_logBudget T)
  exact exists_causal_memory_policy
    (LocalMovement.scalar_interval_local_movement (memoryPrice memory T) T
      (fun _ _ ↦ Nat.cast_nonneg _)) hL (by norm_num) hlegal

#print axioms exposure_only_memory

end

end MovementRegret
