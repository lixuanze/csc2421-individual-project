import SharpTrajectoryGroups
import SharpTargetFeedback

/-! Feedback available to each copy of Algorithm 3 from its physical rounds. -/

namespace CSC2421.SharpWindow

open Finset SharpTrajectory SimultaneousPartition
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def blockGradient (p : ℕ → ℝ) (v : ℕ → E) (i : ℕ) : E :=
  ∑ t ∈ sourceBlock 1 p i, v t

def left (T : ℕ) (F L : ℝ) (p : ℕ → ℝ) (v : ℕ → E) (j : ℕ) : E :=
  ∑ i ∈ groupBlocks T F L p j, (1 - (clock F L p i).2) • blockGradient p v i

def right (T : ℕ) (F L : ℝ) (p : ℕ → ℝ) (v : ℕ → E) (j : ℕ) : E :=
  ∑ i ∈ groupBlocks T F L p j, (clock F L p i).2 • blockGradient p v i

def feedback (T : ℕ) (F L : ℝ) (p : ℕ → ℝ) (v : ℕ → E) (j : ℕ) : E :=
  right T F L p v j + left T F L p v (j+1)

end
end CSC2421.SharpWindow
