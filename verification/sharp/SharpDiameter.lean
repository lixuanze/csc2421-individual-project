import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! # Diameter endpoints, with the paper's metric definition of D -/
namespace CSC2421.SharpDiameter

open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- On a nonempty compact decision set the true diameter is realized by two feasible actions. -/
theorem attained {X : Set E} (hX : IsCompact X) (hne : X.Nonempty) :
    ∃ x∈X, ∃ y∈X, ‖y-x‖ = Metric.diam X := by
  obtain ⟨v, hv, hm⟩ := (hX.prod hX).exists_isMaxOn (hne.prod hne)
    (continuous_snd.dist continuous_fst).continuousOn
  refine ⟨v.1,hv.1,v.2,hv.2,?_⟩
  rw [← dist_eq_norm]
  refine le_antisymm (Metric.dist_le_diam_of_mem hX.isBounded hv.2 hv.1)
    (Metric.diam_le_of_forall_dist_le dist_nonneg ?_)
  intro x hx y hy
  exact hm (show (y,x) ∈ X ×ˢ X from ⟨hy,hx⟩)

/-- The diameter premise used in the unnormalized learner follows from metric diameter. -/
theorem distance_bound {X : Set E} (hX : IsCompact X) {x y : E} (hx : x∈X) (hy : y∈X) :
    ‖x-y‖ ≤ Metric.diam X := by
  simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX.isBounded hx hy

end
end CSC2421.SharpDiameter
