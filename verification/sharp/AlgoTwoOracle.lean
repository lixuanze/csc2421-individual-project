import AlgoTwoBenchmark

/-! Run an announced-fee policy on supporting feedback at its actual physical decisions.
All intervals of the run use the same loss and gradient history. -/

namespace CSC2421.AlgoTwoOracle

open Finset AlgoTwoBenchmark
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def trace (d : SharpRescale.RawDomain E) (T : ℕ) (G : ℝ) (A : SharpNoticeUnits.Policy E)
    (p : ℕ → ℝ) (reply : ℕ → E → E) : ℕ → E :=
  SharpNoticeOracle.trace (physical d G A) p d.X (T-1) reply

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Transfer the normalized, interval-local linear guarantee to an actual online run and
to regret divided by the paper's fresh-start benchmark, on every nonempty subinterval. -/
theorem run (d : SharpRescale.RawDomain E) (hdiam : d.diameter = Metric.diam d.X)
    {T : ℕ} (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (A : SharpNoticeUnits.Policy E) (F : ℝ) (hF : 0 ≤ F)
    (causal : ∀ v w t, t<T → (∀ k<t, v k = w k) →
      A (SharpRescale.fees G p) v t = A (SharpRescale.fees G p) w t)
    (feasible : ∀ v, (∀ k<T, ‖v k‖ ≤ 1) → ∀ t<T,
      A (SharpRescale.fees G p) v t ∈ (SharpRescale.normalized d).X)
    (score : ∀ v, (∀ k<T, ‖v k‖ ≤ 1) → ∀ a b, a<b → b≤T → ∀ u ∈ (SharpRescale.normalized d).X,
      linear a b (SharpRescale.fees G p) v (A (SharpRescale.fees G p) v) u ≤
        F*Real.sqrt (SharpTrajectory.fragmentEnergy T a b (SharpRescale.fees G p)))
    (f : ℕ → E → ℝ) (reply : ℕ → E → E)
    (hr : ∀ t<T, ∀ x ∈ d.X, ‖reply t x‖ ≤ G ∧ ∀ u ∈ d.X, f t x-f t u ≤ ⟪reply t x,x-u⟫) :
    let v := trace d T G A p reply
    let x := physical d G A p v
    (∀ t<T, x t ∈ d.X ∧ v t = reply t (x t)) ∧ ∀ a b, a<b → b≤T →
      SharpFreshGameCore.best d.X a b p f x ≤ (4*Real.sqrt 3)*F*SharpSeedValue.benchmark d.X G a b p := by
  intro v x
  have realRun := SharpNoticeOracle.realization (physical d G A) p d.X (T-1) G hG.le reply
    (fun t ht y hy ↦ (hr t (by omega) y hy).1)
    (by
      intro h k t ht hpast
      unfold physical
      congr 1
      apply causal _ _ _ (by omega)
      intro s hs
      simp only [SharpRescale.gradients, hpast s hs])
    (by
      intro h hh t ht
      apply scale_back_mem
      apply feasible _ _ _ (by omega)
      intro s hs
      exact SharpRescale.grad_norm hG h (hh s (by omega)))
  have receipt (t : ℕ) (ht : t<T) : x t∈d.X ∧ v t=reply t (x t) ∧ ‖v t‖≤G :=
    realRun t (by omega)
  refine ⟨fun t ht ↦ ⟨(receipt t ht).1,(receipt t ht).2.1⟩,?_⟩
  intro a b hab hb
  apply scored d hdiam hb hG p hp v (A (SharpRescale.fees G p) (SharpRescale.gradients G v)) f _ hF
  · apply score _ _ a b hab hb
    intro t ht
    exact SharpRescale.grad_norm hG v (receipt t ht).2.2
  · intro t ht u hu
    have ht' := (mem_Ico.mp ht).2.trans_le hb
    change f t (x t)-f t u ≤ ⟪v t,x t-u⟫
    rw [(receipt t ht').2.1]
    exact (hr t ht' (x t) (receipt t ht').1).2 u hu

end
end CSC2421.AlgoTwoOracle
