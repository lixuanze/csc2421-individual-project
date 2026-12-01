import SharpAlgorithmTwo

/-! The physical theorem for an observed feedback history. Only the vectors received
at the actual decisions need to support the losses. -/
namespace CSC2421.AlgoTwoTranscript

open AlgoTwoBenchmark AlgoTwoPolicy SharpAlgorithmTwo
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- For any history of bounded supporting vectors at the actual decisions of Algorithm 2,
the same decisions satisfy the schedule-sensitive bound on every nonempty interval. -/
theorem schedule_sensitive (d : SharpRescale.RawDomain E) (hdiam : d.diameter = Metric.diam d.X)
    {T : ℕ} (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (f : ℕ → E → ℝ) (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ G)
    (hs : ∀ t<T, ∀ u∈d.X, f t (algorithm d T G p v t)-f t u ≤
      ⟪v t,algorithm d T G p v t-u⟫) :
    let x := algorithm d T G p v
    (∀ t<T, x t ∈ d.X) ∧ ∀ a b, a<b → b≤T →
      SharpFreshGameCore.best d.X a b p f x ≤
        constant * multiplier T (SharpRescale.fees G p) * SharpSeedValue.benchmark d.X G a b p := by
  intro x
  let q := SharpRescale.fees G p
  let D := SharpRescale.normalized d
  let g := SharpRescale.gradients G v
  let y := play D T q g
  have hq (t : ℕ) : 0 ≤ q t := div_nonneg (hp t) hG.le
  have hg (t : ℕ) (ht : t<T) : ‖g t‖ ≤ 1 := SharpRescale.grad_norm hG v (hv t ht)
  refine ⟨fun t ht ↦ scale_back_mem d _ (feasible D hT q hq g hg t ht),?_⟩
  intro a b hab hb
  have hM := multiplier_nonneg hT q hq
  have r := scored (a:=a) d hdiam hb hG p hp v y f
    (fun t ht ↦ hs t ((Finset.mem_Ico.mp ht).2.trans_le hb))
    (F:=46000000*multiplier T q) (mul_nonneg (by norm_num) hM)
    (fun u hu ↦ window D hab hb q hq g hg u hu)
  simpa only [constant,mul_assoc] using r

end
end CSC2421.AlgoTwoTranscript
