import AlgoTwoPolicy
import AlgoTwoOracle

/-! Algorithm 2 on its own bounded supporting feedback, in the original units. The price
schedule and the horizon are fixed before the run. The caller supplies no group bounds,
interval decomposition, or intermediate benchmark comparison. -/
namespace CSC2421.SharpAlgorithmTwo

open AlgoTwoBenchmark AlgoTwoPolicy
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def constant : ℝ := (4 * Real.sqrt 3) * 46000000

def algorithm (d : SharpRescale.RawDomain E) (T : ℕ) (G : ℝ) :=
  physical d G (play (SharpRescale.normalized d) T)

def trace (d : SharpRescale.RawDomain E) (T : ℕ) (G : ℝ) :=
  AlgoTwoOracle.trace d T G (play (SharpRescale.normalized d) T)

/-- One feasible causal run attains the smaller of the price-cap factor and the optimized
eligible-exit factor on every interval, relative to the actual fresh-start minimax game. -/
theorem schedule_sensitive (d : SharpRescale.RawDomain E) (hdiam : d.diameter = Metric.diam d.X)
    {T : ℕ} (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (f : ℕ → E → ℝ) (reply : ℕ → E → E)
    (hr : ∀ t<T, ∀ x∈d.X, ‖reply t x‖ ≤ G ∧ ∀ u∈d.X, f t x-f t u ≤ ⟪reply t x,x-u⟫) :
    let v := trace d T G p reply
    let x := algorithm d T G p v
    (∀ t<T, x t∈d.X ∧ v t = reply t (x t)) ∧ ∀ a b, a<b → b≤T →
      SharpFreshGameCore.best d.X a b p f x ≤
        constant * multiplier T (SharpRescale.fees G p) * SharpSeedValue.benchmark d.X G a b p := by
  let q := SharpRescale.fees G p
  let D := SharpRescale.normalized d
  have hq (t : ℕ) : 0 ≤ q t := div_nonneg (hp t) hG.le
  have hM := multiplier_nonneg hT q hq
  have result := AlgoTwoOracle.run d hdiam hT hG p hp (play D T)
    (46000000 * multiplier T q) (mul_nonneg (by norm_num) hM)
    (fun v w t _ ↦ causal D T q v w t)
    (fun v hv t ht ↦ feasible D hT q hq v hv t ht)
    (fun v hv _ _ hab hb u hu ↦ window D hab hb q hq v hv u hu) f reply hr
  simpa only [constant,mul_assoc,algorithm,trace,D,q] using result

/-- The same trajectory also attains the uniform fifth-root bound with the logarithm
of Algorithm 2, for every announced nonnegative schedule. -/
theorem uniform (d : SharpRescale.RawDomain E) (hdiam : d.diameter = Metric.diam d.X)
    {T : ℕ} (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (f : ℕ → E → ℝ) (reply : ℕ → E → E)
    (hr : ∀ t<T, ∀ x∈d.X, ‖reply t x‖ ≤ G ∧ ∀ u∈d.X, f t x-f t u ≤ ⟪reply t x,x-u⟫)
    {a b : ℕ} (hab : a<b) (hb : b≤T) :
    SharpFreshGameCore.best d.X a b p f (algorithm d T G p (trace d T G p reply)) ≤
      constant * (23 * MovementRegret.SimultaneousAssembly.tunedRoot T) *
        SharpSeedValue.benchmark d.X G a b p := by
  have h := SharpTheoremUpper.comparison (a:=a) d hdiam hb hG p hp
  have h0 : 0 ≤ d.diameter*G*Real.sqrt (SharpRescale.rawEnergy T a b G p) :=
    mul_nonneg (mul_nonneg d.diameter_pos.le hG.le) (Real.sqrt_nonneg _)
  have hbmk := nonneg_of_mul_nonneg_right (h0.trans h) (by positivity : (0:ℝ) < 4*Real.sqrt 3)
  have hc : 0 ≤ constant := by unfold constant; positivity
  exact ((schedule_sensitive d hdiam hT hG p hp f reply hr).2 a b hab hb).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (multiplier_fifth hT _) hc) hbmk)

end
end CSC2421.SharpAlgorithmTwo
