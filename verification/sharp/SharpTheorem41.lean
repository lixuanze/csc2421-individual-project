import SharpTheoremUpper
import SharpLowerCommon

/-! # Theorem 4.1: the optimal all-window multiplier for announced per-unit fees -/

namespace CSC2421.SharpTheorem41

open MeasureTheory SharpSeedValue SharpFreshGameCore SharpController
open scoped RealInnerProductSpace
noncomputable section

/-- The physical domain supplied to Algorithm 3 uses its exact metric diameter. -/
def domain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (hc : IsCompact X) (hx : Convex ℝ X) (x₀ : E) (h₀ : x₀∈X)
    (hD : 0 < Metric.diam X) : SharpRescale.RawDomain E where
  X := X
  start := x₀
  start_mem := h₀
  compact := hc
  convex := hx
  diameter := Metric.diam X
  diameter_pos := hD
  bound := fun _ hu _ hv ↦ SharpDiameter.distance_bound hc hu hv

/-- A single causal run serves every nonempty interval, in the original decision and loss units.
The universal constant is outside the quantifiers for the space, horizon, schedule and losses. -/
def Achieves (C : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (X : Set E) (hc : IsCompact X) (hx : Convex ℝ X)
    (x₀ : E) (h₀ : x₀∈X) (hD : 0 < Metric.diam X)
    (T : ℕ) (G : ℝ) (_hG : 0<G) (p : ℕ → ℝ) (_hp : ∀ t, 0≤p t)
    (f : ℕ → E → ℝ) (reply : ℕ → E → E),
    (∀ t<T, ∀ x∈X, ‖reply t x‖≤G ∧ ∀ u∈X, f t x-f t u ≤ ⟪reply t x,x-u⟫) →
    let d := domain X hc hx x₀ h₀ hD
    let v := SharpRescale.trace d T G p reply
    let x := SharpRescale.decision d T G p v
    (∀ t<T, x t∈X ∧ v t=reply t (x t)) ∧
    (∀ t (g h : ℕ → E), (∀ j<t, g j=h j) →
      SharpRescale.decision d T G p g t=SharpRescale.decision d T G p h t) ∧
    ∀ a b, a<b → b≤T → best X a b p f x ≤ C*fifth T*benchmark X G a b p

/-- The announced schedule precedes even the choice of the learner's random seed space.
A fixed slope sequence and a fixed interval then witness the expected best-comparator regret. -/
def Forces (c : ℝ) : Prop :=
  let X := Set.Icc (-1:ℝ) 1
  ∀ T : ℕ, 64 ≤ T → ∃ p : ℕ → ℝ, (∀ t, 0≤p t) ∧
    ∀ seed : Seed, ∀ A : Policy seed.Ω ℝ X, ∃ b : Bool, ∃ a n : ℕ,
    let g := SharpLowerRandomized.slope b
    0<n ∧ a+n≤T ∧ admissible X 1 0 T (fun _ y ↦ g*y) ∧
      c*fifth T*benchmark X 1 a (a+n) p <
        ∫ ω, best X a (a+n) p (fun _ y ↦ g*y) (fun t ↦ A.play t (fun _ ↦ g) ω) ∂seed.measure

/-- The sharp upper and lower bounds use the same regret, comparator supremum and fresh-start
minimax benchmark. No regret estimate, partition or movement certificate is supplied. -/
theorem sharp_fifth_root : ∃ C c : ℝ, 0<C ∧ 0<c ∧ Achieves C ∧ Forces c := by
  refine ⟨SharpTheoremUpper.universalConstant, 1/52, SharpTheoremUpper.constant_pos, by norm_num, ?_, ?_⟩
  · intro E inst₁ inst₂ inst₃ inst₄ inst₅ X hc hx x₀ h₀ hD T G hG p hp f reply hg
    let d := domain X hc hx x₀ h₀ hD
    obtain ⟨hr,hi⟩ := SharpTheoremUpper.upper_bound d rfl T G hG p hp f reply hg
    exact ⟨hr,fun t g h ↦ SharpRescale.decision_causal d T G p g h t,hi⟩
  · intro T hT
    simpa only [fifth,one_div,div_eq_inv_mul,mul_one] using SharpLowerCommon.uniform_lower T hT

end
end CSC2421.SharpTheorem41
