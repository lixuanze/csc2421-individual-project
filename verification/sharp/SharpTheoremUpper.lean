import SharpRescale
import SharpFreshGame
import SharpSeedValue
import SharpDiameter

/-! # The upper half of Theorem 4.1 in the paper's original units and minimax game -/
namespace CSC2421.SharpTheoremUpper

open Finset SharpSeedValue
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def universalConstant : ℝ := SharpUpper.upperConstant * (4*Real.sqrt 3)

theorem constant_pos : 0 < universalConstant :=
  mul_pos SharpUpper.upperConstant_pos (by positivity)

private theorem comparison (d : SharpRescale.RawDomain E) (hdiam : d.diameter=Metric.diam d.X)
    {T a b : ℕ} (hb : b≤T) {G : ℝ} (hG : 0<G) (p : ℕ → ℝ) (hp : ∀ t, 0≤p t) :
    d.diameter*G*Real.sqrt (SharpRescale.rawEnergy T a b G p) ≤
      (4*Real.sqrt 3)*benchmark d.X G a b p := by
  obtain ⟨x,hx,y,hy,hxy⟩ := SharpDiameter.attained d.compact ⟨d.start,d.start_mem⟩
  have hden : 0 < 4*Real.sqrt (3:ℝ) := by positivity
  have h := le_benchmark (X:=d.X) (G:=G) (a:=a) (b:=b) (p:=p) fun seed ↦
    SharpFreshGame.physical_benchmark seed.measure d.X hx hy d.diameter_pos hG d.bound
      (hxy.trans hdiam.symm) hb p hp
  rw [show (fun t ↦ p t/G) = SharpRescale.fees G p from rfl,
    SharpRescale.same_energy T a b G hG p, ← mul_div_assoc, div_le_iff₀ hden] at h
  exact h.trans_eq (mul_comm ..)

/-- All windows and comparators are scored against the fresh-start game. A realized sequence of
bounded supporting gradients may depend on every past decision, and on the present action. -/
theorem upper_on_transcript (d : SharpRescale.RawDomain E) (hdiam : d.diameter=Metric.diam d.X)
    (T : ℕ) (G : ℝ) (hG : 0<G) (p : ℕ → ℝ) (hp : ∀ t, 0≤p t) (g : ℕ → E)
    (hg : ∀ t<T, ‖g t‖ ≤ G) (f : ℕ → E → ℝ)
    (hs : ∀ t<T, ∀ u∈d.X, f t (SharpRescale.decision d T G p g t)-f t u ≤
      ⟪g t, SharpRescale.decision d T G p g t-u⟫) :
    ∀ a b, a<b → b≤T →
      SharpFreshGameCore.best d.X a b p f (SharpRescale.decision d T G p g) ≤
        universalConstant*SharpController.fifth T*benchmark d.X G a b p := by
  intro a b hab hb
  apply SharpFreshGameCore.best_le ⟨d.start,d.start_mem⟩
  intro u hu
  have hraw := SharpRescale.physical_upper d T a b hab hb G hG p hp g hg f u hu
    (fun t ht ↦ hs t ((mem_Ico.mp ht).2.trans_le hb) u hu)
  have hF : 0 ≤ SharpController.fifth T := by dsimp [SharpController.fifth]; positivity
  have hmul := mul_le_mul_of_nonneg_left (comparison (a:=a) d hdiam hb hG p hp)
    (mul_nonneg SharpUpper.upperConstant_pos.le hF)
  exact hraw.trans (by dsimp only [universalConstant]; linarith only [hmul])

/-- One deterministic run, generated from the successive oracle replies, serves every interval.
Only the model's compact domain, true diameter, positive gradient bound, fees and bounded
supporting feedback are supplied. The comparator supremum is inside the stated inequality. -/
theorem upper_bound (d : SharpRescale.RawDomain E) (hdiam : d.diameter=Metric.diam d.X)
    (T : ℕ) (G : ℝ) (hG : 0<G) (p : ℕ → ℝ) (hp : ∀ t, 0≤p t)
    (f : ℕ → E → ℝ) (reply : ℕ → E → E)
    (hg : ∀ t<T, ∀ x∈d.X, ‖reply t x‖≤G ∧ ∀ u∈d.X, f t x-f t u ≤ ⟪reply t x,x-u⟫) :
    let v := SharpRescale.trace d T G p reply
    let x := SharpRescale.decision d T G p v
    (∀ t<T, x t∈d.X ∧ v t=reply t (x t)) ∧
      ∀ a b, a<b → b≤T → SharpFreshGameCore.best d.X a b p f x ≤
        universalConstant*SharpController.fifth T*benchmark d.X G a b p := by
  intro v x
  have hrun := (SharpRescale.oracle_upper d T G hG p hp f reply hg).1
  change ∀ t<T, x t∈d.X ∧ v t = reply t (x t) at hrun
  refine ⟨hrun, upper_on_transcript d hdiam T G hG p hp v ?_ f ?_⟩
  · intro t ht
    rw [(hrun t ht).2]
    exact (hg t ht _ (hrun t ht).1).1
  · intro t ht u hu
    rw [(hrun t ht).2]
    exact (hg t ht _ (hrun t ht).1).2 u hu

end
end CSC2421.SharpTheoremUpper
