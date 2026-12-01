import SharpTheoremUpper
import SharpNoticeOracle

/-! Transfer a physical trajectory's normalized linear score to the original losses and the
paper's fresh-start minimax value. Both branches of Algorithm 2 use the same transfer. -/

namespace CSC2421.AlgoTwoBenchmark

open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The outgoing edge of the last scored round is outside the physical window. -/
def linear (a b : ℕ) (p : ℕ → ℝ) (g x : ℕ → E) (u : E) : ℝ :=
  (∑ t ∈ Ico a b, ⟪g t,x t-u⟫) + ∑ t ∈ Ico a (b-1), p (t+1)*‖x (t+1)-x t‖

/-- Express a normalized learner's actions and feedback in the original units. -/
def physical (d : SharpRescale.RawDomain E) (G : ℝ) (A : SharpNoticeUnits.Policy E) :
    SharpNoticeUnits.Policy E := fun p g t ↦
  d.diameter • A (SharpRescale.fees G p) (SharpRescale.gradients G g) t

theorem scale_back_mem (d : SharpRescale.RawDomain E) (z : E)
    (hz : z ∈ (SharpRescale.normalized d).X) : d.diameter • z ∈ d.X := by
  obtain ⟨y,hy,rfl⟩ := hz
  simpa [smul_smul, mul_inv_cancel₀ d.diameter_pos.ne'] using hy

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The benchmark comparison uses the fresh-start game on this interval, with the actual
fees and the supremum over all fixed feasible comparators. -/
theorem scored (d : SharpRescale.RawDomain E) (hdiam : d.diameter = Metric.diam d.X)
    {T a b : ℕ} (hb : b ≤ T) {G : ℝ} (hG : 0 < G) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (g y : ℕ → E) (f : ℕ → E → ℝ)
    (hs : ∀ t ∈ Ico a b, ∀ u ∈ d.X, f t (d.diameter • y t)-f t u ≤ ⟪g t,d.diameter • y t-u⟫)
    {F : ℝ} (hF : 0 ≤ F)
    (hlin : ∀ u ∈ (SharpRescale.normalized d).X,
      linear a b (SharpRescale.fees G p) (SharpRescale.gradients G g) y u ≤
        F*Real.sqrt (SharpTrajectory.fragmentEnergy T a b (SharpRescale.fees G p))) :
    SharpFreshGameCore.best d.X a b p f (fun t ↦ d.diameter • y t) ≤
      (4*Real.sqrt 3)*F*SharpSeedValue.benchmark d.X G a b p := by
  apply SharpFreshGameCore.best_le ⟨d.start,d.start_mem⟩
  intro u hu
  let D := d.diameter
  let u' := D⁻¹ • u
  have hd : 0 < D := d.diameter_pos
  have hg : 0 ≤ D*G := (mul_pos hd hG).le
  have heq : linear a b p g (fun t ↦ D • y t) u =
      (D*G)*linear a b (SharpRescale.fees G p) (SharpRescale.gradients G g) y u' := by
    unfold linear
    rw [mul_add, mul_sum, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro t _
      exact SharpRescale.score_scale d G hG (g t) (y t) u
    · apply sum_congr rfl
      intro t _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      dsimp only [SharpRescale.fees]
      field_simp [hG.ne']
      ring
  have h := mul_le_mul_of_nonneg_left (hlin u' ⟨u,hu,rfl⟩) hg
  rw [← heq, SharpRescale.same_energy T a b G hG p] at h
  have hloss : SharpFreshGameCore.regret a b p f (fun t ↦ D • y t) u ≤
      linear a b p g (fun t ↦ D • y t) u :=
    add_le_add_right (sum_le_sum (fun t ht ↦ hs t ht u hu)) _
  have hbmk := mul_le_mul_of_nonneg_left (SharpTheoremUpper.comparison (a:=a) d hdiam hb hG p hp) hF
  change F*(D*G*Real.sqrt (SharpRescale.rawEnergy T a b G p)) ≤ _ at hbmk
  exact hloss.trans <| h.trans <| by linarith only [hbmk]

end
end CSC2421.AlgoTwoBenchmark
