import SharpFreshGameGeometry
import SharpTrajectoryBenchmark

/-! The fresh-start minimax lower bound for an arbitrary Euclidean domain in original units.
One fixed signed linear sequence is extracted for each seed-randomized learner. -/

namespace CSC2421.SharpFreshGame
open Finset MeasureTheory CSC2421.SharpFreshGameCore CSC2421.SharpFreshGameGeometry
open CSC2421.SharpTrajectory
open scoped InnerProductSpace
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private def localHist (a t : ℕ) (s : Fin t → ℝ) (G : ℝ) (v : E) : Fin (t-a) → E :=
  fun i ↦ (G*s ⟨a+i.val, by have := i.isLt; omega⟩) • v

theorem physical_benchmark (X : Set E) {x₀ x₁ : E} (hx₀ : x₀∈X) (hx₁ : x₁∈X)
    {D G : ℝ} (hD : 0<D) (hG : 0<G) (hd : ∀ x∈X, ∀ u∈X, ‖x-u‖≤D)
    (he : ‖x₁-x₀‖=D) {T a b : ℕ} (hbT : b≤T) (fee : ℕ → ℝ) (hp : ∀ t, 0≤fee t) :
    D*G*(Real.sqrt (fragmentEnergy T a b (fun t ↦ fee t/G))/(4*Real.sqrt 3)) ≤
      value μ X G a b fee := by
  apply le_csInf (achievable_nonempty μ hG.le hx₀ hd a b fee)
  rintro c ⟨A,hA⟩
  let v := axis x₀ x₁ D
  have hv : ‖v‖=1 := axis_norm hD he
  let choose := fun (t : ℕ) (s : Fin t → ℝ) ↦
    ∫ ω, coord x₀ v D (A.play (t-a) (localHist a t s G v) ω) ∂μ
  obtain ⟨g,hg,hphys⟩ := CSC2421.SharpTrajectoryBenchmark.physical_lower (a := a) hbT
    (fun t ↦ fee t/G) (fun t ↦ div_nonneg (hp _) hG.le) choose
  let f := sampleLoss x₀ v D G g
  let h := fun (_ : Ω) ↦ feedback v G g
  let x := fun t ω ↦ path A a h ω t
  let z := fun t ω ↦ coord x₀ v D (x t ω)
  let y := fun t ↦ ∫ ω, z t ω ∂μ
  let d := fun t ω ↦ ‖x (t+1) ω - x t ω‖
  have hscalar : Real.sqrt (fragmentEnergy T a b fun t ↦ fee t / G) / (4 * Real.sqrt 3) ≤
      (∑ t ∈ Ico a b, g t*y t) +
      (∑ t ∈ Ico a (b-1), fee (t+1)/G*|y (t+1)-y t|) +
      |∑ t ∈ Ico a b, g t|/2 := hphys
  have had : admissible X G a b f := fun t _ x _ ↦
    ⟨_,gradient_norm hG.le hv hg t,fun u _ ↦ (loss_linear x₀ v x u hD g t).le⟩
  have hs : supports A G a b f h := fun ω t _ ↦
    ⟨gradient_norm hG.le hv hg t,fun u _ ↦ (loss_linear x₀ v _ u hD g t).le⟩
  have hx (t : ℕ) : Measurable (x t) :=
    A.measurable (t-a) (fun j ↦ feedback v G g (a+j.val))
  have hzi (t : ℕ) : Integrable (z t) μ := by
    have hcz : Continuous (coord x₀ v D) :=
      ((continuous_const.inner (continuous_id.sub continuous_const)).div_const D).sub continuous_const
    apply (integrable_const (1/2:ℝ)).mono' (hcz.measurable.comp (hx t)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs,z,v] using coord_bounded hD hx₀ hx₁ he hd (A.feasible _ _ ω)
  have hdi (t : ℕ) : Integrable (d t) μ := by
    apply (integrable_const D).mono' (((hx (t+1)).sub (hx t)).norm.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa [d,Real.norm_eq_abs] using hd _ (A.feasible _ _ ω) _ (A.feasible _ _ ω)
  have hedge (t : ℕ) : D * |y (t+1)-y t| ≤ ∫ ω, d t ω ∂μ := by
    have hgeom (ω : Ω) : D * |z (t+1) ω-z t ω| ≤ d t ω := by
      have hh := (le_div_iff₀ hD).mp (coord_lipschitz hD hv x₀ (x (t+1) ω) (x t ω))
      simpa only [mul_comm] using hh
    have hmean := norm_integral_le_integral_norm (μ := μ) (fun ω ↦ z (t+1) ω - z t ω)
    simp only [Real.norm_eq_abs,integral_sub (hzi (t+1)) (hzi t)] at hmean
    calc
      _ ≤ D*(∫ ω, |z (t+1) ω-z t ω| ∂μ) := mul_le_mul_of_nonneg_left hmean hD.le
      _ = ∫ ω, D*|z (t+1) ω-z t ω| ∂μ := (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono (((hzi (t+1)).sub (hzi t)).abs.const_mul D) (hdi t) hgeom
  let W := Ico a b
  let edges := Ico a (b-1)
  let K := |∑ t ∈ W, g t| / 2
  let loss := fun ω ↦ ∑ t ∈ W, g t*z t ω
  let movement := fun ω ↦ ∑ t ∈ edges, fee (t+1)*d t ω
  have hl : Integrable loss μ := integrable_finset_sum _ (fun t _ ↦ (hzi t).const_mul _)
  have hm : Integrable movement μ := integrable_finset_sum _ (fun t _ ↦ (hdi t).const_mul _)
  have hf (ω : Ω) : best X a b fee f (path A a h ω) = D*G*(loss ω+K)+movement ω :=
    best_formula hD hG hx₀ hx₁ he hd g fee a b _
  have hi : Integrable (fun ω ↦ best X a b fee f (path A a h ω)) μ := by
    simp_rw [hf]
    exact ((hl.add (integrable_const K)).const_mul _).add hm
  have hscore := hA f h had hs hi
  have hli : (∫ ω, loss ω ∂μ) = ∑ t ∈ W, g t*y t := by
    unfold loss
    rw [integral_finset_sum _ (fun t _ ↦ (hzi t).const_mul (g t))]
    simp only [integral_const_mul,y]
  have hmi : (∫ ω, movement ω ∂μ) = ∑ t ∈ edges, fee (t+1)*(∫ ω, d t ω ∂μ) := by
    unfold movement
    rw [integral_finset_sum _ (fun t _ ↦ (hdi t).const_mul (fee (t+1)))]
    simp only [integral_const_mul]
  have hefee : D*G*(∑ t ∈ edges, fee (t+1)/G*|y (t+1)-y t|) ≤ ∫ ω, movement ω ∂μ := by
    rw [mul_sum,hmi]
    apply sum_le_sum
    intro t _
    have heq : D*G*(fee (t+1)/G*|y (t+1)-y t|) = fee (t+1)*(D*|y (t+1)-y t|) := by
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hedge t) (hp _)
  simp_rw [hf] at hscore
  rw [integral_add ((hl.add'' (integrable_const K)).const_mul (D*G)) hm, integral_const_mul,
    integral_add hl (integrable_const K),hli] at hscore
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at hscore
  have hh := mul_le_mul_of_nonneg_left hscalar (mul_nonneg hD.le hG.le)
  change _ ≤ D*G*((∑ t ∈ W, g t*y t) + (∑ t ∈ edges, fee (t+1)/G*|y (t+1)-y t|) + K) at hh
  linarith only [hh, hscore, hefee]

end
end CSC2421.SharpFreshGame
