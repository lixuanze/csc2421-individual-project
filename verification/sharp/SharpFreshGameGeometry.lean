import SharpFreshGameCore

/-! Projecting onto a diameter of length D gives a scalar coordinate in [-1/2,1/2].
For the fixed signed linear losses used by the adversary, the best comparator is always
one of the two diameter endpoints, independently of the learner's random seed. -/

namespace CSC2421.SharpFreshGameGeometry
open Finset MeasureTheory CSC2421.SharpFreshGameCore
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def axis (x₀ x₁ : E) (D : ℝ) : E := D⁻¹ • (x₁-x₀)
def coord (x₀ v : E) (D : ℝ) (x : E) : ℝ := ⟪v,x-x₀⟫_ℝ / D - 1/2
def sampleLoss (x₀ v : E) (D G : ℝ) (g : ℕ → ℝ) (t : ℕ) (x : E) : ℝ :=
  (D*G)*(g t*coord x₀ v D x)
def feedback (v : E) (G : ℝ) (g : ℕ → ℝ) (t : ℕ) : E := (G*g t) • v

theorem axis_norm {x₀ x₁ : E} {D : ℝ} (hD : 0 < D) (he : ‖x₁-x₀‖=D) :
    ‖axis x₀ x₁ D‖=1 := by
  simp [axis, norm_smul, Real.norm_eq_abs, abs_of_pos hD, he, hD.ne']

theorem endpoints {x₀ x₁ : E} {D : ℝ} (hD : 0<D) (he : ‖x₁-x₀‖=D) :
    coord x₀ (axis x₀ x₁ D) D x₀ = -1/2 ∧ coord x₀ (axis x₀ x₁ D) D x₁ = 1/2 := by
  constructor
  · norm_num [coord]
  · simp [coord, axis, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    field_simp
    ring

theorem coord_diff (x₀ v x y : E) (D : ℝ) :
    coord x₀ v D x - coord x₀ v D y = ⟪v,x-y⟫_ℝ / D := by
  simp only [coord,inner_sub_right]
  ring

theorem coord_lipschitz {D : ℝ} (hD : 0<D) {v : E} (hv : ‖v‖=1) (x₀ x y : E) :
    |coord x₀ v D x - coord x₀ v D y| ≤ ‖x-y‖ / D := by
  rw [coord_diff, abs_div,abs_of_pos hD]
  exact div_le_div_of_nonneg_right (by simpa [hv] using abs_real_inner_le_norm v (x-y)) hD.le

theorem coord_bounded {X : Set E} {D : ℝ} (hD : 0<D) {x₀ x₁ : E} (hx₀ : x₀∈X)
    (hx₁ : x₁∈X) (he : ‖x₁-x₀‖=D) (hd : ∀ x∈X, ∀ u∈X, ‖x-u‖≤D) {x : E} (hx : x∈X) :
    |coord x₀ (axis x₀ x₁ D) D x| ≤ 1/2 := by
  let v := axis x₀ x₁ D
  have h₀ := coord_lipschitz hD (axis_norm hD he) x₀ x x₀
  have h₁ := coord_lipschitz hD (axis_norm hD he) x₀ x x₁
  rw [(endpoints hD he).1] at h₀
  rw [(endpoints hD he).2] at h₁
  have hu₀ : ‖x-x₀‖/D ≤ 1 := (div_le_one hD).mpr (hd _ hx _ hx₀)
  have hu₁ : ‖x-x₁‖/D ≤ 1 := (div_le_one hD).mpr (hd _ hx _ hx₁)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h₁.trans hu₁)).1],
    by linarith [(abs_le.mp (h₀.trans hu₀)).2]⟩

theorem loss_linear (x₀ v x u : E) {D G : ℝ} (hD : 0<D) (g : ℕ → ℝ) (t : ℕ) :
    sampleLoss x₀ v D G g t x - sampleLoss x₀ v D G g t u =
      ⟪feedback v G g t,x-u⟫_ℝ := by
  rw [feedback,real_inner_smul_left]
  unfold sampleLoss
  rw [show D*G*(g t*coord x₀ v D x) - D*G*(g t*coord x₀ v D u) =
    D*G*g t*(coord x₀ v D x-coord x₀ v D u) by ring, coord_diff]
  field_simp
  ring

theorem gradient_norm {G : ℝ} (hG : 0 ≤ G) {v : E} (hv : ‖v‖=1) {g : ℕ → ℝ}
    (hg : ∀ t, |g t| ≤ 1) (t : ℕ) : ‖feedback v G g t‖ ≤ G := by
  simp only [feedback,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hG,hv,mul_one]
  exact mul_le_of_le_one_right hG (hg t)

private theorem expand_regret (x₀ v : E) (D G : ℝ) (g p : ℕ → ℝ) (a b : ℕ) (x : ℕ → E)
    (u : E) : regret a b p (sampleLoss x₀ v D G g) x u =
    (D*G) * ((∑ t ∈ Ico a b, g t * coord x₀ v D (x t)) -
      (∑ t ∈ Ico a b, g t)*coord x₀ v D u) +
      ∑ t ∈ Ico a (b-1), p (t+1)*‖x (t+1)-x t‖ := by
  simp [regret,sampleLoss,sum_sub_distrib,mul_sum,sum_mul,mul_sub]

theorem best_formula {X : Set E} {x₀ x₁ : E} {D G : ℝ} (hD : 0<D) (hG : 0<G)
    (hx₀ : x₀∈X) (hx₁ : x₁∈X) (he : ‖x₁-x₀‖=D) (hd : ∀ x∈X, ∀ u∈X, ‖x-u‖≤D)
    (g p : ℕ → ℝ) (a b : ℕ) (x : ℕ → E) :
    let v := axis x₀ x₁ D
    best X a b p (sampleLoss x₀ v D G g) x =
      D*G*((∑ t ∈ Ico a b, g t * coord x₀ v D (x t)) + |∑ t ∈ Ico a b, g t|/2) +
      ∑ t ∈ Ico a (b-1), p (t+1)*‖x (t+1)-x t‖ := by
  let v := axis x₀ x₁ D
  let z := ∑ t ∈ Ico a b, g t
  let K := ∑ t ∈ Ico a b, g t * coord x₀ v D (x t)
  let M := ∑ t ∈ Ico a (b-1), p (t+1)*‖x (t+1)-x t‖
  change best X a b p (sampleLoss x₀ v D G g) x = D*G*(K+|z|/2)+M
  have hub (u : E) (hu : u∈X) : regret a b p (sampleLoss x₀ v D G g) x u ≤ D*G*(K+|z|/2)+M := by
    rw [expand_regret]
    change D*G*(K-z*coord x₀ v D u)+M ≤ _
    have hab : |z*coord x₀ v D u| ≤ |z| * (1/2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (coord_bounded hD hx₀ hx₁ he hd hu) (abs_nonneg z)
    gcongr
    linarith [(abs_le.mp hab).1]
  apply le_antisymm (best_le ⟨x₀,hx₀⟩ hub)
  unfold best
  apply le_csSup
  · exact ⟨_,by rintro _ ⟨u, hu, rfl⟩; exact hub _ hu⟩
  · by_cases hz : 0 ≤ z
    · refine ⟨x₀,hx₀,?_⟩
      simp only []
      rw [expand_regret]
      change D*G*(K-z*coord x₀ v D x₀)+M=_
      rw [(endpoints hD he).1, abs_of_nonneg hz]
      ring
    · refine ⟨x₁,hx₁,?_⟩
      simp only []
      rw [expand_regret]
      change D*G*(K-z*coord x₀ v D x₁)+M=_
      rw [(endpoints hD he).2,abs_of_neg (lt_of_not_ge hz)]
      ring

end
end CSC2421.SharpFreshGameGeometry
