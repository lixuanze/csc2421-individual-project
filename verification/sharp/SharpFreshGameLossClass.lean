import SharpFreshGameCore
import Mathlib.Analysis.Convex.Function

/-! The supporting-gradient definition used by the fresh game implies the manuscript's
convexity and Lipschitz inequalities on the feasible set, including its boundary. -/

namespace CSC2421.SharpFreshGameLossClass
open Finset MeasureTheory CSC2421.SharpFreshGameCore
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem convex_of_support {X : Set E} {G : ℝ} {a b t : ℕ} {f : ℕ → E → ℝ}
    (hX : Convex ℝ X) (hf : admissible X G a b f) (ht : t ∈ Ico a b) :
    ConvexOn ℝ X (f t) := by
  refine ⟨hX, ?_⟩
  intro x hx y hy α β hα hβ hsum
  let z := α • x + β • y
  obtain ⟨h, _, hsup⟩ := hf t ht z (hX hx hy hα hβ hsum)
  have hm := add_le_add (mul_le_mul_of_nonneg_left (hsup x hx) hα)
    (mul_le_mul_of_nonneg_left (hsup y hy) hβ)
  have hv : α • (z-x) + β • (z-y) = (α+β) • z - (α • x + β • y) := by
    rw [add_smul,smul_sub,smul_sub]
    abel
  rw [hsum,one_smul,show z-(α • x + β • y) = 0 by exact sub_self _] at hv
  have hc : α * ⟪h,z-x⟫_ℝ + β * ⟪h,z-y⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hv, inner_zero_right]
  have hz : (α+β)*f t z = f t z := by rw [hsum,one_mul]
  change f t z ≤ α*f t x + β*f t y
  linarith only [hm,hc,hz]

theorem loss_lipschitz {X : Set E} {G : ℝ} {a b t : ℕ} {f : ℕ → E → ℝ}
    (hf : admissible X G a b f) (ht : t ∈ Ico a b) {x u : E} (hx : x∈X) (hu : u∈X) :
    |f t x - f t u| ≤ G * ‖x-u‖ := by
  have hub {z w : E} (hz : z∈X) (hw : w∈X) : f t z-f t w ≤ G*‖z-w‖ := by
    obtain ⟨g,hg,hs⟩ := hf t ht z hz
    exact (hs w hw).trans ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
  apply abs_le.mpr
  constructor
  · have hh := hub hu hx
    rw [norm_sub_rev] at hh
    linarith
  · exact hub hx hu

/-- Explicitly including convexity in the admissible-loss class gives the same class. -/
theorem admissible_iff_convex_and_support {X : Set E} {G : ℝ} {a b : ℕ} {f : ℕ → E → ℝ}
    (hX : Convex ℝ X) : admissible X G a b f ↔
      (∀ t ∈ Ico a b, ConvexOn ℝ X (f t)) ∧ admissible X G a b f :=
  ⟨fun hf ↦ ⟨fun _ ht ↦ convex_of_support hX hf ht, hf⟩, And.right⟩


/-- Every measurable feasible decision path has an integrable best-comparator score.
For a fixed loss sequence the hindsight minimizer is independent of the seed. -/
theorem best_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : Set E} (hX : IsCompact X) (hne : X.Nonempty) {G D : ℝ} (hG : 0≤G)
    (hdiam : ∀ x∈X, ∀ u∈X, ‖x-u‖≤D) {a b : ℕ} {f : ℕ → E → ℝ}
    (hf : admissible X G a b f) (p : ℕ → ℝ) (x : Ω → ℕ → E)
    (hm : ∀ t, Measurable (fun ω ↦ x ω t)) (hx : ∀ ω t, x ω t ∈ X) :
    Integrable (fun ω ↦ best X a b p f (x ω)) μ := by
  have hcont (t : ℕ) (ht : t ∈ Ico a b) : ContinuousOn (f t) X := by
    have hl : LipschitzOnWith ⟨G,hG⟩ (f t) X := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro w hw u hu
      simpa only [Real.dist_eq,dist_eq_norm,NNReal.coe_mk] using loss_lipschitz hf ht hw hu
    exact hl.continuousOn
  obtain ⟨u,hu,hmin⟩ := hX.exists_isMinOn hne
    (f := fun y ↦ ∑ t ∈ Ico a b, f t y) (continuousOn_finset_sum _ hcont)
  have hbest (ω : Ω) : best X a b p f (x ω) = regret a b p f (x ω) u := by
    have hmax (y : E) (hy : y ∈ X) : regret a b p f (x ω) y ≤ regret a b p f (x ω) u := by
      have hh := hmin hy
      change (∑ t ∈ Ico a b, f t u) ≤ ∑ t ∈ Ico a b, f t y at hh
      simp only [regret, sum_sub_distrib, add_le_add_iff_right, sub_le_sub_iff_left]
      exact hh
    apply le_antisymm (best_le hne hmax)
    apply le_csSup
    · exact ⟨_,by rintro _ ⟨y,hy,rfl⟩; exact hmax y hy⟩
    · exact ⟨u,hu,rfl⟩
  simp_rw [hbest]
  apply Integrable.add
  · apply integrable_finset_sum
    intro t ht
    have hm' : Measurable (fun ω ↦ f t (x ω t)) := by
      exact (continuousOn_iff_continuous_restrict.mp (hcont t ht)).measurable.comp
        ((hm t).subtype_mk (h := fun ω ↦ hx ω t))
    apply (integrable_const (G*D)).mono' (hm'.sub measurable_const).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).le.trans
      ((loss_lipschitz hf ht (hx ω t) hu).trans
        (mul_le_mul_of_nonneg_left (hdiam _ (hx ω t) _ hu) hG))
  · apply integrable_finset_sum
    intro t _
    apply Integrable.const_mul
    apply (integrable_const D).mono' (((hm (t+1)).sub (hm t)).norm.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa only [norm_norm] using hdiam _ (hx ω (t+1)) _ (hx ω t)

end CSC2421.SharpFreshGameLossClass
