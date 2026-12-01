import SharpNoticeUncap
import SharpRescale

/-! Rescaling the one-round price-notice learner to physical units. The rescaling preserves
the fee prefix through the next edge, the feedback prefix strictly before the decision,
and the first-order bound using the observed gradients at the actions actually played. -/

namespace CSC2421.SharpNoticeUnits

open Finset SharpNoticeUncap LocalMovement
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Policy (E : Type*) := (ℕ → ℝ) → (ℕ → E) → ℕ → E

/-- A nominal run uses prices in gradient units and decisions in diameter units. -/
def liftPolicy (d : SharpRescale.RawDomain E) (G : ℝ) (A : Policy E) : Policy E :=
  fun p h t ↦ d.diameter • A (SharpRescale.fees G p) (SharpRescale.gradients G h) t

/-- A change of units preserves the precise one-round notice constraint. -/
theorem lift_causal (d : SharpRescale.RawDomain E) (G : ℝ) (A : Policy E) (T : ℕ)
    (causal : ∀ p p' h h' t, t ≤ T → (∀ k ≤ t+1, p k = p' k) →
      (∀ k < t, h k = h' k) → A p h t = A p' h' t)
    {p p' : ℕ → ℝ} {h h' : ℕ → E} {t : ℕ} (ht : t ≤ T)
    (hp : ∀ k ≤ t+1, p k = p' k) (hh : ∀ k < t, h k = h' k) :
    liftPolicy d G A p h t = liftPolicy d G A p' h' t := by
  unfold liftPolicy
  congr 1
  apply causal _ _ _ _ _ ht
  · intro k hk; simp only [SharpRescale.fees, hp _ hk]
  · intro k hk; simp only [SharpRescale.gradients, hh _ hk]

/-- Feasibility of the prediction also transfers back to the original domain. -/
theorem lift_mem (d : SharpRescale.RawDomain E) {G : ℝ} (A : Policy E) (p : ℕ → ℝ)
    (h : ℕ → E) (t : ℕ)
    (hm : A (SharpRescale.fees G p) (SharpRescale.gradients G h) t ∈
      (SharpRescale.normalized d).X) :
    liftPolicy d G A p h t ∈ d.X := by
  obtain ⟨z,hz,he⟩ := hm
  simpa only [liftPolicy, ← he, smul_smul, mul_inv_cancel₀ d.diameter_pos.ne', one_smul] using hz

private theorem normalized_norm {G : ℝ} (hG : 0 < G) (h : ℕ → E) (t : ℕ) :
    ‖SharpRescale.gradients G h t‖ = ‖h t‖/G := by
  simp only [SharpRescale.gradients, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG),
    div_eq_inv_mul]

/-- The interval energy is quadratic in gradient units. -/
theorem variation_scale {G : ℝ} (hG : 0 < G) (p : ℕ → ℝ) (h : ℕ → E) (a b : ℕ) :
    variation (SharpRescale.fees G p) (SharpRescale.gradients G h) a b =
      variation p h a b / G^2 := by
  unfold variation
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro s _
  rw [normalized_norm hG]
  simp only [SharpRescale.fees]
  field_simp
  ring

theorem localMax_scale {G : ℝ} (hG : 0 < G) (p : ℕ → ℝ) (a b : ℕ) :
    localMax (SharpRescale.fees G p) a b = localMax p a b / G := by
  apply le_antisymm
  · apply localMax_le _ (div_nonneg (localMax_nonneg _ _ _) hG.le)
    intro s hs
    exact div_le_div_of_nonneg_right (le_localMax p hs) hG.le
  · rw [div_le_iff₀ hG]
    apply localMax_le _ (mul_nonneg (localMax_nonneg _ _ _) hG.le)
    intro s hs
    exact (div_le_iff₀ hG).mp (le_localMax (SharpRescale.fees G p) hs)

theorem regret_scale (d : SharpRescale.RawDomain E) {G : ℝ} (hG : 0 < G)
    (p : ℕ → ℝ) (f : ℕ → E → ℝ) (y : ℕ → E) (u : E) (a b : ℕ) :
    regret f p (fun t ↦ d.diameter • y t) u a b =
      (d.diameter*G) * regret (SharpRescale.losses d G f) (SharpRescale.fees G p) y
        (d.diameter⁻¹ • u) a b := by
  simp only [regret, movement, SharpRescale.losses, SharpRescale.fees, smul_smul,
    mul_inv_cancel₀ d.diameter_pos.ne', one_smul, mul_add, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro t _
    field_simp [d.diameter_pos.ne',hG.ne']
  · apply sum_congr rfl
    intro t _
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos d.diameter_pos]
    field_simp [hG.ne']
    ring

/-- Original-unit interval theorem from the same normalized learner. The distribution of
losses, and the dimension of the decision space, do not enter the constant. -/
theorem original_units (d : SharpRescale.RawDomain E) {G : ℝ} (hG : 0 < G)
    (A : Policy E) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) (h : ℕ → E) (T : ℕ)
    (hh : ∀ t ≤ T, ‖h t‖ ≤ G) (f : ℕ → E → ℝ) (u : E) (hu : u ∈ d.X)
    (hs : ∀ t ≤ T, f t (liftPolicy d G A p h t)-f t u ≤ ⟪h t, liftPolicy d G A p h t-u⟫)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T) (C L : ℝ)
    (normalized : ∀ (q : ℕ → ℝ) (v : ℕ → E) (loss : ℕ → E → ℝ) (w : E),
      (∀ t, 0 ≤ q t) → (∀ t ≤ T, ‖v t‖ ≤ 1) → w ∈ (SharpRescale.normalized d).X →
      (∀ t ≤ T, loss t (A q v t)-loss t w ≤ ⟪v t, A q v t-w⟫) →
      ∀ i j, i ≤ j → j ≤ T → regret loss q (A q v) w i j ≤
        C*(L^2*(1+localMax q i j)+L*Real.sqrt (variation q v i j))) :
    regret f p (liftPolicy d G A p h) u a b ≤
      C*d.diameter*(L^2*(G+localMax p a b)+L*Real.sqrt (variation p h a b)) := by
  let y := A (SharpRescale.fees G p) (SharpRescale.gradients G h)
  have hdg := mul_pos d.diameter_pos hG
  have hn (t : ℕ) (ht : t ≤ T) : ‖SharpRescale.gradients G h t‖ ≤ 1 := by
    rw [normalized_norm hG, div_le_one hG]; exact hh t ht
  have supporting (t : ℕ) (ht : t ≤ T) :
      SharpRescale.losses d G f t (y t) - SharpRescale.losses d G f t (d.diameter⁻¹ • u) ≤
        ⟪SharpRescale.gradients G h t,y t-d.diameter⁻¹ • u⟫ := by
    simp only [SharpRescale.losses, smul_smul, mul_inv_cancel₀ d.diameter_pos.ne', one_smul,
      ← sub_div, div_le_iff₀ hdg]
    have he : ⟪h t,d.diameter • y t-u⟫ =
        ⟪SharpRescale.gradients G h t,y t-d.diameter⁻¹ • u⟫*(d.diameter*G) := by
      simp only [SharpRescale.gradients,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
      field_simp [d.diameter_pos.ne',hG.ne']
      ring
    exact (hs t ht).trans_eq he
  have n := normalized (SharpRescale.fees G p) (SharpRescale.gradients G h) (SharpRescale.losses d G f) (d.diameter⁻¹ • u) (fun t ↦ div_nonneg (hp t) hG.le) hn
    ⟨u,hu,rfl⟩ supporting a b hab hb
  rw [variation_scale hG, localMax_scale hG, Real.sqrt_div (by
    exact sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg (hp i) (norm_nonneg _))),
    Real.sqrt_sq hG.le] at n
  change regret f p (fun t ↦ d.diameter • y t) u a b ≤ _
  rw [regret_scale d hG]
  exact (mul_le_mul_of_nonneg_left n hdg.le).trans_eq (by field_simp [hG.ne']; ring)

end
end CSC2421.SharpNoticeUnits
