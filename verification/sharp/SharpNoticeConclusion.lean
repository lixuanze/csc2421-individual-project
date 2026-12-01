import SharpNoticePolicy
import SharpNoticeBaseTune

/-! Express the bound on the physical fee and gradient scales, using the natural logarithm
of twice the number of rounds. -/
namespace CSC2421.SharpNoticeConclusion

open Finset SharpNoticePolicy SharpNoticeUnits SharpNoticeUncap SharpNoticeBaseTune
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single universal coefficient absorbs the grid and the finite-horizon clipping bound. -/
def coefficient (C : ℝ) : ℝ := 96*C*(150/Real.log 2)^2

/-- A policy on original fee and gradient histories. The same policy is scored on each window. -/
def original (d : SharpRescale.RawDomain E) (G : ℝ) (T : ℕ) (A : Policy E) : Policy E :=
  liftPolicy d G (played T A)

theorem notice (d : SharpRescale.RawDomain E) (G : ℝ) {T : ℕ} {C : ℝ} {A : Policy E}
    (out : Outgoing (SharpRescale.normalized d) T (budget T) C A)
    {p p' : ℕ → ℝ} {h h' : ℕ → E} {t : ℕ} (ht : t ≤ T)
    (hp : ∀ s ≤ t+1, p s = p' s) (hh : ∀ s < t, h s = h' s) :
    original d G T A p h t = original d G T A p' h' t :=
  lift_causal d G _ T (fun _ _ _ _ _ ↦ played_notice out) ht hp hh

theorem feasible (d : SharpRescale.RawDomain E) {G : ℝ} (hG : 0 < G) {T : ℕ} {C : ℝ}
    {A : Policy E} (out : Outgoing (SharpRescale.normalized d) T (budget T) C A)
    {p : ℕ → ℝ} (hp : ∀ s, 0 ≤ p s) {h : ℕ → E} (hh : ∀ t ≤ T, ‖h t‖ ≤ G)
    {t : ℕ} (ht : t ≤ T) : original d G T A p h t ∈ d.X := by
  apply lift_mem
  apply played_mem out (fun s ↦ div_nonneg (hp s) hG.le) _ ht
  intro k hk
  simp only [SharpRescale.gradients, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG),
    inv_mul_eq_div, div_le_one hG]
  exact hh _ hk

theorem interval (d : SharpRescale.RawDomain E) {G : ℝ} (hG : 0 < G) {T : ℕ} {C : ℝ}
    (hC : 1 ≤ C) {A : Policy E} (out : Outgoing (SharpRescale.normalized d) T (budget T) C A)
    (p : ℕ → ℝ) (hp : ∀ s, 0 ≤ p s) (h : ℕ → E) (hh : ∀ t ≤ T, ‖h t‖ ≤ G)
    (f : ℕ → E → ℝ) (u : E) (hu : u ∈ d.X)
    (hs : ∀ t ≤ T, f t (original d G T A p h t)-f t u ≤ ⟪h t,original d G T A p h t-u⟫)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T) :
    let l := Real.log (2*((T:ℝ)+1))
    regret f p (original d G T A p h) u a b ≤ coefficient C*d.diameter *
      ((G+LocalMovement.localMax p a b)*l^2+Real.sqrt (variation p h a b)*l) := by
  intro l
  have estimate := original_units d hG (played T A) p hp h T hh f u hu hs hab hb
    (96*C) (budget T) (fun q v loss w pq hv hw sup i j ij jt ↦
      normalized out hC (budget_levels T) q v loss w pq hv hw sup ij jt)
  let k : ℝ := 150/Real.log 2
  have hk : 1 ≤ k := by
    have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
    apply (le_div_iff₀ h₂).mpr
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hl : 0 ≤ l := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
  have hbudget : budget T ≤ k*l := budget_log T
  have hk2 : k ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
  let U := G+LocalMovement.localMax p a b
  let S := Real.sqrt (variation p h a b)
  have hU : 0 ≤ U := add_nonneg hG.le (LocalMovement.localMax_nonneg _ _ _)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hbpos : 0 ≤ budget T := zero_le_one.trans (budget_one T)
  have h1 : (budget T)^2*U ≤ (k*l)^2*U :=
    mul_le_mul_of_nonneg_right (by gcongr) hU
  have h2 := mul_le_mul_of_nonneg_right hbudget hS
  have h3 := mul_le_mul_of_nonneg_right hk2 (mul_nonneg hS hl)
  have both : (budget T)^2*U + budget T*S ≤ k^2*(U*l^2+S*l) := by
    nlinarith only [h1,h2,h3]
  change _ ≤ 96*C*d.diameter*((budget T)^2*U+budget T*S) at estimate
  refine estimate.trans ((mul_le_mul_of_nonneg_left both
    (mul_nonneg (by linarith) d.diameter_pos.le)).trans_eq ?_)
  unfold coefficient
  change _ = 96*C*k^2*d.diameter*(U*l^2+S*l)
  ring

end
end CSC2421.SharpNoticeConclusion
