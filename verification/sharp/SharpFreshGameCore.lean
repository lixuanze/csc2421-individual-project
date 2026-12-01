import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! The fresh-start game on a Euclidean domain. Rounds are globally indexed in [a,b).
The learner's first action gets the empty local history. Losses are fixed before the
seed is sampled, and all supporting-gradient transcripts are scored. -/

namespace CSC2421.SharpFreshGameCore

open Finset MeasureTheory
open scoped InnerProductSpace
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

structure Policy (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E] (X : Set E) where
  play : (k : ℕ) → (Fin k → E) → Ω → E
  measurable : ∀ k h, Measurable (play k h)
  feasible : ∀ k h ω, play k h ω ∈ X

def path {X : Set E} (A : Policy Ω E X) (a : ℕ) (h : Ω → ℕ → E) (ω : Ω) (t : ℕ) : E :=
  A.play (t-a) (fun j ↦ h ω (a+j.val)) ω

def regret (a b : ℕ) (fee : ℕ → ℝ) (f : ℕ → E → ℝ) (x : ℕ → E) (u : E) : ℝ :=
  (∑ t ∈ Ico a b, (f t (x t) - f t u)) +
    ∑ t ∈ Ico a (b-1), fee (t+1) * ‖x (t+1)-x t‖

def best (X : Set E) (a b : ℕ) (fee : ℕ → ℝ) (f : ℕ → E → ℝ) (x : ℕ → E) : ℝ :=
  sSup ((fun u ↦ regret a b fee f x u) '' X)

def admissible (X : Set E) (G : ℝ) (a b : ℕ) (f : ℕ → E → ℝ) : Prop :=
  ∀ t ∈ Ico a b, ∀ x ∈ X, ∃ g : E, ‖g‖ ≤ G ∧
    ∀ u ∈ X, f t x - f t u ≤ ⟪g, x-u⟫_ℝ

def supports {X : Set E} (A : Policy Ω E X) (G : ℝ) (a b : ℕ)
    (f : ℕ → E → ℝ) (h : Ω → ℕ → E) : Prop :=
  ∀ ω t, t ∈ Ico a b → ‖h ω t‖ ≤ G ∧ ∀ u ∈ X,
    f t (path A a h ω t) - f t u ≤ ⟪h ω t, path A a h ω t-u⟫_ℝ

def achievable (X : Set E) (G : ℝ) (a b : ℕ) (fee : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ A : Policy Ω E X, ∀ f h, admissible X G a b f → supports A G a b f h →
    Integrable (fun ω ↦ best X a b fee f (path A a h ω)) μ →
    (∫ ω, best X a b fee f (path A a h ω) ∂μ) ≤ c

def value (X : Set E) (G : ℝ) (a b : ℕ) (fee : ℕ → ℝ) : ℝ :=
  sInf {c | achievable μ X G a b fee c}

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem best_le {X : Set E} (hne : X.Nonempty) {a b : ℕ} {p : ℕ → ℝ} {f : ℕ → E → ℝ}
    {x : ℕ → E} {c : ℝ} (hc : ∀ u ∈ X, regret a b p f x u ≤ c) : best X a b p f x ≤ c :=
  csSup_le (hne.image _) (by rintro y ⟨u, hu, rfl⟩; exact hc u hu)

private def holding {X : Set E} {x₀ : E} (hx : x₀ ∈ X) : Policy Ω E X :=
  ⟨fun _ _ _ ↦ x₀, fun _ _ ↦ measurable_const, fun _ _ _ ↦ hx⟩

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Holding a single action gives a finite uniform ceiling, hence a nonempty set of
achievable ceilings even when a window starts or ends inside a fee block. -/
theorem achievable_nonempty {X : Set E} {D G : ℝ} (hG : 0 ≤ G) {x₀ : E}
    (hx₀ : x₀ ∈ X) (hdiam : ∀ x ∈ X, ∀ u ∈ X, ‖x-u‖ ≤ D)
    (a b : ℕ) (p : ℕ → ℝ) : Set.Nonempty {c | achievable μ X G a b p c} := by
  let c : ℝ := ∑ _t ∈ Ico a b, G*D
  refine ⟨c, holding hx₀, ?_⟩
  intro f h _ hs hi
  have hb (ω : Ω) : best X a b p f (path (holding hx₀) a h ω) ≤ c := by
    apply best_le ⟨x₀,hx₀⟩
    intro u hu
    simp only [regret, path, holding, sub_self, norm_zero, mul_zero, sum_const_zero, add_zero]
    unfold c
    apply sum_le_sum
    intro t ht
    obtain ⟨hh,hsu⟩ := hs ω t ht
    exact (hsu u hu).trans ((real_inner_le_norm _ _).trans
      (mul_le_mul hh (hdiam x₀ hx₀ u hu) (norm_nonneg _) hG))
  simpa using integral_mono hi (integrable_const c) hb

end
end CSC2421.SharpFreshGameCore
