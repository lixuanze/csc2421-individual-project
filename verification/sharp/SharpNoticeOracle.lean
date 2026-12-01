import SharpNoticeUnits

/-! A deterministic causal policy can be run with feedback returned after each actual decision.
All windows and all fixed comparators use this same recursively constructed trajectory. -/

namespace CSC2421.SharpNoticeOracle
open SharpNoticeUnits
open scoped RealInnerProductSpace Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- Store the gradients already returned by the oracle, with zero as the unused initial fill. -/
def history (A : Policy E) (p : ℕ → ℝ) (X : Set E) (T : ℕ) (reply : ℕ → E → E) :
    ℕ → ℕ → E
  | 0 => fun _ ↦ 0
  | t+1 => fun i ↦
    let old := history A p X T reply t
    let x := A p old t
    if i = t then (if t ≤ T ∧ x ∈ X then reply t x else 0) else old i

def trace (A : Policy E) (p : ℕ → ℝ) (X : Set E) (T : ℕ) (reply : ℕ → E → E) (t : ℕ) : E :=
  history A p X T reply (t+1) t

private theorem past (A : Policy E) (p : ℕ → ℝ) (X : Set E) (T : ℕ) (reply : ℕ → E → E)
    {i t : ℕ} (hi : i < t) :
    history A p X T reply t i = trace A p X T reply i := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : i = t
    · subst i; rfl
    · simp only [history, if_neg h, ih (by omega)]

/-- The entire trace exists before an interval or comparator is selected. The oracle may depend
on the current action, including when the policy holds after an expensive fee. -/
theorem realization (A : Policy E) (p : ℕ → ℝ) (X : Set E) (T : ℕ) (G : ℝ) (hG : 0 ≤ G)
    (reply : ℕ → E → E) (bound : ∀ t ≤ T, ∀ x ∈ X, ‖reply t x‖ ≤ G)
    (causal : ∀ v w t, t ≤ T → (∀ k < t, v k = w k) → A p v t = A p w t)
    (feasible : ∀ v, (∀ s ≤ T, ‖v s‖ ≤ G) → ∀ t ≤ T, A p v t ∈ X) :
    let h := trace A p X T reply
    let x := A p h
    ∀ t ≤ T, x t ∈ X ∧ h t = reply t (x t) ∧ ‖h t‖ ≤ G := by
  intro h x
  have choose (t : ℕ) (ht : t ≤ T) :
      A p (history A p X T reply t) t = x t :=
    causal _ _ t ht (fun _ hk ↦ past A p X T reply hk)
  have observe (t : ℕ) (ht : t ≤ T) :
      h t = if t ≤ T ∧ x t ∈ X then reply t (x t) else 0 := by
    simp only [h,trace,history,if_pos rfl,choose t ht,if_true]
  have norm_bound (t : ℕ) (ht : t ≤ T) : ‖h t‖ ≤ G := by
    rw [observe t ht]
    split
    next hxt => exact bound _ ht _ hxt.2
    next => simpa only [norm_zero] using hG
  intro t ht
  have hx := feasible h norm_bound t ht
  exact ⟨hx, (observe t ht).trans (if_pos ⟨ht,hx⟩), norm_bound t ht⟩

end
end CSC2421.SharpNoticeOracle
