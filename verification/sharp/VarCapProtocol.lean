import VarCapBase

/-! Finite announced caps and fees for Lemma B.1. Rounds are numbered from zero:
the move out of round `t` costs `p (t+1)`, including the last move.
After the final announcement the public cap is one, the public fee is zero and
the dummy gradient is zero. These conventions require no information about later inputs. -/

namespace CSC2421.VarCapProtocol

open VarCapBase
noncomputable section

def cap (N : ℕ) (H : ℕ → ℝ) (t : ℕ) : ℝ := if t < N then H t else 1

def fee (N : ℕ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => if t < N then p (t+1) else 0

def schedule (N : ℕ) (H p : ℕ → ℝ) : Schedule := ⟨cap N H, fee N p⟩

def gradient {E : Type*} [Zero E] (N : ℕ) (g : ℕ → E) (t : ℕ) : E :=
  if t < N then g t else 0

@[simp] theorem cap_eq {N t : ℕ} (H : ℕ → ℝ) (ht : t < N) :
    (schedule N H p).cap t = H t := if_pos ht

@[simp] theorem fee_succ_eq {N t : ℕ} (p : ℕ → ℝ) (ht : t < N) :
    schedule N H p (t+1) = p (t+1) := if_pos ht

@[simp] theorem gradient_eq {E : Type*} [Zero E] {N t : ℕ} (g : ℕ → E) (ht : t < N) :
    gradient N g t = g t := if_pos ht

theorem cap_lower {N : ℕ} {H p : ℕ → ℝ} (h : ∀ t < N, 1 ≤ H t) (t : ℕ) :
    1 ≤ (schedule N H p).cap t := by
  dsimp [schedule, cap]
  split <;> first | exact h t ‹_› | exact le_rfl

theorem cap_upper {N T : ℕ} {H p : ℕ → ℝ} (hT : 1 ≤ T)
    (h : ∀ t < N, H t ≤ (T:ℝ)) (t : ℕ) : (schedule N H p).cap t ≤ (T:ℝ) := by
  dsimp [schedule, cap]
  split <;> first | exact h t ‹_› | exact_mod_cast hT

theorem fee_nonneg {N : ℕ} {H p : ℕ → ℝ} (h : ∀ t < N, 0 ≤ p (t+1)) (s : ℕ) :
    0 ≤ schedule N H p s := by
  cases s with
  | zero => exact le_rfl
  | succ t =>
    change 0 ≤ if t < N then p (t+1) else 0
    split <;> first | exact h t ‹_› | exact le_rfl

theorem fee_upper {N T : ℕ} {H p : ℕ → ℝ} (h : ∀ t < N, p (t+1) ≤ 2*(T:ℝ)) (s : ℕ) :
    schedule N H p s ≤ 2*(T:ℝ) := by
  cases s with
  | zero => change 0 ≤ 2*(T:ℝ); positivity
  | succ t =>
    change (if t < N then p (t+1) else 0) ≤ 2*(T:ℝ)
    split <;> first | exact h t ‹_› | positivity

theorem gradient_le {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} {H p : ℕ → ℝ} {g : ℕ → E}
    (h : ∀ t < N, ‖g t‖ ≤ H t) (t : ℕ) : ‖gradient N g t‖ ≤ (schedule N H p).cap t := by
  by_cases ht : t < N
  · simpa [ht] using h t ht
  · simp [gradient, schedule, cap, ht]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The learner at a given rate grid and birth weight, run for at most the given prefix. -/
def run (d : Domain E) (N n : ℕ) (β : ℝ) (H p : ℕ → ℝ) (g : ℕ → E) : ℕ → E :=
  decision d N n β (schedule N H p) (gradient N g)

/-- Even the terminal action needs only the announcements actually made and the observed gradients. -/
theorem run_notice (d : Domain E) (N n : ℕ) (β : ℝ) (t : ℕ)
    {H H' p p' : ℕ → ℝ} {g g' : ℕ → E}
    (hH : ∀ k < N, k ≤ t → H k = H' k) (hp : ∀ k < N, k ≤ t → p (k+1) = p' (k+1))
    (hg : ∀ k < N, k < t → g k = g' k) :
    run d N n β H p g t = run d N n β H' p' g' t := by
  apply decision_notice
  · intro k hk
    by_cases h : k < N
    · simpa [h] using hH k h hk
    · simp [schedule, cap, h]
  · intro s hs
    cases s with
    | zero => rfl
    | succ k =>
      by_cases h : k < N
      · simpa [h] using hp k h (by omega)
      · change (if k < N then p (k+1) else 0) = (if k < N then p' (k+1) else 0)
        simp [h]
  · intro k hk
    by_cases h : k < N
    · simpa [h] using hg k h hk
    · simp [gradient, h]

private theorem terminal_gate (n : ℕ) (H p : ℕ → ℝ) {N : ℕ} (i : Index N n) :
    eligible (schedule N H p) i N := by
  change rate i * ((if N < N then H N else 1) + (if N < N then p (N+1) else 0)) ≤ _
  simp only [lt_self_iff_false, if_false, add_zero, mul_one]
  unfold SharpNoticeBase.rate
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

/-- The terminal allocation is the updated mixture, with no retirement or new account.
The fee on the move into this allocation is still the actual last outgoing fee. -/
theorem terminal_update (d : Domain E) (s n : ℕ) (β : ℝ) (H p : ℕ → ℝ) (g : ℕ → E) :
    let N := s+1
    let μ := schedule N H p
    let h := gradient N g
    run d N n β H p g N =
      mix d h N (update d μ h s (@weights _ _ _ d N n β μ h s)) := by
  classical
  intro N μ h
  let w : Index N n → ℝ := weights d β μ h s
  have noExit (i : Index N n) : exits μ s i = false := by
    cases i with
    | none => rfl
    | some j =>
      have he := terminal_gate n H p (some j : Index N n)
      change decide (s < N ∧ ¬ eligible μ (some j : Index N n) N) = false
      simp [show eligible μ (some j : Index N n) N from he]
  have noBirth (i : Index N n) : birth β μ N i = 0 := by cases i <;> simp [birth]
  have step : @weights _ _ _ d N n β μ h N = update d μ h s w := by
    funext i
    change transfer μ s (update d μ h s w) i + birth β μ N i = _
    rw [noBirth, add_zero]
    cases i with
    | none => simp [transfer, noExit]
    | some j => simp [transfer, noExit]
  change mix d h N (@weights _ _ _ d N n β μ h N) = _
  rw [step]

end
end CSC2421.VarCapProtocol
