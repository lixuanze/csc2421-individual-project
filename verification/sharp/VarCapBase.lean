import SharpNoticeBase

/-! The projected Appendix B learner with an announced gradient cap and an outgoing fee.
The account predictions, rates and normalized mixtures are shared with the unit-cap learner. -/
open Finset
open Classical
open scoped RealInnerProductSpace

namespace CSC2421.VarCapBase
noncomputable section

export SharpNoticeBase (Domain Index rate rate_pos probability points mix accountPoint
  accountPoint_past projected_account_interval account_step)

structure Schedule where
  cap : ℕ → ℝ
  fee : ℕ → ℝ

instance : CoeFun Schedule (fun _ ↦ ℕ → ℝ) := ⟨Schedule.fee⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (d : Domain E)

def eligible {T n : ℕ} (price : Schedule) (i : Index T n) (t : ℕ) : Prop :=
  rate i * (price.cap t + price (t+1)) ≤ 1/4096

def birth {T n : ℕ} (β : ℝ) (price : Schedule) (t : ℕ) : Index T n → ℝ
  | none => 0
  | some j => if t < T ∧ j.1.val = t ∧ eligible price (some j : Index T n) t then β else 0

def exits {T n : ℕ} (price : Schedule) (t : ℕ) (i : Index T n) : Bool :=
  match i with
  | none => false
  | some j => decide (t < T ∧ ¬ eligible price (some j : Index T n) (t+1))

def penalty {T n : ℕ} (price : Schedule) (g : ℕ → E) (t : ℕ) (i : Index T n) : ℝ :=
  64 * price (t+1) * (rate i * ‖g t‖ + if exits price t i then 1 else 0)

def update {T n : ℕ} (price : Schedule) (g : ℕ → E) (t : ℕ) (w : Index T n → ℝ)
    (i : Index T n) : ℝ :=
  let score := fun j ↦ ⟪g t,(points d g t j : E)⟫ + penalty price g t j
  w i * (1 + rate i * ((∑ j, probability w j * score j) - score i))

def transfer {T n : ℕ} (price : Schedule) (t : ℕ) (v : Index T n → ℝ) : Index T n → ℝ
  | none => v none + ∑ i, if exits price t i then v i else 0
  | some j => if exits price t (some j : Index T n) then 0 else v (some j)

def weights {T n : ℕ} (β : ℝ) (price : Schedule) (g : ℕ → E) : ℕ → Index T n → ℝ
  | 0 => fun i ↦ (if i.isNone then 1 else 0) + birth β price 0 i
  | t+1 => fun i ↦ transfer price t (update d price g t (weights β price g t)) i +
      birth β price (t+1) i

def decision (T n : ℕ) (β : ℝ) (price : Schedule) (g : ℕ → E) (t : ℕ) : E :=
  mix d g t (@weights _ _ _ d T n β price g t)


private theorem birth_eq {T n : ℕ} (β : ℝ) {p p' : Schedule} (t : ℕ)
    (hH : p.cap t=p'.cap t) (hp : p (t+1)=p' (t+1)) (i : Index T n) : birth β p t i = birth β p' t i := by
  cases i <;> simp [birth, eligible,hp,hH]

private theorem exits_eq {T n : ℕ} {p p' : Schedule} (t : ℕ)
    (hH : p.cap (t+1)=p'.cap (t+1)) (hp : p (t+2)=p' (t+2)) (i : Index T n) : exits p t i = exits p' t i := by
  cases i <;> simp [exits, eligible,hp,hH]

private theorem points_eq {T n : ℕ} (t : ℕ) {g g' : ℕ → E} (hg : ∀ k < t, g k = g' k)
    (i : Index T n) : points d g t i = points d g' t i := by
  cases i with
  | none => rfl
  | some j => exact accountPoint_past d _ _ _ hg

/-- Round t uses caps through t, fees through t+1, and gradients strictly before t. -/
theorem weights_notice {T n : ℕ} (β : ℝ) {p p' : Schedule} {g g' : ℕ → E} (t : ℕ)
    (hH : ∀ k ≤ t, p.cap k = p'.cap k)
    (hp : ∀ k ≤ t+1, p k = p' k) (hg : ∀ k < t, g k = g' k) :
    @weights _ _ _ d T n β p g t = weights d β p' g' t := by
  induction t with
  | zero =>
    funext i
    simp only [weights,birth_eq β 0 (hH 0 (by omega)) (hp 1 (by omega))]
  | succ t ih =>
    have hp₁ := hp (t+1) (by omega)
    have hp₂ := hp (t+2) (by omega)
    have hgv : g t=g' t := hg t (by omega)
    have hpt := points_eq d (T:=T) (n:=n) t (fun k hk ↦ hg k (by omega))
    have hvl : (penalty p g t : Index T n → ℝ) = penalty p' g' t := by
      funext i
      simp only [penalty,hp₁,hgv,exits_eq t (hH (t+1) (by omega)) hp₂]
    have hu (w : Index T n → ℝ) (i : Index T n) : update d p g t w i = update d p' g' t w i := by
      simp only [update,hpt,hvl,hgv]
    have hr (v : Index T n → ℝ) (i : Index T n) : transfer p t v i = transfer p' t v i := by
      cases i <;> simp only [transfer,exits_eq t (hH (t+1) (by omega)) hp₂]
    funext i
    simp only [weights,ih (fun k hk ↦ hH k (by omega)) (fun k hk ↦ hp k (by omega)) (fun k hk ↦ hg k (by omega)),
      birth_eq β (t+1) (hH (t+1) (by omega)) hp₂, funext (hu _), hr]

/-- An adversarial change in any later fee or gradient cannot change this prediction. -/
theorem decision_notice (T n : ℕ) (β : ℝ) {p p' : Schedule} {g g' : ℕ → E} (t : ℕ)
    (hH : ∀ k ≤ t, p.cap k = p'.cap k)
    (hp : ∀ k ≤ t+1, p k = p' k) (hg : ∀ k < t, g k = g' k) :
    decision d T n β p g t = decision d T n β p' g' t := by
  simp only [decision,weights_notice d β t hH hp hg,mix,points_eq d t hg]

end
end CSC2421.VarCapBase
