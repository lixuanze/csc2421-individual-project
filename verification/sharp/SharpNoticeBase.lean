import SharpLearner
import Mathlib.Tactic.Positivity

/-! The projected accounts and fee-dependent retirements in the auxiliary learner of Appendix B.
The outgoing fee indexed by `t+1` is known before the prediction at round `t`. -/

open Finset
open Classical
open scoped RealInnerProductSpace

namespace CSC2421.SharpNoticeBase
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Domain := SharpLearner.Domain
variable (d : Domain E)

private theorem proj_exists (z : E) : ∃ v ∈ d.X, ‖z-v‖ = ⨅ u : d.X, ‖z-u‖ :=
  exists_norm_eq_iInf_of_complete_convex ⟨d.start, d.start_mem⟩ d.compact.isComplete d.convex z

def project (z : E) : d.X := ⟨(proj_exists d z).choose,(proj_exists d z).choose_spec.1⟩

theorem projection_potential (z : E) {u : E} (hu : u ∈ d.X) :
    ‖(project d z : E)-u‖ ^ 2 ≤ ‖z-u‖ ^ 2 := by
  let y : E := project d z
  have hh : ‖z-y‖ = ⨅ v : d.X, ‖z-v‖ := (proj_exists d z).choose_spec.2
  have h := (norm_eq_iInf_iff_real_inner_le_zero d.convex (project d z).property).mp hh u hu
  have he : z-u=(z-y)-(u-y) := by abel
  rw [he, norm_sub_sq_real (z-y) (u-y), norm_sub_rev u y]
  change ‖y-u‖^2 ≤ _
  nlinarith only [h,sq_nonneg ‖z-y‖]

def accountPoint (s : ℕ) (η : ℝ) (g : ℕ → E) : ℕ → d.X
  | 0 => ⟨d.start,d.start_mem⟩
  | t+1 => if s ≤ t then project d (accountPoint s η g t - η • g t)
    else ⟨d.start,d.start_mem⟩

theorem accountPoint_past (s t : ℕ) (η : ℝ) {g g' : ℕ → E}
    (hp : ∀ k < t, g k = g' k) : accountPoint d s η g t = accountPoint d s η g' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [accountPoint, ih (fun k hk ↦ hp k (by omega)), hp t (by omega)]

theorem account_step (s t : ℕ) (hst : s ≤ t) {η : ℝ} (hη : 0 < η) (g : ℕ → E) {u : E}
    (hu : u ∈ d.X) :
    let y : E := accountPoint d s η g t
    let y' : E := accountPoint d s η g (t+1)
    ‖y'-y‖ ≤ η*‖g t‖ ∧
      2*η*⟪g t,y-u⟫ ≤ ‖y-u‖^2 - ‖y'-u‖^2 + η^2*‖g t‖^2 := by
  let y : E := accountPoint d s η g t
  let z := y - η • g t
  have he : ((accountPoint d s η g (t+1)) : E) = project d z := by
    simp [accountPoint, hst,z,y]
  have h1 := projection_potential d z (accountPoint d s η g t).property
  have h2 := projection_potential d z hu
  change ‖(project d z : E)-y‖^2 ≤ ‖z-y‖^2 at h1
  have hzy : z-y = -(η • g t) := by dsimp [z]; abel
  have hzu : z-u = (y-u)-η • g t := by dsimp [z]; abel
  rw [hzy, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη] at h1
  rw [hzu, norm_sub_sq_real (y-u) (η • g t), real_inner_smul_right, real_inner_comm (g t) (y-u),
    norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow] at h2
  dsimp only
  rw [he]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη.le (norm_nonneg _))).mp h1, by
    change 2*η*⟪g t,y-u⟫ ≤ _
    linarith only [h2]⟩

/-- The projected account born at the left endpoint has its usual Euclidean OGD regret. -/
theorem projected_account_interval (g : ℕ → E) {u : E} (hu : u ∈ d.X)
    {a b : ℕ} (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    2*η*(∑ t ∈ Ico a b, ⟪g t, (accountPoint d a η g t : E)-u⟫) ≤
      1 + η^2 * ∑ t ∈ Ico a b, ‖g t‖^2 := by
  let S := fun t ↦ ‖(accountPoint d a η g t:E)-u‖^2
  have h : 2*η*(∑ t ∈ Ico a b, ⟪g t,(accountPoint d a η g t:E)-u⟫) ≤
    S a - S b + η^2 * ∑ t ∈ Ico a b, ‖g t‖^2 := by
    induction hab with
    | refl => simp
    | @step b hab ih =>
      rw [sum_Ico_succ_top hab, sum_Ico_succ_top hab, mul_add, mul_add]
      have m := (account_step d a b hab hη g hu).2
      change _ ≤ S b-S (b+1)+_ at m
      linarith only [ih,m]
  have hd := d.diam _ (accountPoint d a η g a).property u hu
  have ha : S a ≤ 1 := by dsimp [S]; nlinarith only [hd,norm_nonneg ((accountPoint d a η g a:E)-u)]
  have hb : 0 ≤ S b := sq_nonneg _
  linarith only [ha,hb,h]

/-- The permanent seed is `none`. Each ordinary account has a birth round and rate index. -/
abbrev Index (T n : ℕ) := Option (Fin (T+1) × Fin (n+1))

def rate {T n : ℕ} (i : Index T n) : ℝ :=
  (1/4096 : ℝ) / (2:ℝ)^(match i with | none => n | some j => j.2.val)

theorem rate_pos {T n : ℕ} (i : Index T n) : 0 < rate i := by
  unfold rate
  positivity

def eligible {T n : ℕ} (price : ℕ → ℝ) (i : Index T n) (t : ℕ) : Prop :=
  rate i * (1 + price (t+1)) ≤ 1/4096

def birth {T n : ℕ} (β : ℝ) (price : ℕ → ℝ) (t : ℕ) : Index T n → ℝ
  | none => 0
  | some j => if j.1.val = t ∧ eligible price (some j : Index T n) t then β else 0

def exits {T n : ℕ} (price : ℕ → ℝ) (t : ℕ) (i : Index T n) : Bool :=
  match i with
  | none => false
  | some j => decide (t < T ∧ ¬ eligible price (some j : Index T n) (t+1))

def points {T n : ℕ} (g : ℕ → E) (t : ℕ) : Index T n → d.X
  | none => ⟨d.start,d.start_mem⟩
  | some j => accountPoint d j.1.val (rate (some j : Index T n)) g t

def probability {T n : ℕ} (w : Index T n → ℝ) (i : Index T n) : ℝ :=
  w i * rate i / ∑ j, w j * rate j

def mix {T n : ℕ} (g : ℕ → E) (t : ℕ) (w : Index T n → ℝ) : E :=
  ∑ i, probability w i • (points d g t i : E)

def penalty {T n : ℕ} (price : ℕ → ℝ) (g : ℕ → E) (t : ℕ) (i : Index T n) : ℝ :=
  64 * price (t+1) * (rate i * ‖g t‖ + if exits price t i then 1 else 0)

def update {T n : ℕ} (price : ℕ → ℝ) (g : ℕ → E) (t : ℕ) (w : Index T n → ℝ)
    (i : Index T n) : ℝ :=
  let score := fun j ↦ ⟪g t,(points d g t j : E)⟫ + penalty price g t j
  w i * (1 + rate i * ((∑ j, probability w j * score j) - score i))

def transfer {T n : ℕ} (price : ℕ → ℝ) (t : ℕ) (v : Index T n → ℝ) : Index T n → ℝ
  | none => v none + ∑ i, if exits price t i then v i else 0
  | some j => if exits price t (some j : Index T n) then 0 else v (some j)

def weights {T n : ℕ} (β : ℝ) (price : ℕ → ℝ) (g : ℕ → E) : ℕ → Index T n → ℝ
  | 0 => fun i ↦ (if i.isNone then 1 else 0) + birth β price 0 i
  | t+1 => fun i ↦ transfer price t (update d price g t (weights β price g t)) i +
      birth β price (t+1) i

def decision (T n : ℕ) (β : ℝ) (price : ℕ → ℝ) (g : ℕ → E) (t : ℕ) : E :=
  mix d g t (@weights _ _ _ d T n β price g t)


private theorem birth_eq {T n : ℕ} (β : ℝ) {p p' : ℕ → ℝ} (t : ℕ)
    (hp : p (t+1)=p' (t+1)) (i : Index T n) : birth β p t i = birth β p' t i := by
  cases i <;> simp [birth, eligible,hp]

private theorem exits_eq {T n : ℕ} {p p' : ℕ → ℝ} (t : ℕ)
    (hp : p (t+2)=p' (t+2)) (i : Index T n) : exits p t i = exits p' t i := by
  cases i <;> simp [exits, eligible,hp]

private theorem points_eq {T n : ℕ} (t : ℕ) {g g' : ℕ → E} (hg : ∀ k < t, g k = g' k)
    (i : Index T n) : points d g t i = points d g' t i := by
  cases i with
  | none => rfl
  | some j => exact accountPoint_past d _ _ _ hg

/-- The weights used at round t use fees through t+1 and gradients strictly before t. -/
theorem weights_notice {T n : ℕ} (β : ℝ) {p p' : ℕ → ℝ} {g g' : ℕ → E} (t : ℕ)
    (hp : ∀ k ≤ t+1, p k = p' k) (hg : ∀ k < t, g k = g' k) :
    @weights _ _ _ d T n β p g t = weights d β p' g' t := by
  induction t with
  | zero =>
    funext i
    simp only [weights,birth_eq β 0 (hp 1 (by omega))]
  | succ t ih =>
    have hp₁ := hp (t+1) (by omega)
    have hp₂ := hp (t+2) (by omega)
    have hgv : g t=g' t := hg t (by omega)
    have hpt := points_eq d (T:=T) (n:=n) t (fun k hk ↦ hg k (by omega))
    have hvl : (penalty p g t : Index T n → ℝ) = penalty p' g' t := by
      funext i
      simp only [penalty,hp₁,hgv,exits_eq t hp₂]
    have hu (w : Index T n → ℝ) (i : Index T n) : update d p g t w i = update d p' g' t w i := by
      simp only [update,hpt,hvl,hgv]
    have hr (v : Index T n → ℝ) (i : Index T n) : transfer p t v i = transfer p' t v i := by
      cases i <;> simp only [transfer,exits_eq t hp₂]
    funext i
    simp only [weights,ih (fun k hk ↦ hp k (by omega)) (fun k hk ↦ hg k (by omega)),
      birth_eq β (t+1) hp₂, funext (hu _), hr]

/-- An adversarial change in any later fee or gradient cannot change this prediction. -/
theorem decision_notice (T n : ℕ) (β : ℝ) {p p' : ℕ → ℝ} {g g' : ℕ → E} (t : ℕ)
    (hp : ∀ k ≤ t+1, p k = p' k) (hg : ∀ k < t, g k = g' k) :
    decision d T n β p g t = decision d T n β p' g' t := by
  simp only [decision,weights_notice d β t hp hg,mix,points_eq d t hg]

end
end CSC2421.SharpNoticeBase
