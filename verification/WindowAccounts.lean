import OutgoingMovement
import OutgoingTuning

/-!
# Fixed interval accounts for a known outgoing movement price schedule

There is one copy per start, end, rate, and endpoint action, plus two permanent
seeds. A finite account is born only if its rate is eligible throughout its window.
-/

namespace MovementRegret.WindowAccounts

open Finset OutgoingMovement OutgoingTuning

noncomputable section

abbrev Window (T n : ℕ) := Fin (T + 1) × Fin (T + 1) × Fin (n + 1) × Bool

abbrev Account (T n : ℕ) := Bool ⊕ Window T n

def gridRate (H : ℝ) (j : ℕ) : ℝ := ((1 / 4096 : ℝ) / H) / (2 : ℝ) ^ j

def sign (b : Bool) : ℝ := if b then 1 else -1

private def start {T n : ℕ} (w : Window T n) : ℕ := w.1

private def finish {T n : ℕ} (w : Window T n) : ℕ := w.2.1

private def index {T n : ℕ} (w : Window T n) : ℕ := w.2.2.1

private def side {T n : ℕ} (w : Window T n) : Bool := w.2.2.2

def eligible {T n : ℕ} (H : ℝ) (μ : ℕ → ℝ) (w : Window T n) : Prop :=
  start w ≤ finish w ∧
    ∀ t ∈ Icc (start w) (finish w), gridRate H (index w) * (H + μ (t + 1)) ≤ 1 / 4096

def active (T n : ℕ) (H : ℝ) (μ : ℕ → ℝ) (t : ℕ) : Finset (Account T n) := by
  classical
  exact univ.filter (fun i ↦ match i with
    | .inl _ => True
    | .inr w => eligible H μ w ∧ t ∈ Icc (start w) (finish w))

def schedule (T n : ℕ) (H β : ℝ) (μ : ℕ → ℝ) : AccountSchedule (Account T n) := by
  classical
  exact
    { rate := fun i ↦ match i with | .inl _ => gridRate H n | .inr w => gridRate H (index w)
      sign := fun i ↦ match i with | .inl b => sign b | .inr w => sign (side w)
      initial := fun i ↦ match i with | .inl _ => 1 / 2 | .inr _ => 0
      birth := fun t i ↦ match i with
        | .inl _ => 0
        | .inr w => if t = start w ∧ eligible H μ w then β else 0
      retired := fun t ↦ univ.filter (fun i ↦ match i with
        | .inl _ => False
        | .inr w => t = finish w)
      seed := fun i ↦ match i with | .inl b => .inl b | .inr w => .inl (side w) }

variable {T n : ℕ} {H β : ℝ} {μ : ℕ → ℝ}

theorem gridRate_pos (hH : 0 < H) (j : ℕ) : 0 < gridRate H j := by
  unfold gridRate
  positivity

theorem gridRate_anti (hH : 0 < H) : Antitone (gridRate H) := by
  intro i j hij
  unfold gridRate
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) hij

@[simp] theorem seed_active (t : ℕ) (b : Bool) :
    (Sum.inl b : Account T n) ∈ active T n H μ t := by
  classical
  simp [active]

@[simp] theorem in_active_iff {t : ℕ} {w : Window T n} :
    Sum.inr w ∈ active T n H μ t ↔ eligible H μ w ∧ t ∈ Icc (start w) (finish w) := by
  classical
  simp [active]

@[simp] theorem seed_survives (t : ℕ) (b : Bool) :
    (Sum.inl b : Account T n) ∉ (schedule T n H β μ).retired t := by
  classical
  simp [schedule]

@[simp] theorem retired_iff {t : ℕ} {w : Window T n} :
    Sum.inr w ∈ (schedule T n H β μ).retired t ↔ t = finish w := by
  classical
  simp [schedule]

theorem rate_bounds (hH : 0 < H) (i : Account T n) :
    gridRate H n ≤ (schedule T n H β μ).rate i ∧
      (schedule T n H β μ).rate i ≤ gridRate H 0 := by
  cases i with
  | inl b =>
    change gridRate H n ≤ gridRate H n ∧ gridRate H n ≤ gridRate H 0
    exact ⟨le_rfl, gridRate_anti hH (Nat.zero_le _)⟩
  | inr w =>
    change gridRate H n ≤ gridRate H (index w) ∧ gridRate H (index w) ≤ gridRate H 0
    exact ⟨gridRate_anti hH (Nat.le_of_lt_succ w.2.2.1.isLt),
      gridRate_anti hH (Nat.zero_le _)⟩

theorem sign_abs (i : Account T n) : |(schedule T n H β μ).sign i| = 1 := by
  cases i with
  | inl b => cases b <;> simp [schedule, sign]
  | inr w => cases he : side w <;> simp [schedule, sign, he]

theorem initial_nonneg (i : Account T n) : 0 ≤ (schedule T n H β μ).initial i := by
  cases i <;> norm_num [schedule]

theorem initial_off_active {i : Account T n} (hi : i ∉ active T n H μ 0) :
    (schedule T n H β μ).initial i = 0 := by
  cases i with
  | inl b => exact (hi (seed_active 0 b)).elim
  | inr w => rfl

theorem birth_bounds (hβ : 0 ≤ β) (t : ℕ) (i : Account T n) :
    0 ≤ (schedule T n H β μ).birth t i ∧ (schedule T n H β μ).birth t i ≤ β := by
  classical
  cases i with
  | inl b => exact ⟨le_rfl, hβ⟩
  | inr w =>
    simp only [schedule]
    split_ifs <;> constructor <;> first | exact le_rfl | exact hβ

theorem birth_off_active {t : ℕ} {i : Account T n} (hi : i ∉ active T n H μ t) :
    (schedule T n H β μ).birth t i = 0 := by
  classical
  cases i with
  | inl b => rfl
  | inr w =>
    simp only [schedule]
    split_ifs with h
    · exfalso
      apply hi
      exact in_active_iff.mpr ⟨h.2, mem_Icc.mpr ⟨h.1.ge, h.1.le.trans h.2.1⟩⟩
    · rfl

theorem active_rate_gate
    (hSeed : ∀ t, gridRate H n * (H + μ (t + 1)) ≤ 1 / 4096)
    {t : ℕ} {i : Account T n} (hi : i ∈ active T n H μ t) :
    (schedule T n H β μ).rate i * (H + μ (t + 1)) ≤ 1 / 4096 := by
  cases i with
  | inl b => exact hSeed t
  | inr w =>
    obtain ⟨he, ht⟩ := in_active_iff.mp hi
    exact he.2 t ht

theorem active_stays {t : ℕ} {i : Account T n}
    (hi : i ∈ active T n H μ t) (hSurvives : i ∉ (schedule T n H β μ).retired t) :
    i ∈ active T n H μ (t + 1) := by
  cases i with
  | inl b => exact seed_active _ b
  | inr w =>
    obtain ⟨he, ht⟩ := in_active_iff.mp hi
    have hNe := mt retired_iff.mpr hSurvives
    have ht' := mem_Icc.mp ht
    exact in_active_iff.mpr ⟨he, mem_Icc.mpr (by omega)⟩

theorem destination_survives (t : ℕ) (i : Account T n) :
    (schedule T n H β μ).seed i ∉ (schedule T n H β μ).retired t := by
  cases i with
  | inl b => exact seed_survives t b
  | inr w => exact seed_survives t (side w)

theorem destination_active (t : ℕ) (i : Account T n) :
    (schedule T n H β μ).seed i ∈ active T n H μ t := by
  cases i with
  | inl b => exact seed_active t b
  | inr w => exact seed_active t (side w)

theorem destination_rate (hH : 0 < H) (i : Account T n) :
    (schedule T n H β μ).rate ((schedule T n H β μ).seed i) ≤
      (schedule T n H β μ).rate i := by
  cases i with
  | inl b => exact le_rfl
  | inr w => exact (rate_bounds hH (Sum.inr w)).1

theorem total_initial : (∑ i, (schedule T n H β μ).initial i) = 1 := by
  classical
  rw [Fintype.sum_sum_type]
  norm_num [schedule, Fintype.sum_bool]

theorem birth_mass_le (hβ : 0 ≤ β) (t : ℕ) :
    (∑ i, (schedule T n H β μ).birth t i) ≤ (Fintype.card (Account T n) : ℝ) * β := by
  calc
    _ ≤ ∑ _i : Account T n, β := sum_le_sum (fun i _ ↦ (birth_bounds hβ t i).2)
    _ = _ := by simp

theorem rate_weighted_birth_le (hβ : 0 ≤ β) (hH : 0 < H) (t : ℕ) :
    (∑ i, (schedule T n H β μ).birth t i * (schedule T n H β μ).rate i) ≤
      (Fintype.card (Account T n) : ℝ) * β * gridRate H 0 := by
  calc
    _ ≤ ∑ i : Account T n, (schedule T n H β μ).birth t i * gridRate H 0 := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (rate_bounds hH i).2 (birth_bounds hβ t i).1
    _ = (∑ i : Account T n, (schedule T n H β μ).birth t i) * gridRate H 0 := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (birth_mass_le hβ t) (gridRate_pos hH 0).le

theorem admissible (hH : 0 < H) (hβ : 0 ≤ β) (hPrice : ∀ t, 0 ≤ μ (t + 1))
    (hSeed : ∀ t, gridRate H n * (H + μ (t + 1)) ≤ 1 / 4096) :
    Admissible (schedule T n H β μ) μ H (active T n H μ) (.inl false) where
  rate_pos i := (gridRate_pos hH n).trans_le (rate_bounds hH i).1
  sign_bound i := (sign_abs i).le
  initial_nonneg := initial_nonneg
  initial_support _ hi := initial_off_active hi
  birth_nonneg t i := (birth_bounds hβ t i).1
  birth_support _ _ hi := birth_off_active hi
  anchor_initial := by norm_num [schedule]
  anchor_survives t := seed_survives t false
  survive_active _ _ := active_stays
  seed_survives t i _ := destination_survives t i
  seed_active t i _ := destination_active (t + 1) i
  seed_rate _ i _ := destination_rate hH i
  eligible _ _ := active_rate_gate hSeed
  price_nonneg := hPrice
  score_bound_nonneg := hH.le

theorem before_birth_normalizer (hH : 0 < H) (hβ : 0 ≤ β)
    (hPrice : ∀ t, 0 ≤ μ (t + 1)) (hSeed : ∀ t, gridRate H n *
      (H + μ (t + 1)) ≤ 1 / 4096) (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H) (t : ℕ) :
    let C := schedule T n H β μ
    gridRate H n ≤ ∑ i, C.transfer t (C.update g μ t (C.weight g μ t)) i * C.rate i := by
  let C := schedule T n H β μ
  have A : Admissible C μ H (active T n H μ) (.inl false) :=
    admissible hH hβ hPrice hSeed
  let w := C.weight g μ t
  let middle := C.transfer t (C.update g μ t w)
  have hS := A.weight_state g hg t
  have hup := A.update_nonneg hS (hg t)
  have hnonneg (i : Account T n) : 0 ≤ middle i := by
    unfold middle AccountSchedule.transfer
    split
    · exact le_rfl
    · exact add_nonneg (hup i) (sum_nonneg (fun j _ ↦ hup j))
  have htotal : 1 ≤ ∑ i, middle i := by
    unfold middle
    rw [C.total_transfer t _ (fun j hj ↦ A.seed_survives t j hj),
      C.total_update g μ t w (A.normalizer_pos hS).ne']
    unfold w
    rw [C.total_weight g μ t (fun s _ ↦ (A.normalizer_pos (A.weight_state g hg s)).ne')
      (fun s _ i hi ↦ A.seed_survives s i hi)]
    change 1 ≤ (∑ i, (schedule T n H β μ).initial i) + _
    rw [total_initial]
    exact le_add_of_nonneg_right (sum_nonneg (fun s _ ↦
      sum_nonneg (fun i _ ↦ A.birth_nonneg s i)))
  change gridRate H n ≤ ∑ i, middle i * C.rate i
  calc
    _ = 1 * gridRate H n := (one_mul _).symm
    _ ≤ (∑ i, middle i) * gridRate H n :=
      mul_le_mul_of_nonneg_right htotal (gridRate_pos hH n).le
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (rate_bounds hH i).1 (hnonneg i)

/-- The concrete account for a sign and an eligible rate on a nonempty score interval. -/
def comparatorAccount {a b j : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hj : j ≤ n) (side : Bool) :
    Account T n := .inr (⟨a, by omega⟩, ⟨b, by omega⟩, ⟨j, by omega⟩, side)

theorem comparator_birth {a b j : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hj : j ≤ n)
    (side : Bool) (hab : a ≤ b)
    (hGate : ∀ t ∈ Icc a b, gridRate H j * (H + μ (t + 1)) ≤ 1 / 4096) :
    (schedule T n H β μ).birth a (comparatorAccount ha hb hj side) = β := by
  classical
  simp only [schedule, comparatorAccount]
  split_ifs with h
  · rfl
  · exact (h ⟨rfl, hab, hGate⟩).elim

theorem comparator_active {a b j t : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hj : j ≤ n)
    (side : Bool) (hab : a ≤ b)
    (hGate : ∀ t ∈ Icc a b, gridRate H j * (H + μ (t + 1)) ≤ 1 / 4096)
    (ht : t ∈ Icc a b) :
    comparatorAccount ha hb hj side ∈ active T n H μ t := by
  apply in_active_iff.mpr
  exact ⟨⟨hab, hGate⟩, ht⟩

theorem comparator_retired_iff {a b j : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hj : j ≤ n)
    (side : Bool) (t : ℕ) :
    comparatorAccount ha hb hj side ∈ (schedule T n H β μ).retired t ↔ t = b := by
  classical
  simp [comparatorAccount, retired_iff, finish]

theorem comparator_rate {a b j : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hj : j ≤ n)
    (side : Bool) :
    (schedule T n H β μ).rate (comparatorAccount ha hb hj side) = gridRate H j := rfl

theorem comparator_sign {a b j : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hj : j ≤ n)
    (bside : Bool) :
    (schedule T n H β μ).sign (comparatorAccount ha hb hj bside) = sign bside := rfl

end

end MovementRegret.WindowAccounts
