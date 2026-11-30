import GatedProdMovement
import OutgoingTuning

/-!
# Outgoing-price gated Prod

A score interval is `Finset.Ico a b`. Round `t` is scored with the price `μ (t + 1)`
on the update from the round-`t` prediction to the round-`(t + 1)` prediction.
-/

open Finset

namespace MovementRegret.OutgoingMovement

variable {ι : Type*} [Fintype ι]

/-- A fixed finite set of accounts. Inactive accounts have zero weight. -/
structure AccountSchedule (ι : Type*) where
  rate : ι → ℝ
  sign : ι → ℝ
  initial : ι → ℝ
  birth : ℕ → ι → ℝ
  retired : ℕ → Finset ι
  seed : ι → ι

/-- Static conditions on account lifetimes, rates, and retirement destinations. -/
structure Admissible [DecidableEq ι] (C : AccountSchedule ι) (μ : ℕ → ℝ) (H : ℝ)
    (active : ℕ → Finset ι) (anchor : ι) : Prop where
  rate_pos : ∀ i, 0 < C.rate i
  sign_bound : ∀ i, |C.sign i| ≤ 1
  initial_nonneg : ∀ i, 0 ≤ C.initial i
  initial_support : ∀ i, i ∉ active 0 → C.initial i = 0
  birth_nonneg : ∀ t i, 0 ≤ C.birth t i
  birth_support : ∀ t i, i ∉ active t → C.birth t i = 0
  anchor_initial : 0 < C.initial anchor
  anchor_survives : ∀ t, anchor ∉ C.retired t
  survive_active : ∀ t i, i ∈ active t → i ∉ C.retired t → i ∈ active (t + 1)
  seed_survives : ∀ t i, i ∈ C.retired t → C.seed i ∉ C.retired t
  seed_active : ∀ t i, i ∈ C.retired t → C.seed i ∈ active (t + 1)
  seed_rate : ∀ t i, i ∈ C.retired t → C.rate (C.seed i) ≤ C.rate i
  eligible : ∀ t i, i ∈ active t → C.rate i * (H + μ (t + 1)) ≤ 1 / 4096
  price_nonneg : ∀ t, 0 ≤ μ (t + 1)
  score_bound_nonneg : 0 ≤ H

namespace AccountSchedule

variable [DecidableEq ι] (C : AccountSchedule ι)

/-- Probability of a finite account, using rate-weighted masses. -/
noncomputable def probability (w : ι → ℝ) (i : ι) : ℝ :=
  w i * C.rate i / ∑ j, w j * C.rate j

/-- The action is the mean of the account signs. -/
noncomputable def prediction (w : ι → ℝ) : ℝ := ∑ i, C.probability w i * C.sign i

/-- The loss charges the own rate and any retirement at the outgoing edge. -/
noncomputable def penalty (g μ : ℕ → ℝ) (t : ℕ) (i : ι) : ℝ :=
  64 * μ (t + 1) * (C.rate i * |g t| + if i ∈ C.retired t then 1 else 0)

/-- The score and the outgoing movement surcharge. -/
noncomputable def loss (g μ : ℕ → ℝ) (t : ℕ) (i : ι) : ℝ :=
  g t * C.sign i + C.penalty g μ t i

/-- The average surcharge at the current probabilities. -/
noncomputable def averagePenalty (g μ : ℕ → ℝ) (t : ℕ) (w : ι → ℝ) : ℝ :=
  ∑ j, C.probability w j * C.penalty g μ t j

/-- The excess loss is the excess linear score plus the difference in surcharges. -/
theorem loss_gap (g μ : ℕ → ℝ) (t : ℕ) (w : ι → ℝ) (i : ι) :
    (∑ j, C.probability w j * C.loss g μ t j) - C.loss g μ t i =
      g t * (C.prediction w - C.sign i) + C.averagePenalty g μ t w - C.penalty g μ t i := by
  have h : (∑ j, C.probability w j * (g t * C.sign j)) =
      g t * (∑ j, C.probability w j * C.sign j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [loss, prediction, averagePenalty, mul_add, Finset.sum_add_distrib, h]
  ring

/-- Update the current weights before retirement and birth. -/
noncomputable def update (g μ : ℕ → ℝ) (t : ℕ) (w : ι → ℝ) (i : ι) : ℝ :=
  w i * (1 + C.rate i * ((∑ j, C.probability w j * C.loss g μ t j) - C.loss g μ t i))

/-- Retired weights go to the designated seeds. A seed must survive this transition. -/
noncomputable def transfer (t : ℕ) (w : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ C.retired t then 0 else w i + ∑ j ∈ (C.retired t).filter (fun j ↦ C.seed j = i), w j

/-- The deterministic account recursion uses `g t` only on the transition out of round `t`. -/
noncomputable def weight (g μ : ℕ → ℝ) : ℕ → ι → ℝ
  | 0 => fun i ↦ C.initial i + C.birth 0 i
  | t + 1 => fun i ↦ C.transfer t (C.update g μ t (weight g μ t)) i + C.birth (t + 1) i

/-- The weight after retirement and immediately before birth on this transition. -/
noncomputable def preBirthWeight (g μ : ℕ → ℝ) (t : ℕ) : ι → ℝ :=
  C.transfer t (C.update g μ t (C.weight g μ t))

/-- An upper bound on movement due to adding the next round's fresh accounts. -/
noncomputable def birthCost (g μ : ℕ → ℝ) (t : ℕ) : ℝ :=
  2 * μ (t + 1) * ∑ i, C.birth (t + 1) i * C.rate i /
    (∑ j, C.preBirthWeight g μ t j * C.rate j)

/-- A survivor's next weight dominates its multiplicative update. -/
theorem update_le_weight_of_survives {g μ : ℕ → ℝ} {t : ℕ} {i : ι}
    (hi : i ∉ C.retired t) (hnonneg : ∀ j, 0 ≤ C.update g μ t (C.weight g μ t) j)
    (hbirth : 0 ≤ C.birth (t + 1) i) :
    C.update g μ t (C.weight g μ t) i ≤ C.weight g μ (t + 1) i := by
  change _ ≤ C.transfer t (C.update g μ t (C.weight g μ t)) i + C.birth (t + 1) i
  rw [transfer, if_neg hi]
  have h := Finset.sum_nonneg (s := (C.retired t).filter (fun j ↦ C.seed j = i))
    (fun j _ ↦ hnonneg j)
  linarith

/-- The mean loss cancels exactly in the unscaled weight update. -/
theorem total_update (g μ : ℕ → ℝ) (t : ℕ) (w : ι → ℝ)
    (hnorm : (∑ j, w j * C.rate j) ≠ 0) :
    (∑ i, C.update g μ t w i) = ∑ i, w i := by
  unfold update
  apply GatedProdMovement.weight_conservation
  simp only [probability, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hnorm]

/-- Retirement conserves unscaled mass when every designated seed survives. -/
theorem total_transfer (t : ℕ) (w : ι → ℝ)
    (hseed : ∀ j ∈ C.retired t, C.seed j ∉ C.retired t) :
    (∑ i, C.transfer t w i) = ∑ i, w i := by
  let retired := C.retired t
  have hentry (i : ι) : C.transfer t w i = (if i ∈ retired then 0 else w i) +
      ∑ j ∈ retired, if C.seed j = i then w j else 0 := by
    change (if i ∈ retired then 0 else w i +
      ∑ j ∈ retired.filter (fun j ↦ C.seed j = i), w j) = _
    rw [Finset.sum_filter]
    by_cases hi : i ∈ retired
    · simp only [if_pos hi, zero_add]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hne : C.seed j ≠ i := fun he ↦ hseed j hj (he ▸ hi)
      simp [hne]
    · simp only [if_neg hi]
  have hfilter : (Finset.univ.filter (fun i ↦ i ∈ retired)) = retired := by ext i; simp
  have hdead : (∑ i ∈ retired, w i) = ∑ i, if i ∈ retired then w i else 0 := by
    simpa only [hfilter] using
      (Finset.sum_filter (s := Finset.univ) (p := fun i ↦ i ∈ retired) (f := w))
  calc
    _ = (∑ i, if i ∈ retired then 0 else w i) +
        ∑ i, ∑ j ∈ retired, if C.seed j = i then w j else 0 := by
      simp only [hentry, Finset.sum_add_distrib]
    _ = (∑ i, if i ∈ retired then 0 else w i) + ∑ j ∈ retired, w j := by
      rw [Finset.sum_comm (s := Finset.univ) (t := retired)]
      simp
    _ = _ := by
      rw [hdead, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ retired <;> simp [hi]

/-- Apart from births, the account recursion preserves total unscaled weight. -/
theorem total_weight (g μ : ℕ → ℝ) (t : ℕ)
    (hnorm : ∀ s < t, (∑ j, C.weight g μ s j * C.rate j) ≠ 0)
    (hseed : ∀ s < t, ∀ j ∈ C.retired s, C.seed j ∉ C.retired s) :
    (∑ i, C.weight g μ t i) = (∑ i, C.initial i) + ∑ s ∈ range (t + 1), ∑ i, C.birth s i := by
  induction t with
  | zero => simp [weight, Finset.sum_add_distrib]
  | succ t ih =>
      change (∑ i, (C.transfer t (C.update g μ t (C.weight g μ t)) i + C.birth (t + 1) i)) = _
      rw [Finset.sum_add_distrib, C.total_transfer t _ (hseed t (Nat.lt_succ_self t)),
        C.total_update g μ t (C.weight g μ t) (hnorm t (Nat.lt_succ_self t)),
        ih (fun s hs ↦ hnorm s (Nat.lt.step hs)) (fun s hs ↦ hseed s (Nat.lt.step hs))]
      rw [Finset.sum_range_succ (fun s ↦ ∑ i, C.birth s i) (t + 1)]
      ring

/-- The full weight vector at round `t` only depends on scores preceding `t`. -/
theorem weight_depends_on_past {g g' μ : ℕ → ℝ} (t : ℕ) (h : ∀ s < t, g s = g' s) :
    C.weight g μ t = C.weight g' μ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hpast := ih (fun s hs ↦ h s (Nat.lt.step hs))
      have hcurrent := h t (Nat.lt_succ_self t)
      have hupd : C.update g μ t (C.weight g' μ t) = C.update g' μ t (C.weight g' μ t) := by
        funext i
        simp only [update, loss, penalty, hcurrent]
      funext i
      change C.transfer t (C.update g μ t (C.weight g μ t)) i + C.birth (t + 1) i =
        C.transfer t (C.update g' μ t (C.weight g' μ t)) i + C.birth (t + 1) i
      rw [hpast, hupd]

/-- Select the post-update, pre-transfer terminal weight for an account that may retire. -/
noncomputable def comparisonWeight (g μ : ℕ → ℝ) (b : ℕ) (i : ι) (t : ℕ) : ℝ :=
  if t = b then C.update g μ (b - 1) (C.weight g μ (b - 1)) i else C.weight g μ t i

/-- Taking the pre-transfer endpoint makes the multiplication valid even on the final round. -/
theorem comparison_step (g μ : ℕ → ℝ) (t b : ℕ) (i : ι) (ht : t < b)
    (hsurvive : t + 1 < b → i ∉ C.retired t)
    (hnonneg : ∀ j, 0 ≤ C.update g μ t (C.weight g μ t) j)
    (hbirth : 0 ≤ C.birth (t + 1) i) :
    C.comparisonWeight g μ b i t *
      (1 + C.rate i * ((∑ j, C.probability (C.weight g μ t) j * C.loss g μ t j) -
        C.loss g μ t i)) ≤ C.comparisonWeight g μ b i (t + 1) := by
  unfold comparisonWeight
  rw [if_neg ht.ne]
  change C.update g μ t (C.weight g μ t) i ≤ _
  by_cases h : t + 1 = b
  · rw [if_pos h, show b - 1 = t by omega]
  · rw [if_neg h]
    exact C.update_le_weight_of_survives (hsurvive (by omega)) hnonneg hbirth

omit [DecidableEq ι] in
/-- The probability normalization can use rate-weighted masses in any nonzero common scale. -/
theorem probability_rescale (w : ι → ℝ) {Z : ℝ} (hZ : Z ≠ 0)
    (hSum : (∑ j, w j * C.rate j) ≠ 0) (i : ι) :
    C.probability w i = (w i * C.rate i / Z) / (∑ j, w j * C.rate j / Z) := by
  rw [← Finset.sum_div]
  unfold probability
  field_simp [hZ, hSum]

/-- The concrete Prod update normalizes as expected. Zero-weight accounts may use masked rates. -/
theorem probability_update (g μ : ℕ → ℝ) (t : ℕ) (w d : ι → ℝ)
    (hd : ∀ j, w j ≠ 0 → d j = C.rate j *
      ((∑ k, C.probability w k * C.loss g μ t k) - C.loss g μ t j))
    (hZ : (∑ j, w j * C.rate j) ≠ 0)
    (hNext : (∑ j, C.update g μ t w j * C.rate j) ≠ 0)
    (hsum : ∑ j, C.probability w j = 1) :
    C.probability (C.update g μ t w) = GatedProdMovement.reweight (C.probability w) d := by
  let Z := ∑ j, w j * C.rate j
  have hraw (i : ι) : C.update g μ t w i * C.rate i / Z = C.probability w i * (1 + d i) := by
    by_cases hi : w i = 0
    · simp [AccountSchedule.update, AccountSchedule.probability, hi]
    · rw [hd i hi]
      unfold AccountSchedule.update AccountSchedule.probability
      change _ / Z = _ / Z * _
      ring
  funext i
  rw [C.probability_rescale _ hZ hNext]
  dsimp only [Z] at hraw
  simp only [hraw, GatedProdMovement.reweight, mul_add, mul_one, Finset.sum_add_distrib, hsum]

/-- The normalized retirement additions are the receiving masses divided by the old normalizer. -/
theorem probability_transfer (t : ℕ) (w addition : ι → ℝ)
    (hZ : (∑ j, w j * C.rate j) ≠ 0)
    (hNext : (∑ j, C.transfer t w j * C.rate j) ≠ 0)
    (haddition : ∀ i, addition i = (∑ j ∈ (C.retired t).filter (fun j ↦ C.seed j = i), w j) *
      C.rate i / (∑ j, w j * C.rate j)) (i : ι) :
    C.probability (C.transfer t w) i =
      (if i ∈ C.retired t then 0 else C.probability w i + addition i) /
        (∑ j, if j ∈ C.retired t then 0 else C.probability w j + addition j) := by
  let Z := ∑ j, w j * C.rate j
  have hraw (i : ι) : C.transfer t w i * C.rate i / Z =
      if i ∈ C.retired t then 0 else C.probability w i + addition i := by
    by_cases hi : i ∈ C.retired t
    · simp [AccountSchedule.transfer, hi]
    · rw [if_neg hi, haddition i, AccountSchedule.transfer, if_neg hi]
      simp only [AccountSchedule.probability, ← add_div, ← add_mul, Z]
  rw [C.probability_rescale _ hZ hNext]
  dsimp only [Z] at hraw
  simp only [hraw]

omit [DecidableEq ι] in
/-- The birth stage adds new masses divided by the pre-birth normalizer. -/
theorem probability_birth (w wBirth addition : ι → ℝ)
    (hZ : (∑ j, w j * C.rate j) ≠ 0)
    (hNext : (∑ j, (w j + wBirth j) * C.rate j) ≠ 0)
    (hsum : ∑ j, C.probability w j = 1)
    (haddition : ∀ i, addition i = wBirth i * C.rate i / (∑ j, w j * C.rate j)) (i : ι) :
    C.probability (fun j ↦ w j + wBirth j) i =
      (C.probability w i + addition i) / (1 + ∑ j, addition j) := by
  let Z := ∑ j, w j * C.rate j
  have hraw (i : ι) : (w i + wBirth i) * C.rate i / Z = C.probability w i + addition i := by
    rw [haddition i]
    simp only [AccountSchedule.probability, ← add_div, ← add_mul, Z]
  rw [C.probability_rescale _ hZ hNext]
  dsimp only [Z] at hraw
  simp only [hraw, Finset.sum_add_distrib, hsum]

end AccountSchedule

/-- The induction invariant for finite accounts before their scored update. -/
structure WeightState (active : Finset ι) (anchor : ι) (w : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  support : ∀ i, i ∉ active → w i = 0
  anchor_pos : 0 < w anchor

namespace Admissible

variable [DecidableEq ι] {C : AccountSchedule ι} {μ : ℕ → ℝ} {H : ℝ}
  {active : ℕ → Finset ι} {anchor : ι} (A : Admissible C μ H active anchor)

include A

/-- The anchored state has a positive rate-weighted normalizer. -/
theorem normalizer_pos {w : ι → ℝ} {t : ℕ} (S : WeightState (active t) anchor w) :
    0 < ∑ j, w j * C.rate j := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i ↦ w i * C.rate i) (fun i _ ↦ mul_nonneg (S.nonneg i) (A.rate_pos i).le)
    (Finset.mem_univ anchor)
  exact (mul_pos S.anchor_pos (A.rate_pos anchor)).trans_le h

/-- The normalized weights of an anchored state form a probability distribution. -/
theorem probability_distribution {w : ι → ℝ} {t : ℕ} (S : WeightState (active t) anchor w) :
    (∀ i, 0 ≤ C.probability w i) ∧ (∑ i, C.probability w i) = 1 := by
  have hZ := A.normalizer_pos S
  constructor
  · intro i
    exact div_nonneg (mul_nonneg (S.nonneg i) (A.rate_pos i).le) hZ.le
  · simp only [AccountSchedule.probability, ← Finset.sum_div, div_self hZ.ne']

/-- The mean sign prediction stays in the scalar action interval. -/
theorem prediction_bound {w : ι → ℝ} {t : ℕ} (S : WeightState (active t) anchor w) :
    |C.prediction w| ≤ 1 := by
  obtain ⟨hp, hsum⟩ := A.probability_distribution S
  unfold AccountSchedule.prediction
  calc
    _ ≤ ∑ i, |C.probability w i * C.sign i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, C.probability w i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hp i)]
      simpa using mul_le_mul_of_nonneg_left (A.sign_bound i) (hp i)
    _ = 1 := hsum

/-- Only eligible accounts contribute to the average penalty. -/
theorem average_penalty_bound {g : ℕ → ℝ} {t : ℕ} {w : ι → ℝ}
    (S : WeightState (active t) anchor w) (hg : |g t| ≤ H) :
    0 ≤ C.averagePenalty g μ t w ∧
      C.averagePenalty g μ t w ≤ 64 * μ (t + 1) * (1 + 1 / 4096) := by
  obtain ⟨hp, hsum⟩ := A.probability_distribution S
  have hμ := A.price_nonneg t
  have hπ0 (i : ι) : 0 ≤ C.penalty g μ t i := by
    unfold AccountSchedule.penalty
    apply mul_nonneg (by positivity)
    exact add_nonneg (mul_nonneg (A.rate_pos i).le (abs_nonneg _)) (by split <;> norm_num)
  constructor
  · exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hp i) (hπ0 i))
  · calc
      C.averagePenalty g μ t w ≤ ∑ i, C.probability w i * (64 * μ (t + 1) * (1 + 1 / 4096)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ active t
        · apply mul_le_mul_of_nonneg_left _ (hp i)
          unfold AccountSchedule.penalty
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hη := A.eligible t i hi
          have hgr := mul_le_mul_of_nonneg_left hg (A.rate_pos i).le
          have hημ := mul_nonneg (A.rate_pos i).le hμ
          split <;> nlinarith only [hη, hgr, hημ]
        · simp [AccountSchedule.probability, S.support i hi]
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Every active account has a uniformly positive multiplicative update factor. -/
theorem factor_bound {g : ℕ → ℝ} {t : ℕ} {w : ι → ℝ} (S : WeightState (active t) anchor w)
    (hg : |g t| ≤ H) {i : ι} (hi : i ∈ active t) :
    |C.rate i * ((∑ j, C.probability w j * C.loss g μ t j) - C.loss g μ t i)| ≤ 1 / 32 := by
  have hμ := A.price_nonneg t
  have hη := A.rate_pos i
  have hgate := A.eligible t i hi
  have hηg : C.rate i * |g t| ≤ 1 / 4096 := by
    nlinarith only [hgate, mul_le_mul_of_nonneg_left hg hη.le, mul_nonneg hη.le hμ]
  have hημ : C.rate i * μ (t + 1) ≤ 1 / 4096 := by
    nlinarith only [hgate, mul_nonneg hη.le A.score_bound_nonneg]
  have hpi : 0 ≤ C.penalty g μ t i ∧
      C.penalty g μ t i ≤ 64 * μ (t + 1) * (1 + 1 / 4096) := by
    unfold AccountSchedule.penalty
    constructor
    · apply mul_nonneg (by positivity)
      split <;> positivity
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      split <;> linarith only [hηg]
  have hpay : |g t * (C.prediction w - C.sign i)| ≤ 2 * |g t| := by
    rw [abs_mul, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith [abs_sub (C.prediction w) (C.sign i), A.sign_bound i, A.prediction_bound S]
  rw [C.loss_gap]
  rw [add_sub_assoc]
  exact (GatedProdMovement.gate_bounds hμ hη.le (abs_nonneg _) hηg hημ hpay
    (A.average_penalty_bound S hg) hpi).1

/-- Positive weights stay positive in the multiplicative stage. -/
theorem update_pos {g : ℕ → ℝ} {t : ℕ} {w : ι → ℝ} (S : WeightState (active t) anchor w)
    (hg : |g t| ≤ H) (i : ι) (hi : 0 < w i) : 0 < C.update g μ t w i := by
  have ha : i ∈ active t := by
    by_cases ha : i ∈ active t
    · exact ha
    · exact False.elim ((ne_of_gt hi) (S.support i ha))
  have hf := (abs_le.mp (A.factor_bound S hg ha)).1
  exact mul_pos hi (by linarith only [hf])

/-- The multiplicative stage preserves nonnegative weights, including inactive zeros. -/
theorem update_nonneg {g : ℕ → ℝ} {t : ℕ} {w : ι → ℝ} (S : WeightState (active t) anchor w)
    (hg : |g t| ≤ H) (i : ι) : 0 ≤ C.update g μ t w i := by
  rcases (S.nonneg i).eq_or_lt with hz | hp
  · simp [AccountSchedule.update, ← hz]
  · exact (A.update_pos S hg i hp).le

/-- The stipulated account lifetimes are respected throughout the recursion. -/
theorem weight_state (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H) (t : ℕ) :
    WeightState (active t) anchor (C.weight g μ t) := by
  induction t with
  | zero =>
      constructor
      · intro i
        exact add_nonneg (A.initial_nonneg i) (A.birth_nonneg 0 i)
      · intro i hi
        simp [AccountSchedule.weight, A.initial_support i hi, A.birth_support 0 i hi]
      · exact add_pos_of_pos_of_nonneg A.anchor_initial (A.birth_nonneg 0 anchor)
  | succ t S =>
      let w := C.weight g μ t
      let w' := C.update g μ t w
      have hnn : ∀ i, 0 ≤ w' i := A.update_nonneg S (hg t)
      constructor
      · intro i
        change 0 ≤ C.transfer t w' i + C.birth (t + 1) i
        unfold AccountSchedule.transfer
        split
        · simpa using A.birth_nonneg (t + 1) i
        · exact add_nonneg (add_nonneg (hnn i) (Finset.sum_nonneg (fun j _ ↦ hnn j)))
            (A.birth_nonneg (t + 1) i)
      · intro i hi
        change C.transfer t w' i + C.birth (t + 1) i = 0
        rw [A.birth_support (t + 1) i hi, add_zero]
        unfold AccountSchedule.transfer
        by_cases hret : i ∈ C.retired t
        · simp [hret]
        · rw [if_neg hret]
          have hold : i ∉ active t := fun h ↦ hi (A.survive_active t i h hret)
          have hzero : w' i = 0 := by simp [w', w, AccountSchedule.update, S.support i hold]
          rw [hzero, zero_add]
          apply Finset.sum_eq_zero
          intro j hj
          obtain ⟨hjr, hji⟩ := Finset.mem_filter.mp hj
          exact False.elim (hi (hji ▸ A.seed_active t j hjr))
      · have hsurv := C.update_le_weight_of_survives (A.anchor_survives t) hnn
          (A.birth_nonneg (t + 1) anchor)
        exact (A.update_pos S (hg t) anchor S.anchor_pos).trans_le hsurv

/-- The post-update state retains the same support and the positive permanent anchor. -/
theorem updated_state (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H) (t : ℕ) :
    WeightState (active t) anchor (C.update g μ t (C.weight g μ t)) := by
  have S := A.weight_state g hg t
  refine ⟨A.update_nonneg S (hg t), ?_, A.update_pos S (hg t) anchor S.anchor_pos⟩
  intro i hi
  simp [AccountSchedule.update, S.support i hi]

/-- The post-retirement state already satisfies the support condition for the next round. -/
theorem pre_birth_state (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H) (t : ℕ) :
    WeightState (active (t + 1)) anchor (C.preBirthWeight g μ t) := by
  let w' := C.update g μ t (C.weight g μ t)
  have S := A.updated_state g hg t
  constructor
  · intro i
    change 0 ≤ C.transfer t w' i
    unfold AccountSchedule.transfer
    split
    · exact le_rfl
    · exact add_nonneg (S.nonneg i) (Finset.sum_nonneg (fun j _ ↦ S.nonneg j))
  · intro i hi
    have hs := (A.weight_state g hg (t + 1)).support i hi
    change C.preBirthWeight g μ t i + C.birth (t + 1) i = 0 at hs
    rwa [A.birth_support (t + 1) i hi, add_zero] at hs
  · change 0 < C.transfer t w' anchor
    rw [AccountSchedule.transfer, if_neg (A.anchor_survives t)]
    exact add_pos_of_pos_of_nonneg S.anchor_pos (Finset.sum_nonneg (fun j _ ↦ S.nonneg j))

end Admissible

/-- The scalar forecast contracts changes in the probability vector. -/
theorem signed_prediction_movement (p q sign : ι → ℝ) (hsign : ∀ i, |sign i| ≤ 1) :
    |(∑ i, q i * sign i) - ∑ i, p i * sign i| ≤ ∑ i, |q i - p i| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |q i * sign i - p i * sign i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hsign i) (abs_nonneg (q i - p i))

/-- If birth mass is measured relative to the old normalizer, movement is at most twice it. -/
theorem birth_movement (p addition : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (haddition : ∀ i, 0 ≤ addition i) :
    (∑ i, |(p i + addition i) / (1 + ∑ j, addition j) - p i|) ≤ 2 * ∑ j, addition j := by
  let D := ∑ j, addition j
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ ↦ haddition i)
  have hden : 0 < 1 + D := by linarith
  have hentry (i : ι) :
      |(p i + addition i) / (1 + D) - p i| ≤ (addition i + p i * D) / (1 + D) := by
    have hid : (p i + addition i) / (1 + D) - p i = (addition i - p i * D) / (1 + D) := by
      field_simp
      ring
    rw [hid, abs_div, abs_of_pos hden]
    apply div_le_div_of_nonneg_right _ hden.le
    simpa only [abs_of_nonneg (haddition i), abs_of_nonneg (mul_nonneg (hp i) hD)] using
      abs_sub (addition i) (p i * D)
  calc
    _ ≤ ∑ i, (addition i + p i * D) / (1 + D) := Finset.sum_le_sum (fun i _ ↦ hentry i)
    _ = 2 * D / (1 + D) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      change (D + D) / (1 + D) = _
      ring
    _ ≤ 2 * D := by
      apply (div_le_iff₀ hden).2
      nlinarith [sq_nonneg D]

/-- The exact three normalized stages give the one-step movement budget. The transfer and
birth additions are expressed relative to their respective preceding normalizers. -/
theorem staged_movement_budget [DecidableEq ι]
    (p₀ p₁ p₂ p₃ η payoff π transfer addition sign : ι → ℝ) (retired : Finset ι)
    {μ gAbs avg : ℝ} (hμ : 0 ≤ μ) (hg : 0 ≤ gAbs) (hη : ∀ i, 0 ≤ η i)
    (hp₀ : ∀ i, 0 ≤ p₀ i) (hsum₀ : ∑ i, p₀ i = 1)
    (hp₂ : ∀ i, 0 ≤ p₂ i) (hsum₂ : ∑ i, p₂ i = 1) (hsign : ∀ i, |sign i| ≤ 1)
    (hgate : ∀ i, μ * η i ≤ 1 / 4096) (hpay : ∀ i, |payoff i| ≤ 2 * gAbs)
    (havg : avg = ∑ i, p₀ i * π i)
    (hπ : ∀ i, π i = 64 * μ * (η i * gAbs + if i ∈ retired then 1 else 0))
    (hfactor : ∀ i, |η i * (payoff i + (avg - π i))| ≤ 1 / 32)
    (hupdate : p₁ = GatedProdMovement.reweight p₀ (fun i ↦ η i * (payoff i + (avg - π i))))
    (htransfer : ∀ i, 0 ≤ transfer i)
    (hbudget : (∑ i, transfer i) ≤ ∑ i, if i ∈ retired then p₁ i else 0)
    (hpos : 0 < ∑ i, if i ∈ retired then 0 else p₁ i + transfer i)
    (hretire : ∀ i, p₂ i = (if i ∈ retired then 0 else p₁ i + transfer i) /
      (∑ j, if j ∈ retired then 0 else p₁ j + transfer j))
    (haddition : ∀ i, 0 ≤ addition i)
    (hbirth : ∀ i, p₃ i = (p₂ i + addition i) / (1 + ∑ j, addition j)) :
    μ * |(∑ i, p₃ i * sign i) - ∑ i, p₀ i * sign i| ≤ avg / 4 + 2 * μ * ∑ i, addition i := by
  let rateMean := ∑ i, p₀ i * η i
  let exitMass := ∑ i, if i ∈ retired then p₀ i else 0
  have hr : 0 ≤ rateMean := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hp₀ i) (hη i))
  have he : 0 ≤ exitMass := by
    apply Finset.sum_nonneg
    intro i _
    split <;> simp [hp₀ i]
  have hpen0 (i : ι) : 0 ≤ π i := by
    rw [hπ i]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hη i) hg) (by split <;> norm_num))
  have hmean : avg = 64 * μ * (rateMean * gAbs + exitMass) := by
    rw [havg]
    have hpoint (i : ι) : p₀ i * π i = 64 * μ * ((p₀ i * η i) * gAbs +
        if i ∈ retired then p₀ i else 0) := by
      rw [hπ i]
      split <;> ring
    simp only [hpoint, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      rateMean, exitMass]
  have hUpdateCost : μ * (∑ i, |p₁ i - p₀ i|) ≤ 8 * μ * gAbs * rateMean + 8 / 4096 * avg := by
    rw [hupdate]
    exact GatedProdMovement.priced_reweight_le p₀ η payoff π hp₀ hsum₀ hμ hη hgate hpay
      hpen0 havg (fun i ↦ (hfactor i).trans (by norm_num))
  have hRetireCost : μ * (∑ i, |p₂ i - p₁ i|) ≤ 8 * μ * exitMass := by
    rw [hupdate] at hbudget hpos hretire ⊢
    simp_rw [hretire]
    have h := GatedProdMovement.priced_retirement_le p₀
      (fun i ↦ η i * (payoff i + (avg - π i))) transfer retired hμ hp₀ hsum₀
      (fun i ↦ (hfactor i).trans (by norm_num)) htransfer hbudget hpos
    have hmono := mul_nonneg hμ he
    exact h.trans (by nlinarith only [hmono])
  have hBirthCost : μ * (∑ i, |p₃ i - p₂ i|) ≤ 2 * μ * ∑ i, addition i := by
    simp_rw [hbirth]
    calc
      _ ≤ μ * (2 * ∑ i, addition i) :=
        mul_le_mul_of_nonneg_left (birth_movement p₂ addition hp₂ hsum₂ haddition) hμ
      _ = _ := by ring
  have hstage := GatedProdMovement.movement_paid_by_penalty hμ hg hr he hmean
    hUpdateCost hRetireCost
  let predict := fun p : ι → ℝ ↦ ∑ i, p i * sign i
  have htriangle : |predict p₃ - predict p₀| ≤
      (∑ i, |p₃ i - p₂ i|) + (∑ i, |p₂ i - p₁ i|) + ∑ i, |p₁ i - p₀ i| := by
    have h₁ := abs_sub_le (predict p₃) (predict p₂) (predict p₀)
    have h₂ := abs_sub_le (predict p₂) (predict p₁) (predict p₀)
    linarith only [h₁, h₂, signed_prediction_movement p₂ p₃ sign hsign,
      signed_prediction_movement p₁ p₂ sign hsign, signed_prediction_movement p₀ p₁ sign hsign]
  have h := mul_le_mul_of_nonneg_left htriangle hμ
  change μ * |predict p₃ - predict p₀| ≤ _
  rw [mul_add, mul_add] at h
  linarith only [h, hstage, hBirthCost]

namespace Admissible

variable [DecidableEq ι] {C : AccountSchedule ι} {μ : ℕ → ℝ} {H : ℝ}
  {active : ℕ → Finset ι} {anchor : ι} (A : Admissible C μ H active anchor)

include A

/-- One actual update is paid for by its average surcharge and its next-round births. -/
theorem step_movement (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H) (t : ℕ) :
    μ (t + 1) * |C.prediction (C.weight g μ (t + 1)) - C.prediction (C.weight g μ t)| ≤
      C.averagePenalty g μ t (C.weight g μ t) / 4 + C.birthCost g μ t := by
  let w := C.weight g μ t
  let wu := C.update g μ t w
  let wr := C.preBirthWeight g μ t
  let wn := C.weight g μ (t + 1)
  let Z₀ := ∑ i, w i * C.rate i
  let Z₁ := ∑ i, wu i * C.rate i
  let Z₂ := ∑ i, wr i * C.rate i
  let p₀ := C.probability w
  let p₁ := C.probability wu
  let p₂ := C.probability wr
  let p₃ := C.probability wn
  let η := fun i ↦ if i ∈ active t then C.rate i else 0
  let payoff := fun i ↦ g t * (C.prediction w - C.sign i)
  let π := fun i ↦ 64 * μ (t + 1) * (η i * |g t| + if i ∈ C.retired t then 1 else 0)
  let avg := C.averagePenalty g μ t w
  let transfer := fun i ↦ (∑ j ∈ (C.retired t).filter (fun j ↦ C.seed j = i), wu j) * C.rate i / Z₁
  let addition := fun i ↦ C.birth (t + 1) i * C.rate i / Z₂
  have S := A.weight_state g hg t
  have Su := A.updated_state g hg t
  have Sr := A.pre_birth_state g hg t
  have Sn := A.weight_state g hg (t + 1)
  have hZ₀ : 0 < Z₀ := A.normalizer_pos S
  have hZ₁ : 0 < Z₁ := A.normalizer_pos Su
  have hZ₂ : 0 < Z₂ := A.normalizer_pos Sr
  have hZ₃ := A.normalizer_pos Sn
  obtain ⟨hp₀, hsum₀⟩ := A.probability_distribution S
  obtain ⟨hp₂, hsum₂⟩ := A.probability_distribution Sr
  have hη (i : ι) : 0 ≤ η i := by dsimp [η]; split <;> simp [(A.rate_pos i).le]
  have hπ (i : ι) (hi : i ∈ active t) : π i = C.penalty g μ t i := by
    simp [π, η, hi, AccountSchedule.penalty]
  have havg : avg = ∑ i, p₀ i * π i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ active t
    · rw [hπ i hi]
    · simp [p₀, w, AccountSchedule.probability, S.support i hi]
  have hgate (i : ι) : μ (t + 1) * η i ≤ 1 / 4096 := by
    by_cases hi : i ∈ active t
    · simp only [η, if_pos hi]
      nlinarith only [A.eligible t i hi, mul_nonneg (A.rate_pos i).le A.score_bound_nonneg]
    · simp [η, hi]
  have hpay (i : ι) : |payoff i| ≤ 2 * |g t| := by
    dsimp only [payoff]
    rw [abs_mul, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith [abs_sub (C.prediction w) (C.sign i), A.sign_bound i, A.prediction_bound S]
  have hfactor (i : ι) : |η i * (payoff i + (avg - π i))| ≤ 1 / 32 := by
    by_cases hi : i ∈ active t
    · simpa only [C.loss_gap, η, if_pos hi, payoff, avg, hπ i hi, add_sub_assoc] using
        A.factor_bound S (hg t) hi
    · simp [η, hi]
  have hu : p₁ = GatedProdMovement.reweight p₀ (fun i ↦ η i * (payoff i + (avg - π i))) := by
    apply C.probability_update g μ t w _ _ hZ₀.ne' hZ₁.ne' hsum₀
    intro i hi
    have ha : i ∈ active t := by
      by_cases h : i ∈ active t
      · exact h
      · exact False.elim (hi (S.support i h))
    simp only [η, if_pos ha, hπ i ha, C.loss_gap, payoff, avg, add_sub_assoc]
  have htr (i : ι) : 0 ≤ transfer i :=
    div_nonneg (mul_nonneg (Finset.sum_nonneg (fun j _ ↦ Su.nonneg j)) (A.rate_pos i).le) hZ₁.le
  have hfiltered : (∑ i, if i ∈ C.retired t then p₁ i else 0) =
      (∑ i ∈ C.retired t, wu i * C.rate i) / Z₁ := by
    have hfilter : Finset.univ.filter (fun i ↦ i ∈ C.retired t) = C.retired t := by ext i; simp
    calc
      _ = ∑ i ∈ C.retired t, p₁ i := by
        simpa only [hfilter] using
          (Finset.sum_filter (s := Finset.univ) (p := fun i ↦ i ∈ C.retired t) (f := p₁)).symm
      _ = _ := by simp only [p₁, AccountSchedule.probability, ← Finset.sum_div, Z₁]
  have hbudget : (∑ i, transfer i) ≤ ∑ i, if i ∈ C.retired t then p₁ i else 0 := by
    simp only [transfer, ← Finset.sum_div, hfiltered]
    apply div_le_div_of_nonneg_right _ hZ₁.le
    simpa only [mul_comm] using
      OutgoingTuning.weighted_transfer_le (C.retired t) C.seed C.rate wu
        (fun j _ ↦ Su.nonneg j) (fun j hj ↦ A.seed_rate t j hj)
  have hp₁a : 0 < p₁ anchor := div_pos (mul_pos Su.anchor_pos (A.rate_pos anchor)) hZ₁
  have hp₁ := (A.probability_distribution Su).1
  have hretirePos : 0 < ∑ i, if i ∈ C.retired t then 0 else p₁ i + transfer i := by
    let mass := fun i ↦ if i ∈ C.retired t then 0 else p₁ i + transfer i
    have ha : 0 < mass anchor := by
      simp only [mass, if_neg (A.anchor_survives t)]
      exact add_pos_of_pos_of_nonneg hp₁a (htr anchor)
    refine ha.trans_le (Finset.single_le_sum (f := mass) (fun i _ ↦ ?_) (Finset.mem_univ anchor))
    dsimp only [mass]
    split
    · exact le_rfl
    · exact add_nonneg (hp₁ i) (htr i)
  have hretire (i : ι) : p₂ i = (if i ∈ C.retired t then 0 else p₁ i + transfer i) /
      (∑ j, if j ∈ C.retired t then 0 else p₁ j + transfer j) :=
    C.probability_transfer t wu transfer hZ₁.ne' hZ₂.ne' (fun _ ↦ rfl) i
  have hadd (i : ι) : 0 ≤ addition i :=
    div_nonneg (mul_nonneg (A.birth_nonneg (t + 1) i) (A.rate_pos i).le) hZ₂.le
  have hbirth (i : ι) : p₃ i = (p₂ i + addition i) / (1 + ∑ j, addition j) :=
    C.probability_birth wr (C.birth (t + 1)) addition hZ₂.ne' hZ₃.ne' hsum₂ (fun _ ↦ rfl) i
  exact staged_movement_budget p₀ p₁ p₂ p₃ η payoff π transfer addition C.sign (C.retired t)
    (A.price_nonneg t) (abs_nonneg _) hη hp₀ hsum₀ hp₂ hsum₂ A.sign_bound
    hgate hpay havg (fun _ ↦ rfl) hfactor hu htr hbudget hretirePos hretire hadd hbirth

/-- Pre-birth mass is the original mass plus previous births, including the current round's. -/
theorem pre_birth_total (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H) (t : ℕ) :
    (∑ i, C.preBirthWeight g μ t i) = (∑ i, C.initial i) +
      (∑ s ∈ range (t + 1), ∑ i, C.birth s i) := by
  unfold AccountSchedule.preBirthWeight
  rw [C.total_transfer t _ (A.seed_survives t),
    C.total_update g μ t (C.weight g μ t) (A.normalizer_pos (A.weight_state g hg t)).ne']
  exact C.total_weight g μ t (fun s _ ↦ (A.normalizer_pos (A.weight_state g hg s)).ne')
    (fun s _ ↦ A.seed_survives s)

/-- A floor on rates and one unit of initial weight convert a birth mass budget to movement. -/
theorem birth_cost_le (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H) (t : ℕ)
    {ηmin budget : ℝ} (hηmin : 0 < ηmin) (hrate : ∀ i, ηmin ≤ C.rate i)
    (hinit : 1 ≤ ∑ i, C.initial i) (hbudget : 0 ≤ budget)
    (hweighted : 2 * μ (t + 1) * (∑ i, C.birth (t + 1) i * C.rate i) ≤ budget * ηmin) :
    C.birthCost g μ t ≤ budget := by
  have S := A.pre_birth_state g hg t
  have hmass : 1 ≤ ∑ i, C.preBirthWeight g μ t i := by
    rw [A.pre_birth_total g hg t]
    have hnew : 0 ≤ ∑ s ∈ range (t + 1), ∑ i, C.birth s i :=
      Finset.sum_nonneg (fun s _ ↦ Finset.sum_nonneg (fun i _ ↦ A.birth_nonneg s i))
    linarith
  have hZ : ηmin ≤ ∑ j, C.preBirthWeight g μ t j * C.rate j := by
    calc
      _ = 1 * ηmin := by ring
      _ ≤ (∑ i, C.preBirthWeight g μ t i) * ηmin := mul_le_mul_of_nonneg_right hmass hηmin.le
      _ = ∑ i, C.preBirthWeight g μ t i * ηmin := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hrate i) (S.nonneg i))
  unfold AccountSchedule.birthCost
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact (div_le_iff₀ (A.normalizer_pos S)).2
    (hweighted.trans (mul_le_mul_of_nonneg_left hZ hbudget))

end Admissible

/-- Exact outgoing first-order energy over the scored rounds. -/
noncomputable def outgoingEnergy (g μ : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ t ∈ Ico a b, ((g t)^2 + μ (t + 1) * |g t|)

/-- Linear loss plus the price of movement immediately after each scored round. -/
noncomputable def outgoingRegret (x g μ : ℕ → ℝ) (σ : ℝ) (a b : ℕ) : ℝ :=
  ∑ t ∈ Ico a b, (g t * (x t - σ) + μ (t + 1) * |x (t + 1) - x t|)

private theorem telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ t ∈ Ico a b, (f (t + 1) - f t)) = f b - f a := by
  induction hab with
  | refl => simp
  | @step b hab ih =>
      rw [Finset.sum_Ico_succ_top hab, ih]
      ring

/-- A strictly positive birth stays positive under the gated comparisons. -/
theorem account_positive (w r : ℕ → ℝ) {a b : ℕ} {η : ℝ} (hstart : 0 < w a)
    (hgate : ∀ t ∈ Ico a b, |η * r t| ≤ 1 / 32)
    (hstep : ∀ t ∈ Ico a b, w t * (1 + η * r t) ≤ w (t + 1)) :
    ∀ t ∈ Icc a b, 0 < w t := by
  have hmain : ∀ t, a ≤ t → t ≤ b → 0 < w t := by
    intro t hat
    induction hat with
    | refl => intro _; exact hstart
    | @step s has ih =>
        intro hsb
        have hs : s ∈ Ico a b := mem_Ico.mpr ⟨has, by omega⟩
        have hd : 0 < 1 + η * r s := by linarith [(abs_le.mp (hgate s hs)).1]
        exact (mul_pos (ih (by omega)) hd).trans_le (hstep s hs)
  intro t ht
  exact hmain t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2

/-- The log potential telescopes for any account that stays present on the scored interval.
The last weight may be its post-update weight before the terminal retirement transfer. -/
theorem account_log_telescope (w r : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    {η β B : ℝ} (hη : 0 < η) (hβ : 0 < β)
    (hstart : β ≤ w a) (hend : w b ≤ B) (hpos : ∀ t ∈ Icc a b, 0 < w t)
    (hgate : ∀ t ∈ Ico a b, |η * r t| ≤ 1 / 32)
    (hstep : ∀ t ∈ Ico a b, w t * (1 + η * r t) ≤ w (t + 1)) :
    (∑ t ∈ Ico a b, (r t - η * (r t)^2)) ≤ Real.log (B / β) / η := by
  have hscaled : (∑ t ∈ Ico a b, η * (r t - η * (r t)^2)) ≤
      ∑ t ∈ Ico a b, (Real.log (w (t + 1)) - Real.log (w t)) := by
    apply Finset.sum_le_sum
    intro t ht
    have hwt : 0 < w t := hpos t (by rw [mem_Ico] at ht; exact mem_Icc.mpr ⟨ht.1, ht.2.le⟩)
    have hmult : 0 < 1 + η * r t := by linarith [(abs_le.mp (hgate t ht)).1]
    have h := Real.log_le_log (mul_pos hwt hmult) (hstep t ht)
    rw [Real.log_mul hwt.ne' hmult.ne'] at h
    have hlog := GatedProdMovement.gate_log_lower (hgate t ht)
    nlinarith only [h, hlog]
  rw [← Finset.mul_sum, telescope (fun t ↦ Real.log (w t)) hab] at hscaled
  have hwB : 0 < w b := hpos b (mem_Icc.mpr ⟨hab, le_rfl⟩)
  have hB := hwB.trans_le hend
  have hlogB := Real.log_le_log hwB hend
  have hlogβ := Real.log_le_log hβ hstart
  rw [Real.log_div hB.ne' hβ.ne']
  apply (le_div_iff₀ hη).2
  linarith only [hscaled, hlogB, hlogβ]

/-- Explicit outgoing interval regret with a selected eligible account. The initial weight,
endpoint cap, scaled quadratic correction, and movement budget are all explicit inputs. -/
theorem outgoing_regret_le (x g μ w avg π exit birthCharge : ℕ → ℝ)
    {a b : ℕ} (hab : a ≤ b) {σ η β B M : ℝ} (hη : 0 < η) (hβ : 0 < β)
    (hM : 0 ≤ M) (hstart : β ≤ w a) (hend : w b ≤ B)
    (hpos : ∀ t ∈ Icc a b, 0 < w t)
    (hprice : ∀ t ∈ Ico a b, 0 ≤ μ (t + 1) ∧ μ (t + 1) ≤ M)
    (havg : ∀ t ∈ Ico a b, 0 ≤ avg t)
    (hexit : ∀ t ∈ Ico a b, 0 ≤ exit t) (hexitSum : (∑ t ∈ Ico a b, exit t) ≤ 1)
    (hpenalty : ∀ t ∈ Ico a b, π t = 64 * μ (t + 1) * (η * |g t| + exit t))
    (hmove : ∀ t ∈ Ico a b,
      μ (t + 1) * |x (t + 1) - x t| ≤ avg t / 4 + birthCharge t)
    (hgate : ∀ t ∈ Ico a b, |η * (g t * (x t - σ) + avg t - π t)| ≤ 1 / 32)
    (hsecond : ∀ t ∈ Ico a b,
      η * (g t * (x t - σ) + avg t - π t)^2 ≤ 8 * η * (g t)^2 + (avg t + π t) / 8)
    (hstep : ∀ t ∈ Ico a b,
      w t * (1 + η * (g t * (x t - σ) + avg t - π t)) ≤ w (t + 1)) :
    outgoingRegret x g μ σ a b ≤ Real.log (B / β) / η + 72 * η * outgoingEnergy g μ a b +
      72 * M + ∑ t ∈ Ico a b, birthCharge t := by
  let r := fun t ↦ g t * (x t - σ) + avg t - π t
  have hlog := account_log_telescope w r hab hη hβ hstart hend hpos hgate hstep
  have hsum : outgoingRegret x g μ σ a b ≤
      (∑ t ∈ Ico a b, (r t - η * (r t)^2)) + (72 * η) * outgoingEnergy g μ a b +
      (72 * M) * (∑ t ∈ Ico a b, exit t) + ∑ t ∈ Ico a b, birthCharge t := by
    unfold outgoingRegret outgoingEnergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    have hcomp : μ (t + 1) * exit t ≤ M * exit t :=
      mul_le_mul_of_nonneg_right (hprice t ht).2 (hexit t ht)
    have hs : 0 ≤ η * (g t)^2 := mul_nonneg hη.le (sq_nonneg _)
    have hpi := hpenalty t ht
    dsimp [r]
    nlinarith only [hsecond t ht, hmove t ht, havg t ht, hpi, hcomp, hs]
  have hcharge := mul_le_mul_of_nonneg_left hexitSum (show 0 ≤ 72 * M by positivity)
  linarith only [hsum, hlog, hcharge]

/-- Outgoing regret under the gate on a selected account. The remaining trace inputs are
its endpoint weights, the averaged penalty cap, and the realized one-step movement budget. -/
theorem outgoing_regret_le_of_caps (x g μ w avg π exit birthCharge : ℕ → ℝ)
    {a b : ℕ} (hab : a ≤ b) {σ η β B H M : ℝ} (hη : 0 < η) (hβ : 0 < β)
    (hσ : |σ| ≤ 1) (hH : 0 ≤ H) (hM : 0 ≤ M) (hstart : β ≤ w a) (hend : w b ≤ B)
    (hx : ∀ t ∈ Ico a b, |x t| ≤ 1) (hg : ∀ t ∈ Ico a b, |g t| ≤ H)
    (hprice : ∀ t ∈ Ico a b, 0 ≤ μ (t + 1) ∧ μ (t + 1) ≤ M)
    (heligible : ∀ t ∈ Ico a b, η * (H + μ (t + 1)) ≤ 1 / 4096)
    (havg : ∀ t ∈ Ico a b, 0 ≤ avg t ∧ avg t ≤ 64 * μ (t + 1) * (1 + 1 / 4096))
    (hexit : ∀ t ∈ Ico a b, 0 ≤ exit t) (hexitSum : (∑ t ∈ Ico a b, exit t) ≤ 1)
    (hpenalty : ∀ t ∈ Ico a b, π t = 64 * μ (t + 1) * (η * |g t| + exit t))
    (hmove : ∀ t ∈ Ico a b,
      μ (t + 1) * |x (t + 1) - x t| ≤ avg t / 4 + birthCharge t)
    (hstep : ∀ t ∈ Ico a b,
      w t * (1 + η * (g t * (x t - σ) + avg t - π t)) ≤ w (t + 1)) :
    outgoingRegret x g μ σ a b ≤ Real.log (B / β) / η + 72 * η * outgoingEnergy g μ a b +
      72 * M + ∑ t ∈ Ico a b, birthCharge t := by
  have hcap (t : ℕ) (ht : t ∈ Ico a b) :
      |η * (g t * (x t - σ) + avg t - π t)| ≤ 1 / 32 ∧
      η * (g t * (x t - σ) + avg t - π t)^2 ≤ 8 * η * (g t)^2 + (avg t + π t) / 8 := by
    have hηg : η * |g t| ≤ 1 / 4096 := by
      have h₁ := mul_le_mul_of_nonneg_left (hg t ht) hη.le
      nlinarith only [h₁, heligible t ht, mul_nonneg hη.le (hprice t ht).1]
    have hημ : η * μ (t + 1) ≤ 1 / 4096 := by
      nlinarith only [heligible t ht, mul_nonneg hη.le hH]
    have he : exit t ≤ 1 := (Finset.single_le_sum hexit ht).trans hexitSum
    have hpi : 0 ≤ π t ∧ π t ≤ 64 * μ (t + 1) * (1 + 1 / 4096) := by
      rw [hpenalty t ht]
      constructor
      · exact mul_nonneg (mul_nonneg (by norm_num) (hprice t ht).1)
          (add_nonneg (mul_nonneg hη.le (abs_nonneg _)) (hexit t ht))
      · apply mul_le_mul_of_nonneg_left (by linarith only [hηg, he])
        exact mul_nonneg (by norm_num) (hprice t ht).1
    have hpay : |g t * (x t - σ)| ≤ 2 * |g t| := by
      rw [abs_mul, mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      linarith [abs_sub (x t) σ, hx t ht]
    simpa only [← add_sub_assoc, sq_abs] using
      GatedProdMovement.gate_bounds (hprice t ht).1 hη.le (abs_nonneg _) hηg hημ
        hpay (havg t ht) hpi
  have hgate (t : ℕ) (ht : t ∈ Ico a b) := (hcap t ht).1
  have hpos := account_positive w (fun t ↦ g t * (x t - σ) + avg t - π t)
    (hβ.trans_le hstart) hgate hstep
  exact outgoing_regret_le x g μ w avg π exit birthCharge hab hη hβ hM hstart hend hpos
    hprice (fun t ht ↦ (havg t ht).1) hexit hexitSum hpenalty hmove hgate
    (fun t ht ↦ (hcap t ht).2) hstep

namespace Admissible

variable [DecidableEq ι] {C : AccountSchedule ι} {μ : ℕ → ℝ} {H : ℝ}
  {active : ℕ → Finset ι} {anchor : ι} (A : Admissible C μ H active anchor)

include A

/-- The new weight is at least its fresh birth, since all transferred weights are nonnegative. -/
theorem birth_le_weight (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H) (t : ℕ) (i : ι) :
    C.birth t i ≤ C.weight g μ t i := by
  cases t with
  | zero =>
      change C.birth 0 i ≤ C.initial i + C.birth 0 i
      linarith [A.initial_nonneg i]
  | succ t =>
      have S := A.weight_state g hg t
      have hnn := A.update_nonneg S (hg t)
      change C.birth (t + 1) i ≤ C.transfer t (C.update g μ t (C.weight g μ t)) i +
        C.birth (t + 1) i
      suffices 0 ≤ C.transfer t (C.update g μ t (C.weight g μ t)) i by linarith
      unfold AccountSchedule.transfer
      split
      · exact le_rfl
      · exact add_nonneg (hnn i) (Finset.sum_nonneg (fun j _ ↦ hnn j))

/-- The outgoing interval bound for the actual deterministic recursion, conditional only on the
movement budget and the selected account's static interval coverage, cap, and birth mass. -/
theorem schedule_interval_regret (g birthCharge : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H)
    {a b : ℕ} (hab : a < b) {i : ι} {β B M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hbirth : β ≤ C.birth a i)
    (hcap : (∑ j, C.initial j) + (∑ s ∈ range b, ∑ j, C.birth s j) ≤ B)
    (hactive : ∀ t ∈ Ico a b, i ∈ active t)
    (hsurvive : ∀ t ∈ Ico a b, t + 1 < b → i ∉ C.retired t)
    (hprice : ∀ t ∈ Ico a b, μ (t + 1) ≤ M)
    (hmove : ∀ t ∈ Ico a b,
      μ (t + 1) * |C.prediction (C.weight g μ (t + 1)) - C.prediction (C.weight g μ t)| ≤
        C.averagePenalty g μ t (C.weight g μ t) / 4 + birthCharge t) :
    outgoingRegret (fun t ↦ C.prediction (C.weight g μ t)) g μ (C.sign i) a b ≤
      Real.log (B / β) / C.rate i + 72 * C.rate i * outgoingEnergy g μ a b +
        72 * M + ∑ t ∈ Ico a b, birthCharge t := by
  let w := C.comparisonWeight g μ b i
  let avg := fun t ↦ C.averagePenalty g μ t (C.weight g μ t)
  let π := fun t ↦ C.penalty g μ t i
  let exit := fun t ↦ if i ∈ C.retired t then (1 : ℝ) else 0
  have hstart : β ≤ w a := by
    change β ≤ C.comparisonWeight g μ b i a
    rw [AccountSchedule.comparisonWeight, if_neg hab.ne]
    exact hbirth.trans (A.birth_le_weight g hg a i)
  have hstepEnd : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
  have hend : w b ≤ B := by
    change C.comparisonWeight g μ b i b ≤ B
    rw [AccountSchedule.comparisonWeight, if_pos rfl]
    let t := b - 1
    have S := A.weight_state g hg t
    have hup := Finset.single_le_sum (s := Finset.univ)
      (f := C.update g μ t (C.weight g μ t))
      (fun j _ ↦ A.update_nonneg S (hg t) j) (Finset.mem_univ i)
    have htot := C.total_weight g μ t
      (fun s _ ↦ (A.normalizer_pos (A.weight_state g hg s)).ne')
      (fun s _ j hj ↦ A.seed_survives s j hj)
    have hm := C.total_update g μ t (C.weight g μ t) (A.normalizer_pos S).ne'
    rw [hm, htot] at hup
    change _ ≤ _ + (∑ s ∈ range (b - 1 + 1), ∑ j, C.birth s j) at hup
    rw [hstepEnd] at hup
    exact hup.trans hcap
  have hexit (t : ℕ) : 0 ≤ exit t := by dsimp [exit]; split <;> norm_num
  have hexitSum : (∑ t ∈ Ico a b, exit t) ≤ 1 := by
    calc
      _ ≤ ∑ t ∈ Ico a b, if t = b - 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro t ht
        by_cases htb : t = b - 1
        · simp only [if_pos htb, exit]
          split <;> norm_num
        · have hlt := (mem_Ico.mp ht).2
          simp [exit, htb, hsurvive t ht (by omega)]
      _ ≤ _ := by rw [Finset.sum_ite_eq']; split <;> norm_num
  have hstep (t : ℕ) (ht : t ∈ Ico a b) :=
    C.comparison_step g μ t b i (mem_Ico.mp ht).2 (hsurvive t ht)
      (A.update_nonneg (A.weight_state g hg t) (hg t)) (A.birth_nonneg (t + 1) i)
  exact outgoing_regret_le_of_caps (fun t ↦ C.prediction (C.weight g μ t)) g μ w avg π exit
    birthCharge hab.le (A.rate_pos i) hβ (A.sign_bound i) A.score_bound_nonneg hM hstart hend
    (fun t _ ↦ A.prediction_bound (A.weight_state g hg t)) (fun t _ ↦ hg t)
    (fun t ht ↦ ⟨A.price_nonneg t, hprice t ht⟩) (fun t ht ↦ A.eligible t i (hactive t ht))
    (fun t _ ↦ A.average_penalty_bound (A.weight_state g hg t) (hg t)) (fun t _ ↦ hexit t)
    hexitSum (fun _ _ ↦ rfl) hmove (fun t ht ↦ by simpa only [C.loss_gap] using hstep t ht)

/-- The interval bound on the deterministic run with the concrete birth movement charge. -/
theorem schedule_interval_regret_actual (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H)
    {a b : ℕ} (hab : a < b) {i : ι} {β B M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hbirth : β ≤ C.birth a i)
    (hcap : (∑ j, C.initial j) + (∑ s ∈ range b, ∑ j, C.birth s j) ≤ B)
    (hactive : ∀ t ∈ Ico a b, i ∈ active t)
    (hsurvive : ∀ t ∈ Ico a b, t + 1 < b → i ∉ C.retired t)
    (hprice : ∀ t ∈ Ico a b, μ (t + 1) ≤ M) :
    outgoingRegret (fun t ↦ C.prediction (C.weight g μ t)) g μ (C.sign i) a b ≤
      Real.log (B / β) / C.rate i + 72 * C.rate i * outgoingEnergy g μ a b +
        72 * M + ∑ t ∈ Ico a b, C.birthCost g μ t :=
  A.schedule_interval_regret g (C.birthCost g μ) hg hab hβ hM hbirth hcap hactive hsurvive hprice
    (fun t _ ↦ A.step_movement g hg t)

end Admissible

#print axioms AccountSchedule.update_le_weight_of_survives
#print axioms AccountSchedule.total_update
#print axioms AccountSchedule.total_transfer
#print axioms AccountSchedule.total_weight
#print axioms AccountSchedule.weight_depends_on_past
#print axioms AccountSchedule.comparison_step
#print axioms Admissible.weight_state
#print axioms Admissible.step_movement
#print axioms Admissible.pre_birth_total
#print axioms Admissible.birth_cost_le
#print axioms Admissible.schedule_interval_regret
#print axioms Admissible.schedule_interval_regret_actual
#print axioms signed_prediction_movement
#print axioms birth_movement
#print axioms staged_movement_budget
#print axioms account_positive
#print axioms account_log_telescope
#print axioms outgoing_regret_le
#print axioms outgoing_regret_le_of_caps

end MovementRegret.OutgoingMovement
