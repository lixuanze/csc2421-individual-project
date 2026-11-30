import CappedOutgoing

/-!
# Interval-local outgoing movement with varying score caps

The account updates reuse the fixed-cap construction. Only the gate uses a predetermined
round-dependent score bound. The actual prices continue to govern the charged motion.
-/

open Finset

namespace MovementRegret.VariableOutgoing

open OutgoingMovement OutgoingTuning LocalMovement MovementBudgets DelaySchedule WindowAccounts

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The original static life-cycle conditions and a predictable varying bound for the score. -/
structure VariableAdmissible [DecidableEq ι] (C : AccountSchedule ι) (μ H : ℕ → ℝ)
    (active : ℕ → Finset ι) (anchor : ι) : Prop where
  base : Admissible C μ 0 active anchor
  eligible : ∀ t i, i ∈ active t → C.rate i * (H t + μ (t + 1)) ≤ 1 / 4096
  score_bound_nonneg : ∀ t, 0 ≤ H t

/-- Outgoing regret under the gate on a selected account. The remaining trace inputs are
its endpoint weights, the averaged penalty cap, and the realized one-step movement budget. -/
theorem outgoing_regret_variable_le (x g μ w avg π exit birthCharge H : ℕ → ℝ)
    {a b : ℕ} (hab : a ≤ b) {σ η β B M : ℝ} (hη : 0 < η) (hβ : 0 < β)
    (hσ : |σ| ≤ 1) (hH : ∀ t, 0 ≤ H t) (hM : 0 ≤ M) (hstart : β ≤ w a) (hend : w b ≤ B)
    (hx : ∀ t ∈ Ico a b, |x t| ≤ 1) (hg : ∀ t ∈ Ico a b, |g t| ≤ H t)
    (hprice : ∀ t ∈ Ico a b, 0 ≤ μ (t + 1) ∧ μ (t + 1) ≤ M)
    (heligible : ∀ t ∈ Ico a b, η * (H t + μ (t + 1)) ≤ 1 / 4096)
    (havg : ∀ t ∈ Ico a b, 0 ≤ avg t ∧ avg t ≤ 64 * μ (t + 1) * (1 + 1 / 4096))
    (hexit : ∀ t ∈ Ico a b, 0 ≤ exit t) (hexitSum : (∑ t ∈ Ico a b, exit t) ≤ 1)
    (hpenalty : ∀ t ∈ Ico a b, π t = 64 * μ (t + 1) * (η * |g t| + exit t))
    (hmove : ∀ t ∈ Ico a b,
      μ (t + 1) * |x (t + 1) - x t| ≤ avg t / 4 + birthCharge t)
    (hstep : ∀ t ∈ Ico a b,
      w t * (1 + η * (g t * (x t - σ) + avg t - π t)) ≤ w (t + 1)) :
    outgoingRegret x g μ σ a b ≤
      Real.log (B / β) / η + 72 * η * OutgoingMovement.outgoingEnergy g μ a b +
        72 * M + ∑ t ∈ Ico a b, birthCharge t := by
  have hcap (t : ℕ) (ht : t ∈ Ico a b) :
      |η * (g t * (x t - σ) + avg t - π t)| ≤ 1 / 32 ∧
      η * (g t * (x t - σ) + avg t - π t)^2 ≤ 8 * η * (g t)^2 + (avg t + π t) / 8 := by
    have hηg : η * |g t| ≤ 1 / 4096 := by
      have h₁ := mul_le_mul_of_nonneg_left (hg t ht) hη.le
      nlinarith only [h₁, heligible t ht, mul_nonneg hη.le (hprice t ht).1]
    have hημ : η * μ (t + 1) ≤ 1 / 4096 := by
      nlinarith only [heligible t ht, mul_nonneg hη.le (hH t)]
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

namespace VariableAdmissible

variable [DecidableEq ι] {C : AccountSchedule ι} {μ H : ℕ → ℝ}
  {active : ℕ → Finset ι} {anchor : ι} (A : VariableAdmissible C μ H active anchor)

include A

/-- Only eligible accounts contribute to the average penalty. -/
theorem average_penalty_bound {g : ℕ → ℝ} {t : ℕ} {w : ι → ℝ}
    (S : WeightState (active t) anchor w) (hg : |g t| ≤ H t) :
    0 ≤ C.averagePenalty g μ t w ∧
      C.averagePenalty g μ t w ≤ 64 * μ (t + 1) * (1 + 1 / 4096) := by
  obtain ⟨hp, hsum⟩ := A.base.probability_distribution S
  have hμ := A.base.price_nonneg t
  have hπ0 (i : ι) : 0 ≤ C.penalty g μ t i := by
    unfold AccountSchedule.penalty
    apply mul_nonneg (by positivity)
    exact add_nonneg (mul_nonneg (A.base.rate_pos i).le (abs_nonneg _)) (by split <;> norm_num)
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
          have hgr := mul_le_mul_of_nonneg_left hg (A.base.rate_pos i).le
          have hημ := mul_nonneg (A.base.rate_pos i).le hμ
          split <;> nlinarith only [hη, hgr, hημ]
        · simp [AccountSchedule.probability, S.support i hi]
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Every active account has a uniformly positive multiplicative update factor. -/
theorem factor_bound {g : ℕ → ℝ} {t : ℕ} {w : ι → ℝ} (S : WeightState (active t) anchor w)
    (hg : |g t| ≤ H t) {i : ι} (hi : i ∈ active t) :
    |C.rate i * ((∑ j, C.probability w j * C.loss g μ t j) - C.loss g μ t i)| ≤ 1 / 32 := by
  have hμ := A.base.price_nonneg t
  have hη := A.base.rate_pos i
  have hgate := A.eligible t i hi
  have hηg : C.rate i * |g t| ≤ 1 / 4096 := by
    nlinarith only [hgate, mul_le_mul_of_nonneg_left hg hη.le, mul_nonneg hη.le hμ]
  have hημ : C.rate i * μ (t + 1) ≤ 1 / 4096 := by
    nlinarith only [hgate, mul_nonneg hη.le (A.score_bound_nonneg t)]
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
    linarith [abs_sub (C.prediction w) (C.sign i), A.base.sign_bound i, A.base.prediction_bound S]
  rw [C.loss_gap]
  rw [add_sub_assoc]
  exact (GatedProdMovement.gate_bounds hμ hη.le (abs_nonneg _) hηg hημ hpay
    (A.average_penalty_bound S hg) hpi).1

/-- Positive weights stay positive in the multiplicative stage. -/
theorem update_pos {g : ℕ → ℝ} {t : ℕ} {w : ι → ℝ} (S : WeightState (active t) anchor w)
    (hg : |g t| ≤ H t) (i : ι) (hi : 0 < w i) : 0 < C.update g μ t w i := by
  have ha : i ∈ active t := by
    by_cases ha : i ∈ active t
    · exact ha
    · exact False.elim ((ne_of_gt hi) (S.support i ha))
  have hf := (abs_le.mp (A.factor_bound S hg ha)).1
  exact mul_pos hi (by linarith only [hf])

/-- The multiplicative stage preserves nonnegative weights, including inactive zeros. -/
theorem update_nonneg {g : ℕ → ℝ} {t : ℕ} {w : ι → ℝ} (S : WeightState (active t) anchor w)
    (hg : |g t| ≤ H t) (i : ι) : 0 ≤ C.update g μ t w i := by
  rcases (S.nonneg i).eq_or_lt with hz | hp
  · simp [AccountSchedule.update, ← hz]
  · exact (A.update_pos S hg i hp).le

/-- The stipulated account lifetimes are respected throughout the recursion. -/
theorem weight_state (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t) (t : ℕ) :
    WeightState (active t) anchor (C.weight g μ t) := by
  induction t with
  | zero =>
      constructor
      · intro i
        exact add_nonneg (A.base.initial_nonneg i) (A.base.birth_nonneg 0 i)
      · intro i hi
        simp [AccountSchedule.weight, A.base.initial_support i hi, A.base.birth_support 0 i hi]
      · exact add_pos_of_pos_of_nonneg A.base.anchor_initial (A.base.birth_nonneg 0 anchor)
  | succ t S =>
      let w := C.weight g μ t
      let w' := C.update g μ t w
      have hnn : ∀ i, 0 ≤ w' i := A.update_nonneg S (hg t)
      constructor
      · intro i
        change 0 ≤ C.transfer t w' i + C.birth (t + 1) i
        unfold AccountSchedule.transfer
        split
        · simpa using A.base.birth_nonneg (t + 1) i
        · exact add_nonneg (add_nonneg (hnn i) (Finset.sum_nonneg (fun j _ ↦ hnn j)))
            (A.base.birth_nonneg (t + 1) i)
      · intro i hi
        change C.transfer t w' i + C.birth (t + 1) i = 0
        rw [A.base.birth_support (t + 1) i hi, add_zero]
        unfold AccountSchedule.transfer
        by_cases hret : i ∈ C.retired t
        · simp [hret]
        · rw [if_neg hret]
          have hold : i ∉ active t := fun h ↦ hi (A.base.survive_active t i h hret)
          have hzero : w' i = 0 := by simp [w', w, AccountSchedule.update, S.support i hold]
          rw [hzero, zero_add]
          apply Finset.sum_eq_zero
          intro j hj
          obtain ⟨hjr, hji⟩ := Finset.mem_filter.mp hj
          exact False.elim (hi (hji ▸ A.base.seed_active t j hjr))
      · have hsurv := C.update_le_weight_of_survives (A.base.anchor_survives t) hnn
          (A.base.birth_nonneg (t + 1) anchor)
        exact (A.update_pos S (hg t) anchor S.anchor_pos).trans_le hsurv

/-- The post-update state retains the same support and the positive permanent anchor. -/
theorem updated_state (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t) (t : ℕ) :
    WeightState (active t) anchor (C.update g μ t (C.weight g μ t)) := by
  have S := A.weight_state g hg t
  refine ⟨A.update_nonneg S (hg t), ?_, A.update_pos S (hg t) anchor S.anchor_pos⟩
  intro i hi
  simp [AccountSchedule.update, S.support i hi]

/-- The post-retirement state already satisfies the support condition for the next round. -/
theorem pre_birth_state (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t) (t : ℕ) :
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
    rwa [A.base.birth_support (t + 1) i hi, add_zero] at hs
  · change 0 < C.transfer t w' anchor
    rw [AccountSchedule.transfer, if_neg (A.base.anchor_survives t)]
    exact add_pos_of_pos_of_nonneg S.anchor_pos (Finset.sum_nonneg (fun j _ ↦ S.nonneg j))


/-- One actual update is paid for by its average surcharge and its next-round births. -/
theorem step_movement (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t) (t : ℕ) :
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
  have hZ₀ : 0 < Z₀ := A.base.normalizer_pos S
  have hZ₁ : 0 < Z₁ := A.base.normalizer_pos Su
  have hZ₂ : 0 < Z₂ := A.base.normalizer_pos Sr
  have hZ₃ := A.base.normalizer_pos Sn
  obtain ⟨hp₀, hsum₀⟩ := A.base.probability_distribution S
  obtain ⟨hp₂, hsum₂⟩ := A.base.probability_distribution Sr
  have hη (i : ι) : 0 ≤ η i := by dsimp [η]; split <;> simp [(A.base.rate_pos i).le]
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
      nlinarith only [A.eligible t i hi, mul_nonneg (A.base.rate_pos i).le (A.score_bound_nonneg t)]
    · simp [η, hi]
  have hpay (i : ι) : |payoff i| ≤ 2 * |g t| := by
    dsimp only [payoff]
    rw [abs_mul, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith [abs_sub (C.prediction w) (C.sign i), A.base.sign_bound i, A.base.prediction_bound S]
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
    div_nonneg (mul_nonneg (Finset.sum_nonneg (fun j _ ↦ Su.nonneg j))
      (A.base.rate_pos i).le) hZ₁.le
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
        (fun j _ ↦ Su.nonneg j) (fun j hj ↦ A.base.seed_rate t j hj)
  have hp₁a : 0 < p₁ anchor := div_pos (mul_pos Su.anchor_pos (A.base.rate_pos anchor)) hZ₁
  have hp₁ := (A.base.probability_distribution Su).1
  have hretirePos : 0 < ∑ i, if i ∈ C.retired t then 0 else p₁ i + transfer i := by
    let mass := fun i ↦ if i ∈ C.retired t then 0 else p₁ i + transfer i
    have ha : 0 < mass anchor := by
      simp only [mass, if_neg (A.base.anchor_survives t)]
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
    div_nonneg (mul_nonneg (A.base.birth_nonneg (t + 1) i) (A.base.rate_pos i).le) hZ₂.le
  have hbirth (i : ι) : p₃ i = (p₂ i + addition i) / (1 + ∑ j, addition j) :=
    C.probability_birth wr (C.birth (t + 1)) addition hZ₂.ne' hZ₃.ne' hsum₂ (fun _ ↦ rfl) i
  exact staged_movement_budget p₀ p₁ p₂ p₃ η payoff π transfer addition C.sign (C.retired t)
    (A.base.price_nonneg t) (abs_nonneg _) hη hp₀ hsum₀ hp₂ hsum₂ A.base.sign_bound
    hgate hpay havg (fun _ ↦ rfl) hfactor hu htr hbudget hretirePos hretire hadd hbirth

/-- Pre-birth mass is the original mass plus previous births, including the current round's. -/
theorem pre_birth_total (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t) (t : ℕ) :
    (∑ i, C.preBirthWeight g μ t i) = (∑ i, C.initial i) +
      (∑ s ∈ range (t + 1), ∑ i, C.birth s i) := by
  unfold AccountSchedule.preBirthWeight
  rw [C.total_transfer t _ (A.base.seed_survives t),
    C.total_update g μ t (C.weight g μ t) (A.base.normalizer_pos (A.weight_state g hg t)).ne']
  exact C.total_weight g μ t (fun s _ ↦ (A.base.normalizer_pos (A.weight_state g hg s)).ne')
    (fun s _ ↦ A.base.seed_survives s)

/-- A floor on rates and one unit of initial weight convert a birth mass budget to movement. -/
theorem birth_cost_le (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t) (t : ℕ)
    {ηmin budget : ℝ} (hηmin : 0 < ηmin) (hrate : ∀ i, ηmin ≤ C.rate i)
    (hinit : 1 ≤ ∑ i, C.initial i) (hbudget : 0 ≤ budget)
    (hweighted : 2 * μ (t + 1) * (∑ i, C.birth (t + 1) i * C.rate i) ≤ budget * ηmin) :
    C.birthCost g μ t ≤ budget := by
  have S := A.pre_birth_state g hg t
  have hmass : 1 ≤ ∑ i, C.preBirthWeight g μ t i := by
    rw [A.pre_birth_total g hg t]
    have hnew : 0 ≤ ∑ s ∈ range (t + 1), ∑ i, C.birth s i :=
      Finset.sum_nonneg (fun s _ ↦ Finset.sum_nonneg (fun i _ ↦ A.base.birth_nonneg s i))
    linarith
  have hZ : ηmin ≤ ∑ j, C.preBirthWeight g μ t j * C.rate j := by
    calc
      _ = 1 * ηmin := by ring
      _ ≤ (∑ i, C.preBirthWeight g μ t i) * ηmin := mul_le_mul_of_nonneg_right hmass hηmin.le
      _ = ∑ i, C.preBirthWeight g μ t i * ηmin := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hrate i) (S.nonneg i))
  unfold AccountSchedule.birthCost
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact (div_le_iff₀ (A.base.normalizer_pos S)).2
    (hweighted.trans (mul_le_mul_of_nonneg_left hZ hbudget))


/-- The new weight is at least its fresh birth, since all transferred weights are nonnegative. -/
theorem birth_le_weight (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t) (t : ℕ) (i : ι) :
    C.birth t i ≤ C.weight g μ t i := by
  cases t with
  | zero =>
      change C.birth 0 i ≤ C.initial i + C.birth 0 i
      linarith [A.base.initial_nonneg i]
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
theorem schedule_interval_regret (g birthCharge : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t)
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
      Real.log (B / β) / C.rate i + 72 * C.rate i * OutgoingMovement.outgoingEnergy g μ a b +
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
      (fun s _ ↦ (A.base.normalizer_pos (A.weight_state g hg s)).ne')
      (fun s _ j hj ↦ A.base.seed_survives s j hj)
    have hm := C.total_update g μ t (C.weight g μ t) (A.base.normalizer_pos S).ne'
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
      (A.update_nonneg (A.weight_state g hg t) (hg t)) (A.base.birth_nonneg (t + 1) i)
  exact outgoing_regret_variable_le (fun t ↦ C.prediction (C.weight g μ t)) g μ w avg π exit
    birthCharge H hab.le (A.base.rate_pos i) hβ (A.base.sign_bound i)
    A.score_bound_nonneg hM hstart hend
    (fun t _ ↦ A.base.prediction_bound (A.weight_state g hg t)) (fun t _ ↦ hg t)
    (fun t ht ↦ ⟨A.base.price_nonneg t, hprice t ht⟩) (fun t ht ↦ A.eligible t i (hactive t ht))
    (fun t _ ↦ A.average_penalty_bound (A.weight_state g hg t) (hg t)) (fun t _ ↦ hexit t)
    hexitSum (fun _ _ ↦ rfl) hmove (fun t ht ↦ by simpa only [C.loss_gap] using hstep t ht)

/-- The interval bound on the deterministic run with the concrete birth movement charge. -/
theorem schedule_interval_regret_actual (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t)
    {a b : ℕ} (hab : a < b) {i : ι} {β B M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    (hbirth : β ≤ C.birth a i)
    (hcap : (∑ j, C.initial j) + (∑ s ∈ range b, ∑ j, C.birth s j) ≤ B)
    (hactive : ∀ t ∈ Ico a b, i ∈ active t)
    (hsurvive : ∀ t ∈ Ico a b, t + 1 < b → i ∉ C.retired t)
    (hprice : ∀ t ∈ Ico a b, μ (t + 1) ≤ M) :
    outgoingRegret (fun t ↦ C.prediction (C.weight g μ t)) g μ (C.sign i) a b ≤
      Real.log (B / β) / C.rate i + 72 * C.rate i * OutgoingMovement.outgoingEnergy g μ a b +
        72 * M + ∑ t ∈ Ico a b, C.birthCost g μ t :=
  A.schedule_interval_regret g (C.birthCost g μ) hg hab hβ hM hbirth hcap hactive hsurvive hprice
    (fun t _ ↦ A.step_movement g hg t)


end VariableAdmissible

/-- A price used for account admission only. A base cap of one yields the desired gate. -/
def gatingPrice (H μ : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0 else H (s - 1) + μ s - 1

@[simp] theorem gatingPrice_succ (H μ : ℕ → ℝ) (t : ℕ) :
    gatingPrice H μ (t + 1) = H t + μ (t + 1) - 1 := by
  simp [gatingPrice]

/-- The finite window-account schedule uses the effective gate and the fixed unit grid. -/
def prescribed (T : ℕ) (H μ : ℕ → ℝ) : AccountSchedule (Account T (gridEnd T)) :=
  schedule T (gridEnd T) 1 (birthWeight T) (gatingPrice H μ)

private def trim (T : ℕ) (g : ℕ → ℝ) (t : ℕ) : ℝ := if t ≤ T then g t else 0

/-- One causal action rule computed entirely from the caps, prices, and observed scores. -/
def policy (T : ℕ) (H μ : ℕ → ℝ) : LocalMovement.Policy :=
  fun g t ↦ (prescribed T H μ).prediction ((prescribed T H μ).weight (trim T g) μ t)

/-- The horizon grid remains wide enough when the maximum score cap is linear in the horizon. -/
theorem variable_grid_span (T : ℕ) :
    ((T : ℝ) + 3) * ((T : ℝ) + 1 + auxiliaryCap T) ≤ (2 : ℝ) ^ gridEnd T := by
  let R : ℝ := (2 : ℝ) ^ height T
  have hR : 1 ≤ R := by dsimp [R]; exact one_le_pow₀ (by norm_num)
  have hT : (T : ℝ) + 3 ≤ R := height_horizon T
  have hR₃ : R ≤ R ^ 3 := by
    calc
      R = R ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hR (by norm_num)
  have hsum : (T : ℝ) + 1 + auxiliaryCap T ≤ 17 * R ^ 3 := by
    change (T : ℝ) + 1 + 16 * R ^ 3 ≤ _
    linarith
  have hsum0 : 0 ≤ (T : ℝ) + 1 + auxiliaryCap T := by unfold auxiliaryCap; positivity
  have hpow : (2 : ℝ) ^ gridEnd T = 64 * R ^ 4 := by
    simp only [gridEnd, pow_add, mul_comm 4 (height T), pow_mul]
    change R ^ 4 * (2 : ℝ) ^ 6 = 64 * R ^ 4
    ring
  calc
    _ ≤ R * (17 * R ^ 3) := mul_le_mul hT hsum hsum0 (by linarith)
    _ = 17 * R ^ 4 := by ring
    _ ≤ 64 * R ^ 4 := by gcongr; norm_num
    _ = _ := hpow.symm

private theorem seed_gate (T : ℕ) (H μ : ℕ → ℝ)
    (hH : ∀ t, H t ≤ (T : ℝ) + 1) (hμ : ∀ t, μ (t + 1) ≤ auxiliaryCap T) (t : ℕ) :
    gridRate 1 (gridEnd T) * (H t + μ (t + 1)) ≤ 1 / 4096 := by
  let R := (T : ℝ) + 1 + auxiliaryCap T
  have hR : 0 ≤ R := by dsimp [R]; unfold auxiliaryCap; positivity
  have hs : H t + μ (t + 1) ≤ (2 : ℝ) ^ gridEnd T := by
    calc
      _ ≤ R := add_le_add (hH t) (hμ t)
      _ = 1 * R := (one_mul _).symm
      _ ≤ ((T : ℝ) + 3) * R := mul_le_mul_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) T]) hR
      _ ≤ _ := variable_grid_span T
  unfold gridRate
  rw [div_one]
  calc
    _ ≤ ((1 / 4096 : ℝ) / (2 : ℝ) ^ gridEnd T) * (2 : ℝ) ^ gridEnd T :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := div_mul_cancel₀ _ (by positivity)

/-- The concrete static schedule inherits the window-account life-cycle guarantees. -/
theorem prescribed_admissible (T : ℕ) (H μ : ℕ → ℝ)
    (hHmin : ∀ t, 1 ≤ H t) (hHmax : ∀ t, H t ≤ (T : ℝ) + 1)
    (hμ : ∀ t, 0 ≤ μ (t + 1)) (hμcap : ∀ t, μ (t + 1) ≤ auxiliaryCap T) :
    VariableAdmissible (prescribed T H μ) μ H (active T (gridEnd T) 1 (gatingPrice H μ))
      (.inl false) := by
  let ν := gatingPrice H μ
  let C := prescribed T H μ
  let live := active T (gridEnd T) 1 ν
  have hν (t : ℕ) : 0 ≤ ν (t + 1) := by
    change 0 ≤ gatingPrice H μ (t + 1)
    simp only [gatingPrice_succ]
    linarith [hHmin t, hμ t]
  have hsum (t : ℕ) : 1 + ν (t + 1) = H t + μ (t + 1) := by
    change 1 + gatingPrice H μ (t + 1) = _
    rw [gatingPrice_succ]
    ring
  have A : Admissible C ν 1 live (.inl false) :=
    WindowAccounts.admissible (by norm_num) (birthWeight_pos T).le hν
      (fun t ↦ by rw [hsum]; exact seed_gate T H μ hHmax hμcap t)
  have hgate (t : ℕ) (i : Account T (gridEnd T)) (hi : i ∈ live t) :
      C.rate i * (H t + μ (t + 1)) ≤ 1 / 4096 := by
    simpa only [hsum] using A.eligible t i hi
  refine ⟨?_, hgate, fun t ↦ (by norm_num : (0 : ℝ) ≤ 1).trans (hHmin t)⟩
  exact {
    rate_pos := A.rate_pos
    sign_bound := A.sign_bound
    initial_nonneg := A.initial_nonneg
    initial_support := A.initial_support
    birth_nonneg := A.birth_nonneg
    birth_support := A.birth_support
    anchor_initial := A.anchor_initial
    anchor_survives := A.anchor_survives
    survive_active := A.survive_active
    seed_survives := A.seed_survives
    seed_active := A.seed_active
    seed_rate := A.seed_rate
    eligible := fun t i hi ↦ by
      have hh := mul_le_mul_of_nonneg_left (show 0 + μ (t + 1) ≤ H t + μ (t + 1) by
        linarith [hHmin t]) (A.rate_pos i).le
      exact hh.trans (hgate t i hi)
    price_nonneg := hμ
    score_bound_nonneg := le_rfl }

private theorem scheduled_movement (T : ℕ) (H μ : ℕ → ℝ)
    (hHmin : ∀ t, 1 ≤ H t) (hHmax : ∀ t, H t ≤ (T : ℝ) + 1)
    (hμ : ∀ t, 0 ≤ μ (t + 1)) (hμcap : ∀ t, μ (t + 1) ≤ auxiliaryCap T)
    (g : ℕ → ℝ) (hg : ∀ t, |g t| ≤ H t) (t : ℕ) :
    μ (t + 1) * |(prescribed T H μ).prediction ((prescribed T H μ).weight g μ (t + 1)) -
      (prescribed T H μ).prediction ((prescribed T H μ).weight g μ t)| ≤
      (prescribed T H μ).averagePenalty g μ t ((prescribed T H μ).weight g μ t) / 4 +
        1 / ((T : ℝ) + 1) := by
  let C := prescribed T H μ
  let n := gridEnd T
  let β := birthWeight T
  let N : ℝ := Fintype.card (Account T n)
  let budget : ℝ := 1 / ((T : ℝ) + 1)
  let P := prescribed_admissible T H μ hHmin hHmax hμ hμcap
  have hone : (0 : ℝ) < 1 := by norm_num
  have hB : 2 * auxiliaryCap T * (2 : ℝ) ^ n * N * β ≤ budget :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 1)).mpr
      (by simpa only [one_mul] using (birth_budgets T).2)
  have hW : (∑ i, C.birth (t + 1) i * C.rate i) ≤ N * β * gridRate 1 0 :=
    rate_weighted_birth_le (birthWeight_pos T).le hone (t + 1)
  have hr : gridRate 1 0 = gridRate 1 n * (2 : ℝ) ^ n := by
    rw [gridRate, gridRate, pow_zero, div_one, div_mul_cancel₀ _ (by positivity)]
  have hweighted : 2 * μ (t + 1) * (∑ i, C.birth (t + 1) i * C.rate i) ≤
      budget * gridRate 1 n := by
    calc
      _ ≤ 2 * auxiliaryCap T * (N * β * gridRate 1 0) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (hμcap t) (by norm_num)) hW
        · exact sum_nonneg (fun i _ ↦ mul_nonneg (P.base.birth_nonneg _ _) (P.base.rate_pos _).le)
        · unfold auxiliaryCap; positivity
      _ = (2 * auxiliaryCap T * (2 : ℝ) ^ n * N * β) * gridRate 1 n := by rw [hr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (gridRate_pos hone n).le
  have hbc := P.birth_cost_le g hg t (gridRate_pos hone n)
    (fun i ↦ (rate_bounds hone i).1) (by rw [show (∑ i, C.initial i) = 1 from total_initial])
    (by positivity : 0 ≤ budget) hweighted
  exact (P.step_movement g hg t).trans (add_le_add_left hbc _)

private theorem span_from_energy {N L H M Λ V : ℝ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hH : 1 ≤ H) (hM : 0 ≤ M) (hMΛ : M ≤ Λ)
    (hVcap : V ≤ N * H * (H + Λ)) :
    H + M + Real.sqrt (L * V) / L ≤ (N + 2) * (H + Λ) := by
  let Q := N * (H + Λ)
  have hΛ : 0 ≤ Λ := hM.trans hMΛ
  have hL' : 0 < L := by linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hHH : H ≤ Q := by
    calc
      H ≤ H + Λ := by linarith
      _ = 1 * (H + Λ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (by positivity)
  have hs : V ≤ Q ^ 2 := by
    rw [pow_two]
    apply hVcap.trans
    calc
      _ = H * Q := by dsimp [Q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hHH hQ
  have hN' : L ≤ L ^ 2 := by nlinarith [mul_nonneg hL'.le (show 0 ≤ L - 1 by linarith)]
  have hsq : L * V ≤ (Q * L) ^ 2 := by
    rw [mul_pow, mul_comm (Q ^ 2)]
    exact (mul_le_mul_of_nonneg_left hs hL'.le).trans
      (mul_le_mul_of_nonneg_right hN' (sq_nonneg Q))
  have hr : Real.sqrt (L * V) ≤ Q * L :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hQ hL'.le, hsq⟩
  have hr' := (div_le_iff₀ hL').mpr hr
  dsimp [Q] at hr'
  nlinarith only [hr', hMΛ, show 0 ≤ H + Λ by positivity]


private theorem energy_le {T a b : ℕ} {g μ : ℕ → ℝ} {H Λ : ℝ} (hb : b ≤ T)
    (hH : 0 ≤ H) (hΛ : 0 ≤ Λ) (hg : ∀ t, |g t| ≤ H)
    (hμ : ∀ t, μ (t + 1) ≤ Λ) :
    LocalMovement.outgoingEnergy μ g a b ≤ ((T : ℝ) + 1) * H * (H + Λ) := by
  have hc : (Ico a b).card ≤ T + 1 := by
    rw [← card_range (T + 1)]
    apply card_le_card
    intro t ht
    have ht' := (mem_Ico.mp ht).2
    exact mem_range.mpr (by omega)
  calc
    _ ≤ ∑ _t ∈ Ico a b, H * (H + Λ) := by
      apply sum_le_sum
      intro t _
      have hsq := (sq_le_sq₀ (abs_nonneg (g t)) hH).mpr (hg t)
      rw [sq_abs] at hsq
      have hm := mul_le_mul (hμ t) (hg t) (abs_nonneg (g t)) hΛ
      nlinarith only [hsq, hm]
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private theorem cost_affine (price g x : ℕ → ℝ) (a b : ℕ) (u : ℝ) :
    LocalMovement.outgoingCost price g x a b u =
      ((∑ t ∈ Ico a b, g t * x t) +
        ∑ t ∈ Ico a b, price (t + 1) * |x (t + 1) - x t|) -
        (∑ t ∈ Ico a b, g t) * u := by
  simp only [LocalMovement.outgoingCost, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- The scalar outgoing theorem for one policy and a known profile of score caps. -/
structure VariableOutgoingGuarantee (A : LocalMovement.Policy) (μ H : ℕ → ℝ)
    (T : ℕ) (L C : ℝ) : Prop where
  causal : LocalMovement.Causal A
  guarantee : ∀ g : ℕ → ℝ, (∀ t ≤ T, |g t| ≤ H t) →
    (∀ t ≤ T, |A g t| ≤ 1) ∧
    ∀ a b : ℕ, a ≤ b → b ≤ T → ∀ M u : ℝ, 1 ≤ M → |u| ≤ 1 →
      (∀ t ∈ Ico a b, H t + μ (t + 1) ≤ M) →
      LocalMovement.outgoingCost μ g (A g) a b u ≤
        C * (L * M + Real.sqrt (L * LocalMovement.outgoingEnergy μ g a b) + 1)

/-- One causal run pays the local score and outgoing price caps on every interval. -/
theorem variable_outgoing (T : ℕ) (H μ : ℕ → ℝ)
    (hHmin : ∀ t, 1 ≤ H t) (hHmax : ∀ t, H t ≤ (T : ℝ) + 1)
    (hμ : ∀ t, 0 ≤ μ (t + 1)) (hμcap : ∀ t, μ (t + 1) ≤ auxiliaryCap T) :
    VariableOutgoingGuarantee (policy T H μ) μ H T (logBudget T) 8300 := by
  let ν := gatingPrice H μ
  let Hmax := (T : ℝ) + 1
  let Λ := auxiliaryCap T
  let L := logBudget T
  let β := birthWeight T
  let n := gridEnd T
  let C := prescribed T H μ
  have hHmax₁ : 1 ≤ Hmax := by dsimp [Hmax]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hL : 1 ≤ L := by
    have hlev : (1 : ℝ) ≤ levelCount T := by exact_mod_cast levelCount_positive T
    exact hlev.trans (level_le_logBudget T)
  have hβ : 0 < β := birthWeight_pos T
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; unfold auxiliaryCap; positivity
  have P : VariableAdmissible C μ H (active T n 1 ν) (.inl false) :=
    prescribed_admissible T H μ hHmin hHmax hμ hμcap
  refine ⟨?_, ?_⟩
  · intro g g' t hagree
    change C.prediction (C.weight (trim T g) μ t) = C.prediction (C.weight (trim T g') μ t)
    apply congrArg C.prediction
    apply C.weight_depends_on_past t
    intro s hs
    by_cases hst : s ≤ T <;> simp [trim, hst, hagree s hs]
  · intro g hg
    let z := trim T g
    let x := fun t ↦ C.prediction (C.weight z μ t)
    have hz : ∀ t, |z t| ≤ H t := by
      intro t
      by_cases ht : t ≤ T
      · simpa [z, trim, ht] using hg t ht
      · simpa [z, trim, ht] using (by linarith [hHmin t] : 0 ≤ H t)
    have hx (t : ℕ) : |x t| ≤ 1 := P.base.prediction_bound (P.weight_state z hz t)
    refine ⟨fun t _ ↦ hx t, ?_⟩
    intro a b hab hb M u hM hu hm
    let V := LocalMovement.outgoingEnergy μ z a b
    let M' := min M (Hmax + Λ)
    have hM' : 1 ≤ M' := le_min hM (by linarith only [hHmax₁, hΛ])
    have hM'le : M' ≤ Hmax + Λ := min_le_right _ _
    have hM'M : M' ≤ M := min_le_left _ _
    have hlocal (t : ℕ) (ht : t ∈ Ico a b) : H t + μ (t + 1) ≤ M' :=
      le_min (hm t ht) (add_le_add (hHmax t) (hμcap t))
    have hml (t : ℕ) (ht : t ∈ Ico a b) : μ (t + 1) ≤ M' - 1 := by
      linarith only [hlocal t ht, hHmin t]
    have hV : 0 ≤ V := Finset.sum_nonneg (fun t _ ↦
      add_nonneg (sq_nonneg _) (mul_nonneg (hμ t) (abs_nonneg _)))
    have hVcap := energy_le hb (by linarith only [hHmax₁] : 0 ≤ Hmax) hΛ
      (fun t ↦ (hz t).trans (hHmax t)) hμcap (a := a)
    have hspan := span_from_energy (N := Hmax) hHmax₁ hL hHmax₁ hΛ (le_refl Λ) hVcap
    have hspan' : (1 : ℝ) + (M' - 1) + Real.sqrt (L * V) / L ≤ 1 * (2 : ℝ) ^ n := by
      calc
        _ ≤ Hmax + Λ + Real.sqrt (L * V) / L := by
          rw [show (1 : ℝ) + (M' - 1) = M' by ring]
          exact add_le_add_right hM'le _
        _ ≤ (Hmax + 2) * (Hmax + Λ) := hspan
        _ ≤ _ := by
          have hN : Hmax + 2 = (T : ℝ) + 3 := by dsimp [Hmax]; ring
          rw [hN, one_mul]
          exact variable_grid_span T
    have hsRaw : ∀ side : Bool, LocalMovement.outgoingCost μ z x a b (WindowAccounts.sign side) ≤
        8300 * (L * M' + Real.sqrt (L * V) + 1) := by
      intro side
      rcases hab.eq_or_lt with he | hlt
      · subst b
        simpa [LocalMovement.outgoingCost, LocalMovement.outgoingEnergy, V] using
          (show 0 ≤ (8300 : ℝ) * (L * M' + 1) by positivity)
      obtain ⟨j, hj, hjpos, hjGate, htuned⟩ := eligible_grid_rate n hL
        (le_refl (1 : ℝ)) (sub_nonneg.mpr hM') hV hspan'
      have hGate : ∀ t ∈ Icc a (b - 1), gridRate 1 j * (1 + ν (t + 1)) ≤ 1 / 4096 := by
        intro t ht
        have hh := mem_Icc.mp ht
        have hs : 1 + ν (t + 1) = H t + μ (t + 1) := by
          change 1 + gatingPrice H μ (t + 1) = _
          rw [gatingPrice_succ]
          ring
        have hgM : 1 + ν (t + 1) ≤ 1 + (M' - 1) := by
          rw [hs]
          linarith only [hlocal t (mem_Ico.mpr (by omega))]
        exact (mul_le_mul_of_nonneg_left hgM hjpos.le).trans hjGate
      have ha : a ≤ T := hlt.le.trans hb
      have hb' : b - 1 ≤ T := (Nat.sub_le _ _).trans hb
      let i := comparatorAccount ha hb' hj side
      have hbirth_eq : C.birth a i = β := comparator_birth ha hb' hj side (by omega) hGate
      have hbirth : β ≤ C.birth a i := hbirth_eq.ge
      have htcap : (∑ j, C.initial j) + (∑ s ∈ range b, ∑ j, C.birth s j) ≤ 2 := by
        rw [show (∑ j, C.initial j) = 1 from total_initial]
        have hh := sum_le_sum (s := range b) (fun t _ ↦
          birth_mass_le (T := T) (n := n) (μ := ν) (H := 1) hβ.le t)
        simp only [sum_const, card_range, nsmul_eq_mul] at hh
        have hbR : (b : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast (show b ≤ T + 1 by omega)
        have hhi := (mul_le_mul_of_nonneg_right hbR
          (show 0 ≤ (Fintype.card (Account T n) : ℝ) * β by positivity)).trans
            (by simpa only [mul_assoc] using (birth_budgets T).1)
        have hbirths : (∑ s ∈ range b, ∑ j, C.birth s j) ≤ 1 := hh.trans hhi
        linarith only [hbirths]
      have hcomp := P.schedule_interval_regret z (fun _ ↦ 1 / ((T : ℝ) + 1)) hz
        hlt hβ (sub_nonneg.mpr hM') hbirth htcap
        (fun t ht ↦ comparator_active ha hb' hj side (by omega) hGate
          (mem_Icc.mpr (by have := mem_Ico.mp ht; omega)))
        (fun t _ hs ↦ mt (comparator_retired_iff ha hb' hj side t).mp (by omega))
        hml (fun t _ ↦ scheduled_movement T H μ hHmin hHmax hμ hμcap z hz t)
      have hsign : C.sign i = WindowAccounts.sign side := comparator_sign ha hb' hj side
      have hrate : C.rate i = gridRate 1 j := comparator_rate ha hb' hj side
      rw [hsign, hrate] at hcomp
      have hrough : LocalMovement.outgoingCost μ z x a b (WindowAccounts.sign side) ≤
          L / gridRate 1 j + 72 * gridRate 1 j * V + 72 * (M' - 1) + 1 := by
        have hcard : (Ico a b).card ≤ T + 1 := by
          rw [← card_range (T + 1)]
          exact card_le_card fun t ht ↦ mem_range.mpr (by have := (mem_Ico.mp ht).2; omega)
        have hsum : (∑ _t ∈ Ico a b, 1 / ((T : ℝ) + 1)) ≤ 1 := by
          simp only [sum_const, nsmul_eq_mul]
          rw [mul_one_div, div_le_iff₀ (by positivity), one_mul]
          exact_mod_cast hcard
        have hlog : Real.log (2 / β) / gridRate 1 j ≤ L / gridRate 1 j :=
          div_le_div_of_nonneg_right (log_of_birthWeight_le T) hjpos.le
        have hcomp' : LocalMovement.outgoingCost μ z x a b (WindowAccounts.sign side) ≤
            Real.log (2 / β) / gridRate 1 j + 72 * gridRate 1 j * V +
              72 * (M' - 1) + ∑ _t ∈ Ico a b, 1 / ((T : ℝ) + 1) := by
          simpa only [OutgoingMovement.outgoingRegret, Finset.sum_add_distrib, x, V,
            LocalMovement.outgoingCost, LocalMovement.outgoingEnergy,
            OutgoingMovement.outgoingEnergy] using hcomp
        exact hcomp'.trans (by linarith only [hlog, hsum])
      have htarget : L / gridRate 1 j + 72 * gridRate 1 j * V + 72 * (M' - 1) + 1 ≤
          8300 * (L * M' + Real.sqrt (L * V) + 1) := by
        simpa only [gridRate, show (1 : ℝ) + (M' - 1) = M' by ring] using htuned
      exact hrough.trans htarget
    have hzCost : LocalMovement.outgoingCost μ g x a b u =
        LocalMovement.outgoingCost μ z x a b u := by
      unfold LocalMovement.outgoingCost
      congr 1
      apply sum_congr rfl
      intro t ht
      simp [z, trim, ((mem_Ico.mp ht).2.le.trans hb)]
    have hzEnergy : LocalMovement.outgoingEnergy μ g a b = V := by
      change (∑ t ∈ Ico a b, _) = ∑ t ∈ Ico a b, _
      apply sum_congr rfl
      intro t ht
      simp [z, trim, ((mem_Ico.mp ht).2.le.trans hb)]
    change LocalMovement.outgoingCost μ g x a b u ≤ _
    rw [hzCost, hzEnergy]
    have hcentral := interpolate_signs (cost_affine μ z x a b) hu
      (by simpa [WindowAccounts.sign] using hsRaw false)
      (by simpa [WindowAccounts.sign] using hsRaw true)
    refine hcentral.trans ?_
    gcongr

#print axioms variable_outgoing

#print axioms VariableAdmissible.weight_state
#print axioms VariableAdmissible.step_movement
#print axioms VariableAdmissible.schedule_interval_regret_actual

end

end MovementRegret.VariableOutgoing
