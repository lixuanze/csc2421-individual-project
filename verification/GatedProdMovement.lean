import Mathlib

/-!
# One-step estimates for gated Prod

These lemmas verify finite account normalization and the constants in the loss and retirement
penalties. Here `gAbs` is the absolute score of the round, `μ` is the price on its outgoing edge,
and `penalty` includes the indicator of retirement. The statements concern one update.
-/

open scoped BigOperators

namespace MovementRegret.GatedProdMovement

variable {ι : Type*} [Fintype ι]

/-- Normalized multiplicative update of the prediction probabilities. -/
noncomputable def reweight (p d : ι → ℝ) (i : ι) : ℝ :=
  p i * (1 + d i) / (1 + ∑ j, p j * d j)

/-- The normalizer contributes at most one extra copy of the raw movement. -/
theorem reweight_l1_le (p d : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hδ : ∀ i, |d i| ≤ 1 / 2) :
    (∑ i, |reweight p d i - p i|) ≤ 4 * ∑ i, p i * |d i| := by
  let S := ∑ i, p i * d i
  let A := ∑ i, p i * |d i|
  have hAS : |S| ≤ A := by
    simpa only [S, A, abs_mul, abs_of_nonneg (hp _)] using
      (Finset.abs_sum_le_sum_abs (f := fun i ↦ p i * d i) Finset.univ)
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (abs_nonneg _)
  have hAhalf : A ≤ 1 / 2 := by
    calc
      A ≤ ∑ i, p i * (1 / 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hδ i) (hp i)
      _ = 1 / 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hS : -(1 / 2) ≤ S := (abs_le.mp (hAS.trans hAhalf)).1
  have hden : 0 < 1 + S := by linarith
  have hentry (i : ι) : |reweight p d i - p i| = p i * |d i - S| / (1 + S) := by
    change |p i * (1 + d i) / (1 + S) - p i| = _
    have hid : p i * (1 + d i) / (1 + S) - p i = p i * (d i - S) / (1 + S) := by
      field_simp; ring
    rw [hid, abs_div, abs_mul, abs_of_nonneg (hp i), abs_of_pos hden]
  calc
    (∑ i, |reweight p d i - p i|) = (∑ i, p i * |d i - S|) / (1 + S) := by
      simp only [hentry, Finset.sum_div]
    _ ≤ (2 * A) / (1 + S) := by
      apply div_le_div_of_nonneg_right _ hden.le
      calc
        (∑ i, p i * |d i - S|) ≤ ∑ i, p i * (|d i| + |S|) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (abs_sub _ _) (hp i)
        _ = A + |S| := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          hsum, one_mul, A]
        _ ≤ 2 * A := by linarith
    _ ≤ 4 * A := by
      apply (div_le_iff₀ hden).2
      nlinarith [mul_nonneg hA (show 0 ≤ S + 1 / 2 by linarith)]

/-- Weight conservation for the unnormalized Prod update. -/
theorem weight_conservation (w η ℓ : ι → ℝ) {avg : ℝ}
    (havg : (∑ i, w i * η i) * avg = ∑ i, w i * η i * ℓ i) :
    (∑ i, w i * (1 + η i * (avg - ℓ i))) = ∑ i, w i := by
  calc
    (∑ i, w i * (1 + η i * (avg - ℓ i))) =
        ∑ i, (w i + (w i * η i * avg - w i * η i * ℓ i)) := by
      congr 1
      funext i
      ring
    _ = ∑ i, w i := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, havg,
        sub_self, add_zero]

/-- The gate keeps each weight multiplier positive and controls the quadratic correction. -/
theorem gate_bounds {μ η gAbs payoff avgPenalty penalty : ℝ} (hμ : 0 ≤ μ) (hη : 0 ≤ η)
    (hg : 0 ≤ gAbs) (hgateG : η * gAbs ≤ 1 / 4096) (hgateM : η * μ ≤ 1 / 4096)
    (hpayoff : |payoff| ≤ 2 * gAbs)
    (havg : 0 ≤ avgPenalty ∧ avgPenalty ≤ 64 * μ * (1 + 1 / 4096))
    (hpen : 0 ≤ penalty ∧ penalty ≤ 64 * μ * (1 + 1 / 4096)) :
    |η * (payoff + (avgPenalty - penalty))| ≤ 1 / 32 ∧
    η * (payoff + (avgPenalty - penalty)) ^ 2 ≤
      8 * η * gAbs ^ 2 + (avgPenalty + penalty) / 8 := by
  let B := 64 * μ * (1 + 1 / 4096)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBη : η * B ≤ (64 : ℝ) * (1 + 1 / 4096) / 4096 := by
    dsimp [B]
    nlinarith only [hgateM]
  have habsB : |avgPenalty - penalty| ≤ B := by
    apply abs_le.mpr
    constructor <;> dsimp [B] <;> linarith [havg.1, havg.2, hpen.1, hpen.2]
  have habsSum : |avgPenalty - penalty| ≤ avgPenalty + penalty := by
    apply abs_le.mpr
    constructor <;> linarith [havg.1, hpen.1]
  have hpayoffSq : payoff ^ 2 ≤ (2 * gAbs) ^ 2 := by
    rw [← sq_abs payoff]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpayoff)
      (add_nonneg (show 0 ≤ 2 * gAbs by positivity) (abs_nonneg payoff))]
  have hdiffSq : (avgPenalty - penalty) ^ 2 ≤ B * (avgPenalty + penalty) := by
    rw [← sq_abs (avgPenalty - penalty), pow_two]
    exact mul_le_mul habsB habsSum (abs_nonneg _) hB
  constructor
  · rw [abs_mul, abs_of_nonneg hη]
    calc
      _ ≤ η * (|payoff| + |avgPenalty - penalty|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hη
      _ ≤ η * (2 * gAbs + B) :=
        mul_le_mul_of_nonneg_left (add_le_add hpayoff habsB) hη
      _ ≤ 1 / 32 := by nlinarith only [hgateG, hBη]
  · have hs : (payoff + (avgPenalty - penalty)) ^ 2 ≤
        2 * payoff ^ 2 + 2 * (avgPenalty - penalty) ^ 2 := by
      nlinarith [sq_nonneg (payoff - (avgPenalty - penalty))]
    have hηB : 2 * η * B ≤ 1 / 8 := by nlinarith only [hBη]
    calc
      _ ≤ η * (2 * payoff ^ 2 + 2 * (avgPenalty - penalty) ^ 2) :=
        mul_le_mul_of_nonneg_left hs hη
      _ ≤ 8 * η * gAbs ^ 2 + (2 * η * B) * (avgPenalty + penalty) := by
        have h := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hpayoffSq (by norm_num : (0 : ℝ) ≤ 2))
            (mul_le_mul_of_nonneg_left hdiffSq (by norm_num : (0 : ℝ) ≤ 2))) hη
        nlinarith only [h]
      _ ≤ 8 * η * gAbs ^ 2 + (avgPenalty + penalty) / 8 := by
        have h := mul_le_mul_of_nonneg_right hηB (add_nonneg havg.1 hpen.1)
        linarith only [h]

/-- The gated multiplier supports the quadratic lower bound used by the log potential. -/
theorem gate_log_lower {d : ℝ} (hd : |d| ≤ 1 / 32) : d - d ^ 2 ≤ Real.log (1 + d) := by
  have hless : |-d| < 1 := by rw [abs_neg]; linarith
  have hTaylor := Real.abs_log_sub_add_sum_range_le hless 2
  have hsum : (∑ i ∈ Finset.range 2, (-d) ^ (i + 1) / ((i : ℝ) + 1)) = -d + d ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum, abs_neg, sub_neg_eq_add] at hTaylor
  have hsmall : |d| ^ 3 / (1 - |d|) ≤ d ^ 2 / 2 := by
    apply (div_le_iff₀ (show 0 < 1 - |d| by linarith)).2
    rw [← sq_abs d]
    have h := mul_le_mul_of_nonneg_left (show |d| ≤ (1 - |d|) / 2 by linarith) (sq_nonneg |d|)
    nlinarith only [h]
  linarith [(abs_le.mp (hTaylor.trans hsmall)).1]

/-- The stability estimate for the priced normalization of the gated update. -/
theorem priced_reweight_le (p η payoff penalty : ι → ℝ) {μ gAbs avgPenalty : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hμ : 0 ≤ μ) (hη : ∀ i, 0 ≤ η i)
    (hgate : ∀ i, μ * η i ≤ 1 / 4096) (hpayoff : ∀ i, |payoff i| ≤ 2 * gAbs)
    (hpen : ∀ i, 0 ≤ penalty i) (havg : avgPenalty = ∑ i, p i * penalty i)
    (hδ : ∀ i, |η i * (payoff i + (avgPenalty - penalty i))| ≤ 1 / 2) :
    μ * (∑ i, |reweight p (fun j ↦ η j * (payoff j + (avgPenalty - penalty j))) i - p i|) ≤
      8 * μ * gAbs * (∑ i, p i * η i) + 8 / 4096 * avgPenalty := by
  let d := fun i ↦ η i * (payoff i + (avgPenalty - penalty i))
  have hAvg0 : 0 ≤ avgPenalty := by
    rw [havg]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hpen i)
  have hpoint (i : ι) : μ * |d i| ≤ 2 * μ * gAbs * η i + (avgPenalty + penalty i) / 4096 := by
    have hdiff : |avgPenalty - penalty i| ≤ avgPenalty + penalty i := by
      rw [abs_le]
      constructor <;> linarith [hpen i]
    have htri : |payoff i + (avgPenalty - penalty i)| ≤ 2 * gAbs + (avgPenalty + penalty i) :=
      (abs_add_le _ _).trans (add_le_add (hpayoff i) hdiff)
    have h1 := mul_le_mul_of_nonneg_left htri (mul_nonneg hμ (hη i))
    have h2 := mul_le_mul_of_nonneg_right (hgate i) (add_nonneg hAvg0 (hpen i))
    dsimp [d]
    rw [abs_mul, abs_of_nonneg (hη i)]
    nlinarith only [h1, h2]
  calc
    _ ≤ μ * (4 * ∑ i, p i * |d i|) :=
      mul_le_mul_of_nonneg_left (reweight_l1_le p d hp hsum hδ) hμ
    _ = 4 * ∑ i, p i * (μ * |d i|) := by
      rw [show μ * (4 * ∑ i, p i * |d i|) = 4 * (μ * ∑ i, p i * |d i|) by ring,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ 4 * ∑ i, p i * (2 * μ * gAbs * η i + (avgPenalty + penalty i) / 4096) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpoint i) (hp i)
    _ = _ := by
      have hterm (i : ι) :
          p i * (2 * μ * gAbs * η i + (avgPenalty + penalty i) / 4096) =
          (2 * μ * gAbs) * (p i * η i) +
            (p i * avgPenalty + p i * penalty i) / 4096 := by ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        ← Finset.sum_mul (f := p), hsum, one_mul, ← havg]
      ring

/-- A capped update can at most double the probability of a particular account. -/
theorem reweight_le_two (p d : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hδ : ∀ i, |d i| ≤ 1 / 3) (i : ι) : reweight p d i ≤ 2 * p i := by
  have hS : -(1 / 3) ≤ ∑ j, p j * d j := by
    calc
      -(1 / 3) = ∑ j, p j * (-(1 / 3)) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ j, p j * d j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (abs_le.mp (hδ j)).1 (hp j)
  unfold reweight
  apply (div_le_iff₀ (show 0 < 1 + ∑ j, p j * d j by linarith)).2
  have hpoint := mul_le_mul_of_nonneg_left (abs_le.mp (hδ i)).2 (hp i)
  have hnormal := mul_le_mul_of_nonneg_left hS (hp i)
  nlinarith only [hpoint, hnormal]

/-- The reweighting preserves nonnegativity and total probability. -/
theorem reweight_distribution (p d : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hδ : ∀ i, |d i| ≤ 1 / 2) :
    (∀ i, 0 ≤ reweight p d i) ∧ ∑ i, reweight p d i = 1 := by
  have hS : -(1 / 2) ≤ ∑ j, p j * d j := by
    calc
      -(1 / 2) = ∑ j, p j * (-(1 / 2)) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ j, p j * d j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (abs_le.mp (hδ j)).1 (hp j)
  have hpos : 0 < 1 + ∑ j, p j * d j := by linarith
  constructor
  · intro i
    exact div_nonneg (mul_nonneg (hp i) (by linarith [(abs_le.mp (hδ i)).1])) hpos.le
  · simp only [reweight, ← Finset.sum_div, mul_add, mul_one, Finset.sum_add_distrib, hsum,
      div_self hpos.ne']

/-- If transfer cannot increase raw surviving mass above one, retirement moves twice its mass. -/
theorem retirement_l1 [DecidableEq ι] (p transfer : ι → ℝ) (retired : Finset ι)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (htransfer : ∀ i, 0 ≤ transfer i)
    (hbudget : (∑ i, transfer i) ≤ ∑ i, if i ∈ retired then p i else 0)
    (hpos : 0 < ∑ i, if i ∈ retired then 0 else p i + transfer i) :
    (∑ i, |(if i ∈ retired then 0 else p i + transfer i) /
      (∑ j, if j ∈ retired then 0 else p j + transfer j) - p i|) =
      2 * ∑ i, if i ∈ retired then p i else 0 := by
  let raw := fun i ↦ if i ∈ retired then 0 else p i + transfer i
  let Z := ∑ i, raw i
  have hZpos : 0 < Z := hpos
  have hZ : Z ≤ 1 := by
    calc
      Z ≤ ∑ i, (p i - (if i ∈ retired then p i else 0) + transfer i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ retired
        · simpa [raw, hi] using htransfer i
        · simp [raw, hi]
      _ ≤ 1 := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]; linarith
  have hpoint (i : ι) : |raw i / Z - p i| =
      raw i / Z - p i + 2 * (if i ∈ retired then p i else 0) := by
    by_cases hi : i ∈ retired
    · simp only [raw, if_pos hi, zero_div, zero_sub, abs_neg, abs_of_nonneg (hp i)]
      ring
    · have hinc : p i ≤ raw i / Z := by
        apply (le_div_iff₀ hZpos).2
        have h := mul_le_mul_of_nonneg_left hZ (hp i)
        simp only [raw, if_neg hi]
        linarith [htransfer i]
      simp [hi, abs_of_nonneg (sub_nonneg.mpr hinc)]
  change (∑ i, |raw i / Z - p i|) = _
  simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, hsum, ← Finset.mul_sum]
  change Z / Z - 1 + _ = _
  rw [div_self hZpos.ne', sub_self, zero_add]

/-- The retirement charge is bounded in terms of the account masses before reweighting. -/
theorem priced_retirement_le [DecidableEq ι] (p d transfer : ι → ℝ) (retired : Finset ι)
    {μ : ℝ} (hμ : 0 ≤ μ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hδ : ∀ i, |d i| ≤ 1 / 3) (htransfer : ∀ i, 0 ≤ transfer i)
    (hbudget : (∑ i, transfer i) ≤ ∑ i, if i ∈ retired then reweight p d i else 0)
    (hpos : 0 < ∑ i, if i ∈ retired then 0 else reweight p d i + transfer i) :
    μ * (∑ i, |(if i ∈ retired then 0 else reweight p d i + transfer i) /
      (∑ j, if j ∈ retired then 0 else reweight p d j + transfer j) - reweight p d i|) ≤
      4 * μ * ∑ i, if i ∈ retired then p i else 0 := by
  have hprob := reweight_distribution p d hp hsum fun i ↦ (hδ i).trans (by norm_num)
  rw [retirement_l1 (reweight p d) transfer retired hprob.1 hprob.2 htransfer hbudget hpos]
  have hmass : (∑ i, if i ∈ retired then reweight p d i else 0) ≤
      2 * ∑ i, if i ∈ retired then p i else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ retired
    · simpa only [if_pos hi] using reweight_le_two p d hp hsum hδ i
    · simp [hi]
  have h := mul_le_mul_of_nonneg_left hmass hμ
  linarith only [h]

/-- There is enough of the averaged penalty to pay for normalization and retirement. -/
theorem movement_paid_by_penalty {μ gAbs avgRate exitMass avgPenalty normCost exitCost : ℝ}
    (hμ : 0 ≤ μ) (hg : 0 ≤ gAbs) (hη : 0 ≤ avgRate) (hE : 0 ≤ exitMass)
    (hP : avgPenalty = 64 * μ * (avgRate * gAbs + exitMass))
    (hNorm : normCost ≤ 8 * μ * gAbs * avgRate + 8 / 4096 * avgPenalty)
    (hExit : exitCost ≤ 8 * μ * exitMass) : normCost + exitCost ≤ avgPenalty / 4 := by
  have hP0 : 0 ≤ avgPenalty := by rw [hP]; positivity
  nlinarith only [hP, hP0, hNorm, hExit]

#print axioms reweight_l1_le
#print axioms weight_conservation
#print axioms gate_bounds
#print axioms gate_log_lower
#print axioms priced_reweight_le
#print axioms reweight_le_two
#print axioms reweight_distribution
#print axioms retirement_l1
#print axioms priced_retirement_le
#print axioms movement_paid_by_penalty

end MovementRegret.GatedProdMovement
