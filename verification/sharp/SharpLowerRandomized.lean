import PriceTiming
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The hard prefix for a randomized scalar learner

Time starts at zero. The action at time `t` sees precisely the preceding slopes.
All actions may depend on the announced schedule, held fixed when the learner
is quantified. A single random seed in an arbitrary probability space supplies
the learner's random choices. Pair and prefix scores below integrate the actual
linear loss differences against the better endpoint and the actual movement costs.
-/

namespace CSC2421.SharpLowerRandomized

open MeasureTheory Finset CSC2421.PriceTiming
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The history type rules out seeing the current slope before choosing an action. -/
structure Policy (Ω : Type*) [MeasurableSpace Ω] where
  play : (t : ℕ) → (Fin t → ℝ) → Ω → ℝ
  measurable : ∀ t h, Measurable (play t h)
  feasible : ∀ t h ω, |play t h ω| ≤ 1

def slope (b : Bool) : ℝ := if b then 1 else -1

def position (A : Policy Ω) (b : Bool) (t : ℕ) : Ω → ℝ :=
  A.play t (fun _ ↦ slope b)

def gap (A : Policy Ω) (b : Bool) (t : ℕ) (ω : Ω) : ℝ :=
  1 + slope b * position A b t ω

def move (A : Policy Ω) (b : Bool) (t : ℕ) (ω : Ω) : ℝ :=
  |position A b t ω - position A b (t - 1) ω|

def pairRegret (A : Policy Ω) (b : Bool) (m t : ℕ) (ω : Ω) : ℝ :=
  pairScore (twoTierPrice m) (fun j ↦ gap A b j ω) (fun j ↦ move A b j ω) t

def prefixRegret (A : Policy Ω) (b : Bool) (m N : ℕ) (ω : Ω) : ℝ :=
  fullScore (twoTierPrice m) (fun j ↦ gap A b j ω) (fun j ↦ move A b j ω) N

private theorem pos_integrable (A : Policy Ω) (b : Bool) (t : ℕ) :
    Integrable (position A b t) μ :=
  (integrable_const (1 : ℝ)).mono' (A.measurable _ _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using A.feasible t _ ω)

theorem endpoint_minimizes (b : Bool) {u : ℝ} (hu : |u| ≤ 1) :
    slope b * (-slope b) ≤ slope b * u := by
  cases b <;> simp [slope] <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]

theorem gap_eq_loss_difference (A : Policy Ω) (b : Bool) (t : ℕ) (ω : Ω) :
    gap A b t ω = slope b * position A b t ω - slope b * (-slope b) := by
  cases b <;> simp [gap, slope] <;> ring

private theorem gap_integrable (A : Policy Ω) (b : Bool) (t : ℕ) :
    Integrable (gap A b t) μ :=
  (integrable_const (1 : ℝ)).add ((pos_integrable μ A b t).const_mul (slope b))

private theorem move_integrable (A : Policy Ω) (b : Bool) (t : ℕ) :
    Integrable (move A b t) μ := ((pos_integrable μ A b t).sub (pos_integrable μ A b _)).abs

theorem initial_sign (A : Policy Ω) : ∃ b, 1 ≤ ∫ ω, gap A b 0 ω ∂μ := by
  have h : position A false 0 = position A true 0 := by
    exact congrArg (A.play 0) (Subsingleton.elim _ _)
  have hi (b) : (∫ ω, gap A b 0 ω ∂μ) = 1 + slope b * ∫ ω, position A true 0 ω ∂μ := by
    unfold gap
    rw [integral_add (integrable_const (1 : ℝ)) ((pos_integrable μ A b 0).const_mul _),
      integral_const_mul]
    cases b <;> simp [h]
  by_cases hx : 0 ≤ ∫ ω, position A true 0 ω ∂μ
  · exact ⟨true, by rw [hi]; simp [slope, hx]⟩
  · exact ⟨false, by rw [hi]; simp [slope]; linarith⟩

omit [IsProbabilityMeasure μ] in
theorem expected_gap_nonneg (A : Policy Ω) (b : Bool) (t : ℕ) :
    0 ≤ ∫ ω, gap A b t ω ∂μ := by
  apply integral_nonneg
  intro ω
  rw [gap_eq_loss_difference]
  exact sub_nonneg.mpr (endpoint_minimizes b (A.feasible _ _ _))

theorem mean_gap_distance (A : Policy Ω) (b : Bool) (t : ℕ) :
    |(∫ ω, gap A b t ω ∂μ) - ∫ ω, gap A b (t-1) ω ∂μ| ≤ ∫ ω, move A b t ω ∂μ := by
  rw [← integral_sub (gap_integrable μ A b t) (gap_integrable μ A b (t-1))]
  have h := norm_integral_le_integral_norm (μ := μ)
    (fun ω ↦ gap A b t ω - gap A b (t-1) ω)
  simp only [Real.norm_eq_abs] at h
  convert h using 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ω
  cases b <;> simp [gap, slope, move]
  rw [abs_sub_comm]
  congr 1
  ring

theorem pair_expected (A : Policy Ω) (b : Bool) (m t : ℕ) :
    (∫ ω, pairRegret A b m t ω ∂μ) =
      pairScore (twoTierPrice m) (fun j ↦ ∫ ω, gap A b j ω ∂μ)
        (fun j ↦ ∫ ω, move A b j ω ∂μ) t := by
  unfold pairRegret pairScore
  simp only []
  rw [integral_add ((gap_integrable μ A b (t-1)).add'' (gap_integrable μ A b t))
    ((move_integrable μ A b _).const_mul _), integral_add (gap_integrable μ A b _)
      (gap_integrable μ A b _), integral_const_mul]

theorem prefix_expected (A : Policy Ω) (b : Bool) (m N : ℕ) :
    (∫ ω, prefixRegret A b m N ω ∂μ) =
      fullScore (twoTierPrice m) (fun j ↦ ∫ ω, gap A b j ω ∂μ)
        (fun j ↦ ∫ ω, move A b j ω ∂μ) N := by
  unfold prefixRegret fullScore
  simp only []
  rw [integral_add (integrable_finset_sum (range N) (fun i _ ↦ gap_integrable μ A b i))
    (integrable_finset_sum (Ioc 0 (N-1)) (fun i _ ↦ (move_integrable μ A b i).const_mul (twoTierPrice m i)))]
  rw [integral_finset_sum _ (fun i _ ↦ gap_integrable μ A b i),
    integral_finset_sum _ (fun i _ ↦ (move_integrable μ A b i).const_mul _)]
  simp only [integral_const_mul]

/-- The sign is fixed before sampling the seed. A deterministic pair or prefix witnesses
the lower bound relative to the explicit fresh-start ceilings 4 and 4mq. -/
theorem hard_witness (q : ℕ) (hq : 2 ≤ q) (A : Policy Ω) :
    let m := 2 * q ^ 3
    let N := q ^ 2 * m
    ∃ b : Bool,
      (∃ t ∈ Ioc 0 (N - 1), 4 * ((q : ℝ) / 13) < ∫ ω, pairRegret A b m t ω ∂μ) ∨
      4 * (m : ℝ) * (q : ℝ) * ((q : ℝ) / 13) < ∫ ω, prefixRegret A b m N ω ∂μ := by
  dsimp only
  obtain ⟨b, hb⟩ := initial_sign μ A
  refine ⟨b, ?_⟩
  by_contra! h
  obtain ⟨hp, hf⟩ := h
  have hc := simultaneous_factor q hq _ _ (ρ := (q : ℝ)/13) (by positivity) hb
    (fun t _ ↦ expected_gap_nonneg μ A b t) (fun t _ ↦ mean_gap_distance μ A b t)
    (fun t ht ↦ by simpa only [← pair_expected] using hp t ht)
    (by simpa only [← prefix_expected] using hf)
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- The hard prefix fits any horizon at least 64, with q at least T^(1/5)/4. -/
theorem padded_horizon (T : ℕ) (hT : 64 ≤ T) :
    ∃ q : ℕ, 2 ≤ q ∧ 2 * q^5 ≤ T ∧ (T : ℝ) ^ (1/5 : ℝ) ≤ 4 * (q : ℝ) := by
  let P := fun n : ℕ ↦ 2 * n^5 ≤ T
  let q := Nat.findGreatest P T
  have h2 : P 2 := by simpa [P] using hT
  have hq : 2 ≤ q := Nat.le_findGreatest (by omega) h2
  have hfits : P q := Nat.findGreatest_spec (by omega : 2 ≤ T) h2
  have hsize : T < 2 * (q + 1)^5 := by
    by_contra! h
    have hone : 1 ≤ q+1 := by omega
    have hpow : q+1 ≤ (q+1)^5 := Nat.le_self_pow (by decide) _
    have hle : q+1 ≤ T := by omega
    have hcontra : q+1 ≤ q := Nat.le_findGreatest hle (show P (q+1) from h)
    omega
  have hc : (T : ℝ) ≤ (4 * (q : ℝ))^5 := by
    have hsize' : (T : ℝ) ≤ 2 * ((q : ℝ) + 1)^5 := by exact_mod_cast hsize.le
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    calc
      _ ≤ 2 * ((q : ℝ) + 1)^5 := hsize'
      _ ≤ 2 * (2 * (q : ℝ))^5 := by
        gcongr
        linarith
      _ ≤ _ := by nlinarith only [show 0 ≤ (q : ℝ)^5 by positivity]
  refine ⟨q, hq, hfits, ?_⟩
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ T) hc
    (by norm_num : (0 : ℝ) ≤ 1/5)
  have he := Real.pow_rpow_inv_natCast (show (0:ℝ) ≤ 4*(q:ℝ) by positivity)
    (by decide : (5:ℕ) ≠ 0)
  norm_num only [Nat.cast_ofNat, one_div] at he h ⊢
  rwa [he] at h

end
end CSC2421.SharpLowerRandomized
