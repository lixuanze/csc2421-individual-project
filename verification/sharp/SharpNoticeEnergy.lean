import SharpNoticeQueue

/-! The energy of released vector feedback in the fee-notice learner.
Each batch is dominated by the sum of its source norms. Running the scalar queue
on these norms gives exactly the same release times, including boundary imports. -/

namespace CSC2421.SharpNoticeEnergy

open Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- Replacing the batch sum by the sum of source norms loses no fee information. -/
theorem batch_domination (p : ℕ → ℝ) (h : ℕ → E) (T : ℕ) (hz : p (T + 1) = 0) (t : ℕ) :
    ‖SharpNoticeQueue.gradient p h T hz t‖ ≤
      DelaySchedule.gradient p (fun s ↦ ‖h s‖) T hz t :=
  norm_sum_le _ _

/-- Total energy of the delivered vectors on an arbitrary window. The first sum on the right
uses only its internal edges. Batches imported from before the window, including its initial
round, contribute only to the explicit additive term. -/
theorem internal_energy {p : ℕ → ℝ} {h : ℕ → E} {T a b : ℕ}
    (input : DelaySchedule.BoundedInput p (fun s ↦ ‖h s‖) T) (hab : a ≤ b) (hb : b ≤ T)
    {M : ℝ} (hM : 0 ≤ M) (hLocal : ∀ s ∈ Ioc a b, p s ≤ M) :
    let g := SharpNoticeQueue.gradient p h T input.terminal
    let K : ℝ := DelaySchedule.levelCount T
    (∑ t ∈ Ico a b, (‖g t‖ ^ 2 + (K + 1) * p (t + 1) * ‖g t‖)) ≤
      (3 * K + 2) * ((∑ s ∈ Ioc a b, (‖h s‖ ^ 2 + p s * ‖h s‖)) + 1) +
      2 * K * (K + (K + 1) * M) := by
  dsimp only
  have scalar := DelaySchedule.delay_internal_energy_concrete input hab hb hM hLocal
  simp only [abs_of_nonneg (norm_nonneg _)] at scalar
  refine le_trans (sum_le_sum fun t ht ↦ ?_) scalar
  have hdom := batch_domination p h T input.terminal t
  have hpos := (norm_nonneg _).trans hdom
  rw [abs_of_nonneg hpos]
  have hp := input.nonneg (t + 1) (by have := (mem_Ico.mp ht).2; omega)
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hdom 2)
    (mul_le_mul_of_nonneg_left hdom (mul_nonneg (by positivity) hp))

/-- Scaling the auxiliary input by the inverse of the queue capacity is exact
after the outgoing energy is multiplied by the square of that capacity. -/
theorem scaled_energy [NormedSpace ℝ E] (g : ℕ → E) (p : ℕ → ℝ) {Q : ℝ} (hQ : 0 < Q) (a b : ℕ) :
    Q ^ 2 * (∑ t ∈ Ico a b, (‖Q⁻¹ • g t‖ ^ 2 + p (t+1) * ‖Q⁻¹ • g t‖)) =
      ∑ t ∈ Ico a b, (‖g t‖ ^ 2 + Q * p (t+1) * ‖g t‖) := by
  rw [mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hQ)]
  field_simp [hQ.ne']
  all_goals ring

/-- Converts the exact queue energy estimate into the two logarithmic terms in the
paper. `K` is the number of threshold levels and `L` bounds both logarithmic factors. -/
theorem sqrt_rate {K L M V A : ℝ} (hK : 1 ≤ K) (hKL : K ≤ L) (hM : 0 ≤ M)
    (hV : 0 ≤ V) (hA : 0 ≤ A)
    (he : A ≤ (3*K+2)*(V+1) + 2*K*(K+(K+1)*M)) :
    Real.sqrt (L * A) ≤ 3 * L * Real.sqrt V + 3 * L ^ 2 * (1+M) := by
  have hL := hK.trans hKL
  have hLp : 0 ≤ L := by linarith
  have hKp : 0 ≤ K := by linarith
  have hEL : A ≤ 5*K*V + 9*K^2*(1+M) := by
    have hcoef : 3*K+2 ≤ 5*K := by linarith
    have haux := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ V+1)
    nlinarith only [he, haux, mul_nonneg (sub_nonneg.mpr hK) hKp,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hK) hKp) hM, mul_nonneg (sq_nonneg K) hM]
  let X := L * Real.sqrt V
  let Y := L ^ 2 * (1+M)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have h₁ : L*(5*K*V) ≤ 5*X^2 := by
    calc
      _ ≤ L*(5*L*V) := by gcongr
      _ = _ := by dsimp [X]; rw [mul_pow, Real.sq_sqrt hV]; ring
  have h₂ : L*(9*K^2*(1+M)) ≤ 9*Y^2 := by
    have hLs : L ≤ L^2 := by nlinarith [mul_nonneg hLp (show 0 ≤ L-1 by linarith)]
    have hMs : 1+M ≤ (1+M)^2 := by nlinarith [sq_nonneg M]
    calc
      _ ≤ L^2*(9*L^2*(1+M)^2) := by gcongr
      _ = _ := by dsimp [Y]; ring
  have hsq := Real.sq_sqrt (mul_nonneg hLp hA)
  have hresult : Real.sqrt (L*A) ≤ 3*X+3*Y := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [hsq]
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hEL hLp,
      sq_nonneg X, mul_nonneg hX hY]
  dsimp [X,Y] at hresult
  linarith

/-- Multiplying the auxiliary learner's projected movements and linear losses by `Q`
recovers the delivered linear loss and the movement price with multiplier `Q`. -/
theorem scaled_cost [InnerProductSpace ℝ E] (g y : ℕ → E) (u : E) (p : ℕ → ℝ)
    {Q : ℝ} (hQ : 0 < Q) (a b : ℕ) :
    Q * (∑ t ∈ Ico a b, (inner (𝕜 := ℝ) (Q⁻¹ • g t) (y t - u) +
      p (t+1) * dist (y t) (y (t+1)))) =
      ∑ t ∈ Ico a b, (inner (𝕜 := ℝ) (g t) (y t - u) +
        Q * p (t+1) * dist (y t) (y (t+1))) := by
  rw [mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [real_inner_smul_left]
  field_simp [hQ.ne']
  all_goals ring

/-- Passing the auxiliary score on `g/Q` through the actual queue gives the interval rate
with both logarithmic factors explicit. Here `R` is the original capped linear score and
`A` is the outgoing auxiliary score in normalized units. -/
theorem scaled_interval_bound [NormedSpace ℝ E] {p : ℕ → ℝ} {h : ℕ → E} {T a b : ℕ}
    (input : DelaySchedule.BoundedInput p (fun s ↦ ‖h s‖) T) (hab : a ≤ b) (hb : b ≤ T)
    {M : ℝ} (hM : 0 ≤ M) (hLocal : ∀ s ∈ Ioc a b, p s ≤ M)
    {R A C L : ℝ} (hC : 1 ≤ C) (hKL : (DelaySchedule.levelCount T : ℝ) ≤ L) :
    let K : ℝ := DelaySchedule.levelCount T
    let Q := K+1
    let g := SharpNoticeQueue.gradient p h T input.terminal
    let V := ∑ s ∈ Ioc a b, (‖h s‖ ^ 2 + p s * ‖h s‖)
    let Vaux := ∑ t ∈ Ico a b, (‖Q⁻¹ • g t‖ ^ 2 + p (t+1) * ‖Q⁻¹ • g t‖)
    R ≤ Q*A + 2*K+2 →
    A ≤ C*(L*(1+M) + Real.sqrt (L*Vaux) + 1) →
    R ≤ 12*C*(L^2*(1+M) + L*Real.sqrt V) := by
  intro K Q g V Vaux hR hA
  let Eout := ∑ t ∈ Ico a b, (‖g t‖ ^ 2 + Q * p (t+1) * ‖g t‖)
  have hK : 1 ≤ K := by
    dsimp [K, DelaySchedule.levelCount]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (DelaySchedule.height T)]
  have hL : 1 ≤ L := hK.trans hKL
  have hLp : 0 ≤ L := by linarith
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hV : 0 ≤ V := sum_nonneg fun s hs ↦ add_nonneg (sq_nonneg _)
    (mul_nonneg (input.nonneg s ((mem_Ioc.mp hs).2.trans hb)) (norm_nonneg _))
  have hE : 0 ≤ Eout := by
    refine sum_nonneg fun t ht ↦ add_nonneg (sq_nonneg _) (mul_nonneg ?_ (norm_nonneg _))
    exact mul_nonneg hQ.le (input.nonneg (t+1) (by have := (mem_Ico.mp ht).2; omega))
  have he : Eout ≤ (3*K+2)*(V+1)+2*K*(K+(K+1)*M) := internal_energy input hab hb hM hLocal
  have hs := sqrt_rate hK hKL hM hV hE he
  have heq : Q^2 * Vaux = Eout := scaled_energy g p hQ a b
  have hroot : Q*Real.sqrt (L*Vaux) = Real.sqrt (L*Eout) := by
    rw [← heq, show L*(Q^2*Vaux) = Q^2*(L*Vaux) by ring,
      Real.sqrt_mul (sq_nonneg Q), Real.sqrt_sq hQ.le]
  let B := L^2*(1+M)
  let S := L*Real.sqrt V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hlB : L ≤ B := by
    dsimp [B]; nlinarith only [mul_nonneg hLp (sub_nonneg.mpr hL), mul_nonneg (sq_nonneg L) hM]
  have hQ2 : Q ≤ 2*L := by dsimp [Q]; linarith
  have hQB : Q*L*(1+M) ≤ 2*B := by
    calc
      _ ≤ (2*L)*L*(1+M) := by gcongr
      _ = _ := by dsimp [B]; ring
  have hout : Q*A ≤ C*(Q*L*(1+M) + Q*Real.sqrt (L*Vaux) + Q) := by
    calc
      _ ≤ Q*(C*(L*(1+M) + Real.sqrt (L*Vaux) + 1)) := mul_le_mul_of_nonneg_left hA hQ.le
      _ = _ := by ring
  rw [hroot] at hout
  have hsum : Q*L*(1+M) + Real.sqrt (L*Eout) + Q ≤ 7*B+3*S := by
    have hrt : Real.sqrt (L*Eout) ≤ 3*S+3*B := by
      calc
        _ ≤ _ := hs
        _ = _ := by dsimp [S,B]; ring
    linarith
  have hp := hout.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
  change R ≤ 12*C*(B+S)
  nlinarith only [hR, hp, hQ2, hlB, show Q = K+1 from rfl,
    mul_nonneg (sub_nonneg.mpr hC) hB, mul_nonneg (show 0 ≤ C by linarith) hS, hB]

/-- The last source index is `T`, so there are `T+1` physical rounds. This bound
also covers a single round without taking the logarithm of one. -/
theorem height_log (T : ℕ) :
    (DelaySchedule.height T : ℝ) ≤ (3 / Real.log 2) * Real.log (2*((T:ℝ)+1)) := by
  let n := T+3
  let H := Real.log (2*((T:ℝ)+1))
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : Real.log 2 ≤ H := by
    apply Real.log_le_log (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  have hnat := Nat.log2_self_le (show n ≠ 0 by dsimp [n]; omega)
  have hr : (2:ℝ)^n.log2 ≤ (n:ℝ) := by exact_mod_cast hnat
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^n.log2) hr
  rw [Real.log_pow] at hl
  have hb : (n : ℝ) ≤ (2*((T:ℝ)+1))^2 := by
    dsimp [n]; push_cast; nlinarith [sq_nonneg (T:ℝ), Nat.cast_nonneg (α := ℝ) T]
  have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hl' := Real.log_le_log hn hb
  rw [Real.log_pow] at hl'
  have ht : (DelaySchedule.height T : ℝ) * Real.log 2 ≤ 3*H := by
    change (((n.log2+1 : ℕ):ℝ)) * Real.log 2 ≤ _
    push_cast
    dsimp only [H] at *
    norm_num at hl'
    nlinarith only [hl, hl', hbase]
  have hdiv := (le_div_iff₀ l2).2 ht
  convert hdiv using 1; ring

theorem level_count_log (T : ℕ) :
    (DelaySchedule.levelCount T : ℝ) ≤ (13 / Real.log 2) * Real.log (2*((T:ℝ)+1)) := by
  have hl := height_log T
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : Real.log 2 ≤ Real.log (2*((T:ℝ)+1)) := by
    apply Real.log_le_log (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  have hunit : 1 ≤ (1 / Real.log 2) * Real.log (2*((T:ℝ)+1)) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ l2, one_mul]
    exact hbase
  simp only [DelaySchedule.levelCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  simp only [div_eq_mul_inv] at hl hunit ⊢
  nlinarith only [hl, hunit]

end

end CSC2421.SharpNoticeEnergy
