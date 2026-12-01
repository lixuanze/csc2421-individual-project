import SharpNoticeBase

/-! One step of the vector mixture. We compare the old and new raw rate-weighted masses,
centering every prediction at the new mixture. This handles a new account, a retirement
to the seed, and a change in the projected prediction in a single comparison. -/
namespace CSC2421.SharpNoticeMotion

open Finset CSC2421.SharpNoticeBase
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T n : ℕ}

def mass (w : Index T n → ℝ) : ℝ := ∑ i, w i * rate i

private theorem weighted_mix (d : Domain E) (g : ℕ → E) (t : ℕ) (w : Index T n → ℝ)
    (hz : 0 < mass w) (z : E) :
    mass w • (mix d g t w-z) = ∑ i, (w i * rate i) • ((points d g t i : E)-z) := by
  rw [smul_sub, mix, smul_sum]
  simp_rw [smul_smul, smul_sub]
  rw [sum_sub_distrib, ← sum_smul]
  congr 1
  apply sum_congr rfl; intro i _
  congr 1
  change mass w * (w i * rate i / mass w) = _
  field_simp [ne_of_gt hz]

private theorem point_move (d : Domain E) (g : ℕ → E) (t : ℕ) (i : Index T n) :
    ‖(points d g (t+1) i:E) - (points d g t i:E)‖ ≤ rate i * ‖g t‖ := by
  cases i with
  | none => simpa only [points,sub_self,norm_zero] using
      (mul_nonneg (rate_pos (none : Index T n)).le (norm_nonneg (g t)))
  | some j =>
    by_cases hj : j.1.val ≤ t
    · exact (account_step d _ t hj (rate_pos (some j : Index T n)) g d.start_mem).1
    · have prev : (accountPoint d j.1.val (rate (some j : Index T n)) g t:E) = d.start := by
        cases t with
        | zero => rfl
        | succ k => simp [accountPoint, show ¬j.1.val ≤ k by omega]
      simp only [points, accountPoint, if_neg hj, prev, sub_self, norm_zero]
      exact mul_nonneg (rate_pos _).le (norm_nonneg _)

/-- Absolute changes in rate-weighted masses and projected drift pay for the new mixture. -/
theorem raw_drift (d : Domain E) (g : ℕ → E) (t : ℕ) (w v : Index T n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : 0 < mass w) (hz' : 0 < mass v)
    (hnew : mix d g (t+1) v ∈ d.X) :
    mass w * ‖mix d g (t+1) v - mix d g t w‖ ≤
      (∑ i, |v i - w i| * rate i) + ∑ i, w i * rate i * (rate i * ‖g t‖) := by
  let z := mix d g (t+1) v
  let y := fun i : Index T n ↦ (points d g t i : E)
  let y' := fun i : Index T n ↦ (points d g (t+1) i : E)
  have canc := weighted_mix d g (t+1) v hz' z
  change mass v • (z-z) = ∑ i, (v i * rate i) • (y' i-z) at canc
  rw [sub_self,smul_zero] at canc
  have eqn : mass w • (mix d g t w-z) =
      (∑ i, ((w i-v i)*rate i) • (y' i-z)) +
        ∑ i, (w i*rate i) • (y i-y' i) := by
    rw [weighted_mix d g t w hz z]
    rw [← sub_zero (∑ i, (w i*rate i) • ((points d g t i:E)-z)), canc,
      ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    change (w i*rate i) • (y i-z) - (v i*rate i) • (y' i-z) = _
    rw [sub_mul, sub_smul]
    simp only [smul_sub]
    abel
  have point (i : Index T n) : ‖y' i-z‖ ≤ 1 := d.diam _ (points d g (t+1) i).property _ hnew
  have h1 : ‖∑ i, ((w i-v i)*rate i) • (y' i-z)‖ ≤ ∑ i, |v i-w i| *rate i := by
    apply (norm_sum_le _ _).trans; apply sum_le_sum; intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (rate_pos _),abs_sub_comm]
    simpa using mul_le_mul_of_nonneg_left (point i) (mul_nonneg (abs_nonneg _) (rate_pos i).le)
  have h2 : ‖∑ i, (w i*rate i) • (y i-y' i)‖ ≤ ∑ i, w i*rate i*(rate i*‖g t‖) := by
    apply (norm_sum_le _ _).trans; apply sum_le_sum; intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw i) (rate_pos i).le),norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (point_move d g t i) (mul_nonneg (hw i) (rate_pos i).le)
  change mass w * ‖z-mix d g t w‖ ≤ _
  rw [norm_sub_rev, ← abs_of_pos hz, ← Real.norm_eq_abs, ← norm_smul, eqn]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private theorem min_rate (i : Index T n) : rate (none : Index T n) ≤ rate i := by
  cases i with
  | none => rfl
  | some j =>
    dsimp [rate]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

/-- At retirement the seed receives raw weight. Its rate is the smallest, so the
absolute rate-weighted change is at most twice the rate-weighted mass that exits. -/
theorem transfer_mass (p : ℕ → ℝ) (t : ℕ) (v : Index T n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, |transfer p t v i-v i| *rate i) ≤
      2 * ∑ i, if exits p t i then v i * rate i else 0 := by
  classical
  rw [Fintype.sum_option]
  simp only [transfer,add_sub_cancel_left]
  have nonn : 0 ≤ ∑ i, if exits p t i then v i else 0 := sum_nonneg fun i _ ↦ by split_ifs <;> simp [hv]
  rw [abs_of_nonneg nonn,sum_mul]
  have seed : (∑ i, (if exits p t i then v i else 0) * rate (none : Index T n)) ≤
      ∑ i, if exits p t i then v i * rate i else 0 := by
    apply sum_le_sum; intro i _; split_ifs <;> simp [hv, mul_le_mul_of_nonneg_left (min_rate i) (hv i)]
  have ordinary : (∑ j, |(if exits p t (some j : Index T n) then 0 else v (some j))-v (some j)| *
      rate (some j)) = ∑ i, if exits p t i then v i*rate i else 0 := by
    rw [Fintype.sum_option]; simp only [exits, Bool.false_eq_true, if_false,zero_add]
    apply sum_congr rfl; intro j _
    split_ifs <;> simp [abs_of_nonneg (hv (some j))]
  linarith only [ordinary,seed]

end
end CSC2421.SharpNoticeMotion
