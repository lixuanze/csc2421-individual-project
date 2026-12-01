import SharpNoticeMotion
import VarCapBaseWeights

/-! The fee paid for the change of the actual Euclidean prediction is covered by a quarter
of the average penalty, plus the contribution of newly born accounts. -/

namespace CSC2421.VarCapMotion
open Finset VarCapBase
open SharpNoticeMotion (mass raw_drift)
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (d : Domain E) {T n : ℕ}

/-- At retirement the seed receives raw weight. Its rate is the smallest, so the
absolute rate-weighted change is at most twice the rate-weighted mass that exits. -/
private theorem transfer_mass (p : Schedule) (t : ℕ) (v : Index T n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, |transfer p t v i-v i| *rate i) ≤
      2 * ∑ i, if exits p t i then v i * rate i else 0 := by
  classical
  rw [Fintype.sum_option]
  simp only [transfer,add_sub_cancel_left]
  have nonn : 0 ≤ ∑ i, if exits p t i then v i else 0 := sum_nonneg fun i _ ↦ by split_ifs <;> simp [hv]
  rw [abs_of_nonneg nonn,sum_mul]
  have seed : (∑ i, (if exits p t i then v i else 0) * rate (none : Index T n)) ≤
      ∑ i, if exits p t i then v i * rate i else 0 := by
    apply sum_le_sum; intro i _; split_ifs <;> simp [hv, mul_le_mul_of_nonneg_left (rate_min i) (hv i)]
  have ordinary : (∑ j, |(if exits p t (some j : Index T n) then 0 else v (some j))-v (some j)| *
      rate (some j)) = ∑ i, if exits p t i then v i*rate i else 0 := by
    rw [Fintype.sum_option]; simp only [exits, Bool.false_eq_true, if_false,zero_add]
    apply sum_congr rfl; intro j _
    split_ifs <;> simp [abs_of_nonneg (hv (some j))]
  linarith only [ordinary,seed]

private theorem account_budget {p t} {w : Index T n → ℝ} (hw : Valid p t w)
    (g : ℕ → E) (hp : 0 ≤ p (t+1)) (hg : ‖g t‖ ≤ p.cap t) (i : Index T n) :
    p (t+1) * (|update d p g t w i - w i| * rate i +
      4 * (if exits p t i then w i * rate i else 0) +
      w i * rate i * (rate i * ‖g t‖)) ≤
      w i * rate i * (penalty p g t i / 8 + average w p g t / 16) := by
  by_cases hi : w i = 0
  · simp [update, hi]
  let μ := p (t+1)
  let η := rate i
  let a := average w p g t
  let k := penalty p g t i
  let e : ℝ := if exits p t i then 1 else 0
  let v := excess d w p g t i
  have hgate := hw.gate i hi
  change η * (p.cap t+μ) ≤ 1/4096 at hgate
  have hη : 0 < η := rate_pos i
  have hmη : μ*η ≤ 1/4096 := by
    have hcap := (norm_nonneg (g t)).trans hg
    nlinarith only [hgate, mul_nonneg hη.le hcap]
  have ha : 0 ≤ a := (average_bounds hw hp hg).1
  have hk : 0 ≤ k := (penalty_bounds hp hg i (hw.gate i hi)).1
  have he : 0 ≤ e := by dsimp [e]; split <;> norm_num
  have hx : |v| ≤ ‖g t‖ + a + k := by
    have hlin := abs_le.mp (linear_gap d (g:=g) hw i)
    dsimp only [v,excess,a,k] at *
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hkdef : k = 64*μ*(η*‖g t‖+e) := rfl
  have hstep : μ * (η*|v|+4*e+η*‖g t‖) ≤ k/8+a/16 := by
    calc
      _ ≤ μ * (η*(‖g t‖+a+k)+4*e+η*‖g t‖) := by
        gcongr
      _ = μ*(2*η*‖g t‖+4*e)+(μ*η)*(a+k) := by ring
      _ ≤ k/16 + (1/4096)*(a+k) := by
        apply add_le_add
        · rw [hkdef]
          nlinarith only [mul_nonneg (mul_nonneg hp hη.le) (norm_nonneg (g t))]
        · exact mul_le_mul_of_nonneg_right hmη (add_nonneg ha hk)
      _ ≤ _ := by linarith only [hk,ha]
  have hu : |update d p g t w i-w i| = w i*(η*|v|) := by
    rw [update_eq]
    change |w i * (1+η*v)-w i| = _
    rw [show w i * (1+η*v)-w i = w i*(η*v) by ring,abs_mul,abs_mul,abs_of_nonneg (hw.nonneg i),
      abs_of_pos hη]
  have hf : (if exits p t i then w i*rate i else 0) = (w i*rate i)*e := by
    dsimp [e]; split <;> simp
  rw [hu,hf]
  change μ * (w i*(η*|v|)*η + 4*(w i*η*e) + w i*η*(η*‖g t‖)) ≤ w i*η*(k/8+a/16)
  calc
    _ = w i*η*(μ*(η*|v|+4*e+η*‖g t‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hstep (mul_nonneg (hw.nonneg i) hη.le)

omit [InnerProductSpace ℝ E] in
private theorem average_identity (p : Schedule) (g : ℕ → E) (t : ℕ) (w : Index T n → ℝ)
    (hw : Valid p t w) :
    (∑ i, w i*rate i*(penalty p g t i/8 + average w p g t/16)) =
      mass w * (average w p g t/8 + average w p g t/16) := by
  have hZ : mass w ≠ 0 := (denominator_pos hw).ne'
  have eq : ∑ i, w i*rate i*penalty p g t i = mass w * average w p g t := by
    rw [average,mul_sum]
    apply sum_congr rfl; intro i _
    change _ = mass w*(w i*rate i / mass w * penalty p g t i)
    field_simp
  simp_rw [mul_add, ← mul_div_assoc]
  rw [sum_add_distrib, ←sum_div, ←sum_div, ←sum_mul, eq]
  rfl

/-- For an actual transition the update, the transfer to the permanent seed and the motion of
each projected account are all paid by the update penalty. Only the births add a separate term. -/
theorem one_step_movement {β : ℝ} (hβ : 0 ≤ β) (p : Schedule) (g : ℕ → E)
    (hμ : ∀ t, 0 ≤ p (t+1)) (hg : ∀ t ≤ T, ‖g t‖ ≤ p.cap t)
    (hseed : ∀ t, eligible p (none : Index T n) t) (t : ℕ) (ht : t < T) :
    p (t+1) * dist (decision d T n β p g t) (decision d T n β p g (t+1)) ≤
      average (@weights _ _ _ d T n β p g t) p g t / 4 +
        p (t+1) * (Fintype.card (Index T n) : ℝ) * β / rate (none : Index T n) := by
  let w : Index T n → ℝ := weights d β p g t
  let u := update d p g t w
  let s := transfer p t u
  let v : Index T n → ℝ := weights d β p g (t+1)
  let B := (Fintype.card (Index T n) : ℝ) * β
  let μ := p (t+1)
  let x := decision d T n β p g t
  let x' := decision d T n β p g (t+1)
  let ex := fun i : Index T n ↦ if exits p t i then w i*rate i else 0
  have hw := valid_weights d hβ p g hμ hg hseed t ht.le
  have hv := valid_weights d hβ p g hμ hg hseed (t+1) ht
  have hm : 0 < mass w := denominator_pos hw
  have hm' : 0 < mass v := denominator_pos hv
  have hraw := raw_drift d g t w v hw.nonneg hm hm' (mix_mem d g hv)
  change mass w * ‖x'-x‖ ≤ _ at hraw
  have hcost : (∑ i, |v i - w i| * rate i) ≤
      (∑ i, |u i-w i| * rate i) + (∑ i, |s i-u i| * rate i) + B := by
    calc
      _ ≤ ∑ i, (|u i-w i| * rate i + |s i-u i| * rate i + β) := by
        apply sum_le_sum; intro i _
        have heq : v i-w i = ((u i-w i)+(s i-u i)) + birth β p (t+1) i := by
          change s i + birth β p (t+1) i - w i = _; ring
        have hd := (abs_add_le ((u i-w i)+(s i-u i)) (birth β p (t+1) i)).trans
          (add_le_add_right (abs_add_le (u i-w i) (s i-u i)) _)
        rw [abs_of_nonneg (birth_nonneg hβ p (t+1) i)] at hd
        rw [heq]
        have hr : rate i ≤ 1 := (rate_le i).trans (by norm_num)
        have hb' : birth β p (t+1) i * rate i ≤ β :=
          (mul_le_mul_of_nonneg_left hr (birth_nonneg hβ p (t+1) i)).trans
            ((mul_one _).le.trans (birth_le β hβ p (t+1) i))
        have hmul := mul_le_mul_of_nonneg_right hd (rate_pos i).le
        linarith only [hmul,hb']
      _ = _ := by simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,B]
  have htr := transfer_mass p t u (update_nonnegative d hw (hμ t) (hg t ht.le))
  have hret : (∑ i, |s i-u i| * rate i) ≤ 4*∑ i, ex i := by
    have hm2 : (∑ i, if exits p t i then u i*rate i else 0) ≤ ∑ i, 2*ex i := by
      apply sum_le_sum
      intro i _
      dsimp only [ex]
      split_ifs
      · have := mul_le_mul_of_nonneg_right (update_le_two d hw (hμ t) (hg t ht.le) i) (rate_pos i).le
        linarith only [this]
      · simp
    rw [←mul_sum] at hm2
    change (∑ i, |s i-u i| * rate i) ≤ _ at htr
    linarith only [hm2,htr]
  have hsum := sum_le_sum (s:=univ) fun (i : Index T n) _ ↦ account_budget d hw g (hμ t) (hg t ht.le) i
  rw [←mul_sum,average_identity p g t w hw] at hsum
  simp only [sum_add_distrib,←mul_sum] at hsum
  change μ * ((∑ i, |u i-w i| * rate i) + 4*(∑ i, ex i) +
    ∑ i, w i*rate i*(rate i*‖g t‖)) ≤ _ at hsum
  have hpaid : μ * (mass w * dist x x') ≤
      mass w * (average w p g t / 8 + average w p g t / 16) + μ*B := by
    rw [dist_eq_norm,norm_sub_rev]
    have gross : mass w * ‖x'-x‖ ≤
        (∑ i, |u i-w i| * rate i) + 4*(∑ i, ex i) +
        (∑ i, w i*rate i*(rate i*‖g t‖)) + B := by
      linarith only [hraw,hcost,hret]
    exact (mul_le_mul_of_nonneg_left gross (hμ t)).trans <| by
      rw [mul_add]; linarith only [hsum]
  have hη := denominator_lower hw.nonneg (weight_total d hβ p g hμ hg hseed t ht.le).1
  have h0 := (average_bounds hw (hμ t) (hg t ht.le)).1
  have hB : 0 ≤ μ*B := mul_nonneg (hμ t) (mul_nonneg (by positivity) hβ)
  have hfee : μ*B/mass w ≤ μ*B/rate (none : Index T n) :=
    div_le_div_of_nonneg_left hB (rate_pos _) hη
  have hfinal : μ*dist x x' ≤ (average w p g t / 8 + average w p g t / 16) + μ*B/mass w := by
    calc
      _ = μ*(mass w * dist x x') / mass w := by field_simp [hm.ne']; ring
      _ ≤ _ := (div_le_div_of_nonneg_right hpaid hm.le).trans_eq (by field_simp [hm.ne']; ring)
  change μ*dist x x' ≤ average w p g t/4 + μ*_*β/_
  dsimp only [B] at hfee hfinal
  rw [mul_assoc μ _ β]
  linarith only [hfinal,hfee,h0]

end
end CSC2421.VarCapMotion
