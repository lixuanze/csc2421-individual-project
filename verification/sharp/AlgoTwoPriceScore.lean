import AlgoTwoPriceBank
import SimultaneousScheduleSensitive

/-! Short and long windows of the very same constant-cap learner. -/
namespace CSC2421.AlgoTwoPrice

open Finset SharpNoticeBaseTune
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def score (a b : ℕ) (p : ℕ → ℝ) (g x : ℕ → E) (u : E) : ℝ :=
  (∑ t ∈ Ico a b, ⟪g t,x t-u⟫) +
    ∑ t ∈ Ico a (b-1), p (t+1)*‖x (t+1)-x t‖

theorem loss_linear (d : SharpLearner.Domain E) {T a b : ℕ} (hab : a ≤ b) (hb : b ≤ T)
    (g x : ℕ → E) (hg : ∀ t<T, ‖g t‖ ≤ 1) (hx : ∀ t<T, x t ∈ d.X) (u : E) (hu : u∈d.X) :
    (∑ t ∈ Ico a b, ⟪g t,x t-u⟫) ≤ (b:ℝ)-a := by
  calc
    _ ≤ ∑ _ ∈ Ico a b, (1:ℝ) := by
      apply sum_le_sum; intro k hk
      have kt := (mem_Ico.mp hk).2.trans_le hb
      exact (real_inner_le_norm _ _).trans ((mul_le_mul (hg k kt) (d.diam _ (hx k kt) _ hu)
         (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    _ = _ := by simp [Nat.card_Ico, Nat.cast_sub hab]

omit [InnerProductSpace ℝ E] in
private theorem fee_compare {T a b : ℕ} (hb : b ≤ T) (p : ℕ → ℝ) (x : ℕ → E)
    {c : ℝ} (hc : 0 ≤ c) (hcap : ∀ t, t+1<T → p (t+1) ≤ c) :
    (∑ t ∈ Ico a (b-1), p (t+1)*‖x (t+1)-x t‖) ≤
      ∑ t ∈ Ico a b, virtualPrice T c (t+1)*dist (x t) (x (t+1)) := by
  calc
    _ ≤ ∑ t ∈ Ico a (b-1), virtualPrice T c (t+1)*dist (x t) (x (t+1)) := by
      apply sum_le_sum; intro t ht
      have kt : t+1<T := by have := (mem_Ico.mp ht).2; omega
      rw [virtualPrice,if_pos kt,dist_eq_norm,norm_sub_rev (x t)]
      exact mul_le_mul_of_nonneg_right (hcap t kt) (norm_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun t _ _ ↦
      mul_nonneg (by unfold virtualPrice; split <;> linarith) dist_nonneg

/-- The same trajectory satisfies a linear bound and the adaptive square-root bound.
The real fees may vary below the cap. -/
theorem bank_window (d : SharpLearner.Domain E) {T a b : ℕ} (hab : a<b) (hb : b≤T)
    (p : ℕ → ℝ) {c : ℝ} (hc : 0≤c) (hcT : c<T) (hcap : ∀ t, t+1<T → p (t+1) ≤ c)
    (g : ℕ → E) (hg : ∀ t<T, ‖g t‖ ≤ 1) (u : E) (hu : u∈d.X) :
    let n := (b:ℝ)-a
    score a b p g (bank d T c g) u ≤
      68000*Real.sqrt (budget T)*min n (Real.sqrt ((1+c)*n)) := by
  intro n
  let x := bank d T c g
  let fee := virtualPrice T c
  let J := Ico a b
  let L := budget T
  have hT : 1 ≤ T := by omega
  have hn : 0 < n := sub_pos.mpr (by exact_mod_cast hab)
  have hL : 1 ≤ L := budget_one T
  have short : score a b p g x u ≤ 34000*n := by
    have hs := loss_linear d hab.le hb g x hg (fun k hk ↦ bank_mem d T hT hc hcT g hg k hk.le) u hu
    have hf : (∑ t ∈ Ico a (b-1), p (t+1)*‖x (t+1)-x t‖) ≤ ∑ _ ∈ Ico a b, (2:ℝ) := by
      calc
        _ ≤ ∑ _ ∈ Ico a (b-1), (2:ℝ) := by
          apply sum_le_sum; intro t ht
          have kt : t+1<T := by have := (mem_Ico.mp ht).2; omega
          have m := bank_move d hT hc hcT g hg t kt
          rw [dist_eq_norm,norm_sub_rev] at m
          exact (mul_le_mul_of_nonneg_right (hcap t kt) (norm_nonneg _)).trans m
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun _ _ _ ↦ by norm_num
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul,Nat.cast_sub hab.le] at hf
    unfold score
    dsimp only [n] at hn ⊢
    linarith only [hs,hf,hn]
  have gv (t : ℕ) : 0 ≤ fee (t+1) ∧ fee (t+1) ≤ c := by
    dsimp [fee,virtualPrice]; split <;> constructor <;> linarith
  have hcapT : ∀ t<T, 0 ≤ fee (t+1) ∧ fee (t+1) ≤ 2*(T:ℝ) :=
    fun t _ ↦ ⟨(gv t).1,by linarith [(gv t).2,Nat.cast_nonneg (α:=ℝ) T]⟩
  let peak := VarCapInterval.peak (fun _ ↦ 1) fee a b hab
  have peak_le : peak ≤ 1+c :=
    sup'_le _ _ (fun t _ ↦ add_le_add_left (gv t).2 _)
  let V := ∑ t ∈ J, (‖g t‖^2 + fee (t+1)*‖g t‖)
  have hv : V ≤ (1+c)*n := by
    calc
      _ ≤ ∑ _ ∈ J, (1+c) := by
        apply sum_le_sum; intro t ht
        have hg' := hg t ((mem_Ico.mp ht).2.trans_le hb)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hg' 2
        have hmul := mul_le_mul (gv t).2 hg' (norm_nonneg _) hc
        nlinarith only [hsq,hmul]
      _ = _ := by simp [J,Nat.card_Ico,Nat.cast_sub hab.le,n,mul_comm]; ring
  have hlRaw := (SharpLemmaB1.variable_outgoing d hT le_rfl (fun _ ↦ 1) fee g
    (fun _ _ ↦ ⟨le_rfl,by change (1:ℝ) ≤ T; exact_mod_cast hT⟩) hcapT hg).2.2 a b hab hb u hu
  change (∑ t ∈ Ico a b, (⟪g t,x t-u⟫ + fee (t+1)*dist (x t) (x (t+1)))) ≤
      17000*(L*peak + Real.sqrt (L*V) + 1) at hlRaw
  rw [sum_add_distrib] at hlRaw
  have hh := fee_compare (a:=a) hb p x hc hcap
  have hr : Real.sqrt (L*V) ≤ Real.sqrt ((1+c)*n*L) := by
    rw [mul_comm ((1+c)*n)]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (by linarith only [hL]))
  have hpk := mul_le_mul_of_nonneg_left peak_le (show 0≤L by linarith only [hL])
  have one : 1 ≤ (1+c)*L := by nlinarith only [mul_nonneg hc (show 0≤L by linarith only [hL]),hL]
  have long : score a b p g x u ≤ 34000*((1+c)*L + Real.sqrt ((1+c)*n*L)) := by
    unfold score
    change _ ≤ ∑ t ∈ Ico a b, fee (t+1)*dist (x t) (x (t+1)) at hh
    nlinarith only [hh, hlRaw, hr, hpk, one, Real.sqrt_nonneg ((1+c)*n*L)]
  simpa only [show (2:ℝ)*34000=68000 by norm_num] using
    MovementRegret.SimultaneousScheduleSensitive.constant_price_fallback hn
      (show 0<1+c by linarith) hL (by norm_num : (0:ℝ) ≤ 34000) short long

end
end CSC2421.AlgoTwoPrice
