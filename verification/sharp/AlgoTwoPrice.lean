import AlgoTwoPriceScore
import AlgoTwoPriceGeometry

/-! Algorithm 2's normalized price-cap branch, including varying real fees, its
short-window behavior, and the comparison with the actual forward-block energy. -/
namespace CSC2421.AlgoTwoPrice
open Finset SharpNoticeBaseTune SharpTrajectory
open scoped RealInnerProductSpace
noncomputable section

private theorem ratio_scale {n g h : ℝ} (hn : 0 ≤ n) (hg : 0 < g) (hgh : g ≤ h) :
    min n (Real.sqrt (h*n)) ≤ Real.sqrt (h/g)*min n (Real.sqrt (g*n)) := by
  have hhpos := hg.trans_le hgh
  have hk : 1 ≤ h/g := (one_le_div hg).2 hgh
  have hk' : 1 ≤ Real.sqrt (h/g) := le_trans (by norm_num : (1:ℝ) ≤ Real.sqrt 1) (Real.sqrt_le_sqrt hk)
  rcases le_total n (Real.sqrt (g*n)) with hs|hs
  · rw [min_eq_left hs]
    exact (min_le_left ..).trans (by simpa using mul_le_mul_of_nonneg_right hk' hn)
  · rw [min_eq_right hs,←Real.sqrt_mul (by positivity : 0 ≤ h/g)]
    have hh : h/g*(g*n)=h*n := by field_simp [hg.ne']; ring
    rw [hh]
    exact min_le_right ..

private theorem budget_simple {T : ℕ} (hT : 1 ≤ T) :
    budget T ≤ 400 * (1 + Real.log (2*(T:ℝ))) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at hl
  have hr : 150/Real.log 2 ≤ 400 := (div_le_iff₀ (Real.log_pos (by norm_num))).2 (by linarith)
  have hl' := Real.log_nonneg (by linarith : 1≤2*(T:ℝ))
  exact (VarCapInterval.logarithmic_budget hT).trans (mul_le_mul_of_nonneg_right hr (by linarith))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every physical interval of the cap branch is bounded relative to its actual squared
overlap energy. The cap and the floor are computed from the announced internal fees. -/
theorem cap_window (d : SharpLearner.Domain E) {T a b : ℕ} (hab : a<b) (hb : b≤T)
    (p : ℕ → ℝ) (hp : ∀ t, 0≤p t) (g : ℕ → E) (hg : ∀ t<T, ‖g t‖≤1)
    (u : E) (hu : u∈d.X) :
    score a b p g (action d T p g) u ≤
      6000000 * Real.sqrt (kappa T p*(1+Real.log (2*(T:ℝ)))) *
        Real.sqrt (fragmentEnergy T a b p) := by
  let c := ceilFee T p
  let m := floorFee T p
  let n := (b:ℝ)-a
  let L := budget T
  let ℓ := 1+Real.log (2*(T:ℝ))
  let scale (v : ℝ) := min n (Real.sqrt ((1+v)*n))
  have hT : 1≤T := by omega
  have hn : 0<n := sub_pos.mpr (by exact_mod_cast hab)
  have hTr : (1:ℝ)≤T := by exact_mod_cast hT
  have hL : 1 ≤ L := budget_one T
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; linarith [Real.log_nonneg (by linarith : 1≤2*(T:ℝ))]
  have hbounds := fee_range T p hp
  have hm : 0 ≤ m := hbounds.1.1
  have hmc : m ≤ c := hbounds.1.2
  have hc : 0 ≤ c := hm.trans hmc
  have hK : 1 ≤ kappa T p := (one_le_div (by linarith : 0<1+m)).2 (by linarith only [hmc])
  have hs : score a b p g (action d T p g) u ≤ 68000*Real.sqrt L*scale c := by
    by_cases hold : (T:ℝ) ≤ c
    · have he : action d T p g = fun _ ↦ d.start := by funext t; exact if_pos hold
      rw [he]
      have hbase := loss_linear d hab.le hb g (fun _ ↦ d.start) hg (fun _ _ ↦ d.start_mem) u hu
      have nt : n ≤ T := by dsimp [n]; linarith [show (b:ℝ) ≤ T by exact_mod_cast hb,Nat.cast_nonneg (α:=ℝ) a]
      have hsqrt : n ≤ Real.sqrt ((1+c)*n) := Real.le_sqrt_of_sq_le (by
        nlinarith only [mul_le_mul_of_nonneg_right (show n ≤ 1+c by linarith) hn.le])
      have sl : scale c=n := min_eq_left hsqrt
      rw [sl]
      simp only [score,sub_self,norm_zero,mul_zero,sum_const_zero,add_zero]
      have hL' : 1≤Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
      exact hbase.trans (le_mul_of_one_le_left hn.le (by linarith))
    · have he : action d T p g = bank d T c g := by
        funext t; simp only [action,show ¬(T:ℝ) ≤ ceilFee T p from hold,if_false,c]
      rw [he]
      exact bank_window d hab hb p hc (lt_of_not_ge hold) (fun t ht ↦ (hbounds.2 t ht).2) g hg u hu
  have rat : scale c ≤ Real.sqrt (kappa T p)*scale m :=
    ratio_scale hn.le (show 0<1+m by linarith) (add_le_add_left hmc 1)
  have floorBound : scale m ≤ 4*Real.sqrt (fragmentEnergy T a b p) :=
    AlgoTwoPriceGeometry.floor_scale hab hb p hm (fun k hk ↦ (hbounds.2 k hk).1)
  have sqrtL : Real.sqrt L ≤ 20*Real.sqrt ℓ := by
    calc
      _ ≤ Real.sqrt (400*ℓ) := Real.sqrt_le_sqrt (budget_simple hT)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 400)]; norm_num
  change score a b p g (action d T p g) u ≤ _
  rw [Real.sqrt_mul (show 0 ≤ kappa T p from zero_le_one.trans hK)]
  calc
    _ ≤ 68000*Real.sqrt L*(Real.sqrt (kappa T p)*scale m) :=
      hs.trans (mul_le_mul_of_nonneg_left rat (by positivity))
    _ ≤ 68000*(20*Real.sqrt ℓ)*(Real.sqrt (kappa T p)*(4*Real.sqrt (fragmentEnergy T a b p))) := by
      have hm' : 0 ≤ scale m := le_min hn.le (Real.sqrt_nonneg _)
      gcongr
    _ ≤ _ := by
      change _ ≤ 6000000*(Real.sqrt (kappa T p)*Real.sqrt ℓ)*Real.sqrt (fragmentEnergy T a b p)
      nlinarith only [mul_nonneg (mul_nonneg (Real.sqrt_nonneg (kappa T p)) (Real.sqrt_nonneg ℓ))
        (Real.sqrt_nonneg (fragmentEnergy T a b p))]

end
end CSC2421.AlgoTwoPrice
