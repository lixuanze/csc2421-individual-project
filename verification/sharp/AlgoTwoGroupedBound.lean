import AlgoTwoGroupCharges
import AlgoTwoPartitionScore
import AlgoTwoSelection
import AlgoTwoBenchmark

/-! The schedule-sensitive bound for Algorithm 2's grouped, interpolated learner. -/
namespace CSC2421.AlgoTwoGroupedBound

open Finset AlgoTwoPartition AlgoTwoGeometry AlgoTwoGroupCharges AlgoTwoGroups
open SharpLearner SharpTrajectory MovementRegret.SimultaneousScheduleSensitive
open MovementRegret.SimultaneousAssembly

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem budget_le_log {T : ℕ} (hT : 0<T) :
    SharpNoticeBaseTune.budget T ≤ 300*tunedLog T := by
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at hlog
  have hc : 150/Real.log 2 ≤ 300 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by linarith only [hlog])
  exact (VarCapInterval.logarithmic_budget hT).trans
    (mul_le_mul_of_nonneg_right hc (zero_le_one.trans (AlgoTwoSelection.log_one hT)))

/-- Every candidate pair is run on the physical rounds, with actual losses and charged edges.
The estimate applies simultaneously to all scoring intervals. -/
theorem grouped (d : Domain E) {T K a b : ℕ} (hT : 0<T) (hK : 0<K) (hab : a<b)
    (hb : b≤T) (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (v : ℕ → E) (hv : ∀ t<T, ‖v t‖ ≤ 1) (u : E) (hu : u ∈ d.X) :
    AlgoTwoBenchmark.linear a b p v (play d T K p ρ v) u ≤
      46000000*AlgoTwoSelection.factor T p (ρ,K)*Real.sqrt (fragmentEnergy T a b p) := by
  let J := interior T K a b p ρ
  let S := fragmentEnergy T a b p
  let e := Real.sqrt (expensiveEnds T 1 p ρ).card
  let k := Real.sqrt (K:ℝ)
  let r := Real.sqrt S
  let L := tunedLog T
  let ℓ := loss d T K p ρ v u
  let m := paid d T K p ρ v
  let M := ∑ j ∈ J, AlgoTwoScore.groupScore T K a b p ρ ℓ m j
  have hE {t} (ht : t ∈ Ico a (b-1)) : t+1<T := by
    have hi := (mem_Ico.mp ht).2
    omega
  have hpart := AlgoTwoScore.partition_score hK hb p hρ ℓ m
    (fun t ht ↦ loss_le d hT hK p hρ v hv u hu t ((mem_Ico.mp ht).2.trans_le hb))
    (fun t _ he ↦ paid_inactive d hK p ρ v t (by simpa using he))
    (fun t ht he ↦ paid_retained d hT hK p hp hρ v hv t (hE ht) he)
  change AlgoTwoBenchmark.linear a b p v (play d T K p ρ v) u ≤
    M+e*r+2*Real.sqrt (2*(K:ℝ)*S)+ρ/(K:ℝ) at hpart
  have hcomplete := complete_groups d hT hK p hp hρ v hv u hu (Ico a (b-1))
    (fun _ ht ↦ hE ht) (a:=idx T K p ρ a+1) (b:=idx T K p ρ (b-1))
    ((index_lt p ρ (by omega : b-1<T)).le)
  change M ≤ 153000*SharpNoticeBaseTune.budget T *
    Real.sqrt (∑ j ∈ J, (mass T K p ρ j)^2) at hcomplete
  have hk : 0≤k := Real.sqrt_nonneg _
  have hr : 0≤r := Real.sqrt_nonneg _
  have he : 0≤e := Real.sqrt_nonneg _
  have hL : 1≤L := AlgoTwoSelection.log_one hT
  have hr1 : 1≤r := by simpa [r,S] using Real.sqrt_le_sqrt (SharpWindow.fragment_one hab hb p)
  have hm : Real.sqrt (∑ j ∈ J, (mass T K p ρ j)^2) ≤ k*r := by
    simpa only [J,S,k,r,Real.sqrt_mul (Nat.cast_nonneg K)] using
      Real.sqrt_le_sqrt (middle_energy (a:=a) (b:=b) hK p ρ)
  have hM : M ≤ 45900000*(L*k*r) := by
    calc
      M ≤ _ := hcomplete
      _ ≤ 153000*(300*L)*(k*r) := by
        gcongr
        exact budget_le_log hT
      _ = _ := by ring
  have small : Real.sqrt (2*(K:ℝ)*S) ≤ 2*(k*r) := by
    rw [Real.sqrt_mul (by positivity : 0≤2*(K:ℝ)), Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    have hc : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc
      _ ≤ (2*k)*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hk) hr
      _ = _ := by ring
  have hkL : k*r ≤ L*k*r := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hL (mul_nonneg hk hr)
  have hρk : 0≤ρ/(K:ℝ) := div_nonneg hρ (Nat.cast_nonneg K)
  have hρr := mul_le_mul_of_nonneg_left hr1 hρk
  have her := mul_nonneg he hr
  have hLkr := mul_nonneg (mul_nonneg (zero_le_one.trans hL) hk) hr
  have hpr := mul_nonneg hρk hr
  change _ ≤ 46000000*(e+L*k+ρ/(K:ℝ))*r
  linarith only [hpart,hM,small,hkL,hρr,her,hLkr,hpr]

end
end CSC2421.AlgoTwoGroupedBound
