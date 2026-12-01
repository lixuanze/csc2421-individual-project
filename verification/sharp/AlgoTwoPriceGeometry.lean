import SharpWindow

/-! Lower control on the squared overlaps of the actual forward blocks when every
interior fee has a known lower bound. The two endpoint fragments can be short. -/
namespace CSC2421.AlgoTwoPriceGeometry

open Finset SharpTrajectory SimultaneousPartition
noncomputable section

private theorem solve_half {x y : ℝ} (h : x ≤ x/2+2*y) : x ≤ 4*y := by linarith

/-- The genuine fragment benchmark dominates the constant-floor window scale. -/
theorem floor_scale {T a b : ℕ} (hab : a<b) (hb : b≤T) (p : ℕ → ℝ) {c : ℝ} (hc : 0≤c)
    (hfloor : ∀ t, t+1 < T → c ≤ p (t+1)) :
    let n : ℝ := b-a
    min n (Real.sqrt ((1+c)*n)) ≤ 4*Real.sqrt (fragmentEnergy T a b p) := by
  intro n
  let S := fragmentEnergy T a b p
  let d := fun i ↦ (fragment a b p i : ℝ)
  let l := blockEnd T 1 p a
  let r := blockEnd T 1 p (b-1)
  have hγ : 0 < 1+c := by linarith
  have hsum : n = ∑ i ∈ ends T p, d i := by
    have hh := SharpWindow.sum_blocks T a b p hb (fun _ ↦ (1:ℝ))
    simpa [n, d, fragment, Nat.card_Ico, Nat.cast_sub hab.le] using hh
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hloc (i : ℕ) (hi : i ∈ ends T p) : d i ≤ Real.sqrt S := by
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (fun k _ ↦ sq_nonneg (d k)) hi
  have hfull (i : ℕ) (hi : i ∈ ends T p) (hl : i ≠ l) (hr : i ≠ r) :
      (1+c)*d i ≤ 2*d i^2 := by
    by_cases hzero : fragment a b p i = 0
    · simp [d, hzero]
    have hcard : 0 < ((sourceBlock 1 p i) ∩ Ico a b).card := Nat.pos_of_ne_zero hzero
    obtain ⟨t,ht⟩ := card_pos.mp hcard
    obtain ⟨hs,hw⟩ := mem_inter.mp ht
    have hts := mem_Icc.mp hs
    have htw := mem_Ico.mp hw
    have he := (mem_filter.mp hi).2
    have hsa : a ≤ blockStart 1 p i := by
      by_contra! bad
      have hmem : a ∈ sourceBlock 1 p i := mem_Icc.mpr ⟨by omega,by omega⟩
      exact hl (blockEnd_of_mem_source he hmem).symm
    have hir : i < b-1 := by
      by_contra! bad
      have hmem : b-1 ∈ sourceBlock 1 p i := mem_Icc.mpr ⟨by omega,bad⟩
      exact hr (blockEnd_of_mem_source he hmem).symm
    have sub : sourceBlock 1 p i ⊆ Ico a b := by
      intro k hk
      have := mem_Icc.mp hk
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have hd : d i = blockLength 1 p i := by
      simp [d,fragment,inter_eq_left.mpr sub,sourceBlock_card]
    have htT : i+1<T := by omega
    have hmin := hfloor i htT
    have hfee := outgoing_price_lt_length htT he
    rw [one_mul,←hd] at hfee
    have wone : (1:ℝ) ≤ d i := by rw [hd]; exact_mod_cast blockLength_pos 1 p i
    have hle : 1+c ≤ 2*d i := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hle (zero_le_one.trans wone)]
  have point (i : ℕ) (hi : i ∈ ends T p) :
      (1+c)*d i ≤ (if i=l then (1+c)*Real.sqrt S else 0) +
        (if i=r then (1+c)*Real.sqrt S else 0) + 2*d i^2 := by
    have h := mul_le_mul_of_nonneg_left (hloc i hi) hγ.le
    have hz : 0 ≤ (1+c)*Real.sqrt S := by positivity
    split_ifs with hl hr hr <;>
      first | nlinarith only [h,hz,sq_nonneg (d i)] | simpa using hfull i hi hl hr
  have hbound := sum_le_sum point
  rw [←mul_sum,←hsum,sum_add_distrib,sum_add_distrib,←mul_sum] at hbound
  have single (j : ℕ) : (∑ i ∈ ends T p, if i=j then (1+c)*Real.sqrt S else 0) ≤
      (1+c)*Real.sqrt S := by
    rw [sum_ite_eq']; split <;> first | exact le_rfl | positivity
  have htotal : (1+c)*n ≤ 2*((1+c)*Real.sqrt S)+2*S := by
    change _ ≤ _ + _ + 2*S at hbound
    linarith only [single l,single r,hbound]
  by_cases hn : n ≤ 4*Real.sqrt S
  · exact (min_le_left ..).trans hn
  · have hex : 2*((1+c)*Real.sqrt S) ≤ (1+c)*n/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
      calc
        _ = (1+c)*(4*Real.sqrt S) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hn) hγ.le
    have hsq : (1+c)*n ≤ 4*S := by
      have h := htotal.trans (add_le_add_right hex (2*S))
      exact solve_half h
    apply (min_le_right ..).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hS,hsq,hS]

end
end CSC2421.AlgoTwoPriceGeometry
