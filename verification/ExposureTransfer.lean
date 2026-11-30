import MemoryAccounting

/-!
# Exposure transfer for interval memory regret

This file checks the finite coefficient decomposition, monotonicity of future
reuse, the prefix cut estimate, and the high-band movement inequality.
-/

open Finset

namespace MovementRegret.ExposureTransfer
open MemoryAccounting

/-- Pre-interval coordinates in scoring windows that cross this edge. -/
def inheritedCoeff (memory : ℕ → ℕ) (a b s : ℕ) : ℕ :=
  ∑ t ∈ Icc s b, (a - (t - memory t))

/-- Future-window coordinates that cross this edge. -/
def futureCoeff (memory : ℕ → ℕ) (b T s : ℕ) : ℕ :=
  ∑ t ∈ Ioc b T, (memory t - (t - s))

theorem coefficient_split (memory : ℕ → ℕ) {a b s T : ℕ}
    (has : a ≤ s) (hsb : s ≤ b) (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t) :
    fullCoeff memory T s =
      intervalCoeff memory a b s + inheritedCoeff memory a b s + futureCoeff memory b T s := by
  have hsplit : Icc s T = Icc s b ∪ Ioc b T := by
    ext t
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  have hdisjoint : Disjoint (Icc s b) (Ioc b T) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    have := (mem_Icc.mp ht).2
    have := (mem_Ioc.mp ht').1
    omega
  unfold fullCoeff intervalCoeff inheritedCoeff futureCoeff
  rw [hsplit, sum_union hdisjoint, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro t ht
  have := (mem_Icc.mp ht).1
  have := hlegal t
  omega

theorem futureCoeff_mono (memory : ℕ → ℕ) (b T : ℕ) :
    Monotone (futureCoeff memory b T) := by
  intro s v hsv
  apply sum_le_sum
  intro t _
  omega

theorem inherited_le_incoming (memory : ℕ → ℕ) {a b s : ℕ}
    (has : a ≤ s) (hlegal : ∀ t, memory t ≤ t) :
    inheritedCoeff memory a b s ≤ incomingCount memory a b := by
  unfold inheritedCoeff incomingCount
  calc
    _ ≤ ∑ t ∈ Icc s b, (memory t - (t - a)) := by
      apply sum_le_sum
      intro t ht
      have := (mem_Icc.mp ht).1
      have := hlegal t
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc has le_rfl)
      (fun _ _ _ ↦ Nat.zero_le _)

theorem inherited_pos_implies_clipped_pos (memory : ℕ → ℕ) {a b s : ℕ}
    (has : a < s) (hpos : 0 < inheritedCoeff memory a b s) :
    0 < intervalCoeff memory a b s := by
  classical
  unfold inheritedCoeff at hpos
  unfold intervalCoeff
  by_contra! hzero
  have hterms : ∀ t ∈ Icc s b, a - (t - memory t) = 0 := by
    intro t ht
    have hle : s - max a (t - memory t) ≤
        ∑ v ∈ Icc s b, (s - max a (v - memory v)) :=
      single_le_sum (fun v _ ↦ Nat.zero_le (s - max a (v - memory v))) ht
    omega
  rw [show (∑ t ∈ Icc s b, (a - (t - memory t))) = 0 from sum_eq_zero hterms] at hpos
  omega

theorem unexposed_cut_price (memory : ℕ → ℕ) {a b s T : ℕ}
    (has : a < s) (hsb : s ≤ b) (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hfuture : futureCoeff memory b T s = 0) :
    fullCoeff memory T s ≤
      (1 + incomingCount memory a b) * intervalCoeff memory a b s := by
  rw [coefficient_split memory has.le hsb hbT hlegal, hfuture, Nat.add_zero, Nat.add_mul,
    Nat.one_mul]
  apply Nat.add_le_add_left
  by_cases hzero : inheritedCoeff memory a b s = 0
  · omega
  · have hpos := inherited_pos_implies_clipped_pos memory has (Nat.pos_of_ne_zero hzero)
    calc
      inheritedCoeff memory a b s ≤ incomingCount memory a b :=
        inherited_le_incoming memory has.le hlegal
      _ = incomingCount memory a b * 1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hpos

theorem sqrt_product_le_average {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  have hroot := Real.sq_sqrt (mul_nonneg hx hy)
  have hsum : 0 ≤ x + y := add_nonneg hx hy
  have hroot_nonneg := Real.sqrt_nonneg (x * y)
  nlinarith [sq_nonneg (x - y)]

/-- The cut-energy missing from the retained prefix sum is absorbed by the existing charges. -/
theorem unexposed_cut_energy (memory : ℕ → ℕ) (h : ℕ → ℝ) (cuts : Finset ℕ)
    {a b T : ℕ} (hbT : b ≤ T) (hlegal : ∀ t, memory t ≤ t)
    (hinternal : ∀ s ∈ cuts, a < s ∧ s ≤ b)
    (hfuture : ∀ s ∈ cuts, futureCoeff memory b T s = 0)
    (hslope : ∀ s ∈ cuts, |h s| ≤ 1) :
    Real.sqrt (∑ s ∈ cuts, (fullCoeff memory T s : ℝ) * |h s|) ≤
      ((1 + incomingCount memory a b : ℝ) +
        ∑ s ∈ cuts, (intervalCoeff memory a b s : ℝ)) / 2 := by
  let base : ℝ := 1 + incomingCount memory a b
  let debit : ℝ := ∑ s ∈ cuts, (intervalCoeff memory a b s : ℝ)
  have henergy : (∑ s ∈ cuts, (fullCoeff memory T s : ℝ) * |h s|) ≤ base * debit := by
    rw [show base * debit = ∑ s ∈ cuts, base * (intervalCoeff memory a b s : ℝ) by
      exact Finset.mul_sum _ _ _]
    apply Finset.sum_le_sum
    intro s hs
    calc
      _ ≤ (fullCoeff memory T s : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (hslope s hs) (by positivity)
      _ ≤ base * (intervalCoeff memory a b s : ℝ) := by
        rw [mul_one]
        dsimp [base]
        exact_mod_cast unexposed_cut_price memory (hinternal s hs).1 (hinternal s hs).2
          hbT hlegal (hfuture s hs)
  exact (Real.sqrt_le_sqrt henergy).trans (sqrt_product_le_average (by positivity) (by positivity))

/-- A large future price controls clipped movement at a uniformly smaller scoring price. -/
theorem high_band_transfer {L W S variation diagonal C : ℝ}
    (hL : 0 < L) (hW : 0 ≤ W) (hWL : W ≤ L) (hS : 0 ≤ S)
    (hC : 1 ≤ C) (hlo : -2 * S ≤ diagonal) (hhi : diagonal ≤ 2 * S)
    (hregret : diagonal + L * variation ≤ C * (L + Real.sqrt (L * S))) :
    diagonal + W * variation ≤ (2 * C + 4) * (W + S) := by
  have hC0 : 0 ≤ C := by linarith
  have hsqrt := sqrt_product_le_average hL.le hS
  have hm := mul_le_mul_of_nonneg_left hsqrt hC0
  have hv : L * variation ≤ 2 * C * L + (C + 2) * S := by
    nlinarith [mul_nonneg hC0 hL.le, mul_nonneg hC0 hS]
  have hweighted := mul_le_mul_of_nonneg_left hv hW
  have hWS := mul_le_mul_of_nonneg_right hWL (mul_nonneg (show 0 ≤ C + 2 by linarith) hS)
  have hscaled : L * (W * variation) ≤ L * (2 * C * W + (C + 2) * S) := by
    calc
      _ = W * (L * variation) := by ring
      _ ≤ W * (2 * C * L + (C + 2) * S) := hweighted
      _ = L * (2 * C * W) + W * ((C + 2) * S) := by ring
      _ ≤ L * (2 * C * W) + L * ((C + 2) * S) := add_le_add_left hWS _
      _ = _ := by ring
  have hfinal := (mul_le_mul_left hL).mp hscaled
  nlinarith [mul_nonneg hC0 hS]

#print axioms coefficient_split
#print axioms futureCoeff_mono
#print axioms unexposed_cut_price
#print axioms unexposed_cut_energy
#print axioms high_band_transfer

end MovementRegret.ExposureTransfer
