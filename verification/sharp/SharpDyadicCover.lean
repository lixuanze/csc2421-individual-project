import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! An aligned dyadic interval of length `n` starts at a multiple of `n`.
Pair neighboring cells and remove any unpaired endpoint cells. This transfers a
regret bound on aligned intervals to every contiguous window. -/

namespace CSC2421.SharpDyadicCover

open Finset

def IsDyadic (s n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k ∧ n ∣ s

theorem unit_dyadic (s : ℕ) : IsDyadic s 1 := ⟨0, by simp, one_dvd _⟩

private theorem double_dyadic {s n : ℕ} (h : IsDyadic s n) :
    IsDyadic (2 * s) (2 * n) := by
  obtain ⟨k, rfl, u, hu⟩ := h
  exact ⟨k+1, by rw [pow_succ, Nat.mul_comm], u, by rw [hu, Nat.mul_assoc]⟩

private theorem prefix_transfer (r : ℕ) : ∀ (a : ℕ) (F : ℕ → ℝ) (K : ℝ),
    0 < r → 0 ≤ K →
    (∀ s n, a ≤ s → s+n ≤ a+r → 0 < n → IsDyadic s n →
      F (s+n) - F s ≤ K * Real.sqrt n) →
    F (a+r) - F a ≤ K * (8 * Real.sqrt r - 6) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro a F K hr hK pieces
    let l := (a+1)/2
    let b := (a+r)/2
    let m := b-l
    have ha : a ≤ 2*l := by dsimp [l]; omega
    have he : 2*b ≤ a+r := by dsimp [b]; omega
    have hlb : l ≤ b := by dsimp [l,b]; omega
    have hsmall : 2*m ≤ r := by dsimp [m]; omega
    have one (s : ℕ) (hs : a ≤ s) (ht : s+1 ≤ a+r) : F (s+1)-F s ≤ K := by
      simpa using pieces s 1 hs ht (by decide) (unit_dyadic _)
    have left : F (2*l)-F a ≤ K := by
      rcases (show 2*l = a ∨ 2*l = a+1 by dsimp [l]; omega) with h | h
      · simpa [h] using hK
      · simpa only [h] using one a le_rfl (by omega)
    have right : F (a+r)-F (2*b) ≤ K := by
      rcases (show a+r = 2*b ∨ a+r = 2*b+1 by dsimp [b]; omega) with h | h
      · simpa [h] using hK
      · rw [h]; exact one _ (by omega) (by omega)
    have hsqrt : 1 ≤ Real.sqrt (r : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ r by exact_mod_cast hr)
    by_cases hm : m = 0
    · have eq : l=b := by dsimp [m] at hm; omega
      rw [eq] at left
      nlinarith [mul_nonneg hK (sub_nonneg.mpr hsqrt)]
    · have hK' : 0 ≤ K * Real.sqrt 2 := by positivity
      have inner := ih m (by omega) l (fun t ↦ F (2*t)) (K*Real.sqrt 2)
        (by omega) hK' (by
          intro s n hs hsn hn dy
          have h := pieces (2*s) (2*n) (by omega) (by dsimp [m] at hsn; omega)
            (by omega) (double_dyadic dy)
          simpa [Nat.mul_add, Nat.cast_mul, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
            mul_assoc] using h)
      have eq : l+m = b := by dsimp [m]; omega
      change F (2*(l+m))-F (2*l) ≤ (K*Real.sqrt 2)*(8*Real.sqrt (m:ℝ)-6) at inner
      rw [eq] at inner
      have hroot : Real.sqrt 2 * Real.sqrt (m:ℝ) ≤ Real.sqrt (r:ℝ) := by
        rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hsmall)
      have h2 : (4:ℝ)/3 ≤ Real.sqrt 2 := by
        have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
        nlinarith [Real.sqrt_nonneg 2]
      have hc : (Real.sqrt 2)*(8*Real.sqrt (m:ℝ)-6)+2 ≤ 8*Real.sqrt (r:ℝ)-6 := by
        linarith only [hroot,h2]
      nlinarith only [left,right,inner,mul_le_mul_of_nonneg_left hc hK]

/-- A bound on all aligned dyadic subwindows suffices for the same square-root rate
on an arbitrary window. The hypothesis includes only windows inside the one scored. -/
theorem interval_transfer {a r : ℕ} (hr : 0 < r) (f : ℕ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ s n, a ≤ s → s+n ≤ a+r → 0<n → IsDyadic s n →
      (∑ k ∈ range n, f (s+k)) ≤ K * Real.sqrt n) :
    (∑ k ∈ range r, f (a+k)) ≤ (8*K)*Real.sqrt r := by
  have hpre (s n : ℕ) : (∑ k ∈ range (s+n), f k) - ∑ k ∈ range s, f k =
      ∑ k ∈ range n, f (s+k) := by rw [sum_range_add]; abel
  have z := prefix_transfer r a (fun s ↦ ∑ k ∈ range s, f k) K hr hK
    (by intro s n hs hsn hn dy; rw [hpre]; exact h s n hs hsn hn dy)
  rw [hpre] at z
  linarith

end CSC2421.SharpDyadicCover
