import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Selecting a comparison rate in the outgoing movement calculation
-/

namespace MovementRegret.OutgoingTuning

/-- A positive grid rate at most the target and at least half the target. -/
theorem exists_grid_rate (base target : ℝ) (n : ℕ)
    (htarget : 0 < target) (htop : target ≤ base)
    (hbottom : base / (2 : ℝ) ^ n ≤ target) :
    ∃ j ≤ n, target / 2 ≤ base / (2 : ℝ) ^ j ∧ base / (2 : ℝ) ^ j ≤ target := by
  let valid : ℕ → Prop := fun j ↦ base / (2 : ℝ) ^ j ≤ target
  let h : ∃ j, valid j := ⟨n, hbottom⟩
  let j := Nat.find h
  have hj : j ≤ n := Nat.find_min' h hbottom
  have hvalid : base / (2 : ℝ) ^ j ≤ target := Nat.find_spec h
  refine ⟨j, hj, ?_, hvalid⟩
  cases hjval : j with
  | zero =>
    simpa [hjval] using (show target / 2 ≤ base by linarith)
  | succ k =>
    have hprev : ¬ valid k := Nat.find_min h (show k < Nat.find h by change k < j; omega)
    change ¬ base / (2 : ℝ) ^ k ≤ target at hprev
    rw [pow_succ, ← div_div]
    exact (div_le_div_of_nonneg_right (le_of_lt (lt_of_not_ge hprev)) (by norm_num))

/-- The rate-grid comparison bound implies the square-root outgoing rate. -/
theorem tuned_rate_bound {L H M V r : ℝ}
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hlo : (1 / 8192 : ℝ) / (H + M + Real.sqrt (L * V) / L) ≤ r)
    (hhi : r ≤ (1 / 4096 : ℝ) / (H + M + Real.sqrt (L * V) / L)) :
    L / r + 72 * r * V + 72 * M + 1 ≤
      8300 * (L * (H + M) + Real.sqrt (L * V) + 1) := by
  let S := Real.sqrt (L * V)
  let D := H + M + S / L
  have hL' : 0 < L := by linarith
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hD : 0 < D := by dsimp [D]; positivity
  have hr : 0 < r := (div_pos (by norm_num : (0 : ℝ) < 1 / 8192) hD).trans_le hlo
  have hld : L * D = L * (H + M) + S := by dsimp [D]; field_simp; ring
  have hsq : S ^ 2 = L * V := Real.sq_sqrt (mul_nonneg hL'.le hV)
  have hDS : V ≤ D * S := by
    have h : S / L * S = V := by
      calc
        _ = S ^ 2 / L := by ring
        _ = V := by rw [hsq, mul_comm L V, mul_div_cancel_right₀ V hL'.ne']
    dsimp [D]
    rw [add_mul, h]
    linarith [mul_nonneg (show 0 ≤ H + M by linarith) hS]
  have hlow := (div_le_iff₀ hD).mp hlo
  have hhigh := (le_div_iff₀ hD).mp hhi
  have h1 : L / r ≤ 8192 * (L * (H + M) + S) := by
    apply (div_le_iff₀ hr).mpr
    rw [← hld]
    have hh := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 8192 * L by positivity)
    calc
      L = (8192 * L) * (1 / 8192) := by ring
      _ ≤ (8192 * L) * (r * D) := hh
      _ = _ := by ring
  have h2 : 72 * r * V ≤ S := by
    have hh := mul_le_mul_of_nonneg_left hDS (show 0 ≤ 72 * r by positivity)
    have hh' := mul_le_mul_of_nonneg_right hhigh (show 0 ≤ 72 * S by positivity)
    calc
      _ ≤ 72 * r * (D * S) := hh
      _ = (r * D) * (72 * S) := by ring
      _ ≤ _ := hh'
      _ ≤ S := by linarith
  have h3 : M ≤ L * (H + M) := by
    nlinarith only [mul_nonneg (show 0 ≤ L - 1 by linarith) hM,
      mul_nonneg hL'.le (show 0 ≤ H by linarith)]
  nlinarith only [h1, h2, h3, mul_nonneg hL'.le (show 0 ≤ H + M by linarith), hS]

/-- The finite grid covers the interval-specific tuned rate and keeps it eligible. -/
theorem eligible_grid_rate {L H M V : ℝ} (n : ℕ)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hspan : H + M + Real.sqrt (L * V) / L ≤ H * (2 : ℝ) ^ n) :
    ∃ j ≤ n,
      let r := ((1 / 4096 : ℝ) / H) / (2 : ℝ) ^ j
      0 < r ∧ r * (H + M) ≤ 1 / 4096 ∧
      L / r + 72 * r * V + 72 * M + 1 ≤
        8300 * (L * (H + M) + Real.sqrt (L * V) + 1) := by
  let S := Real.sqrt (L * V)
  let D := H + M + S / L
  let ε : ℝ := 1 / 4096
  have hH' : 0 < H := by linarith
  have hSL : 0 ≤ S / L := by positivity
  have hHD : H ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := hH'.trans_le hHD
  have hε : 0 < ε := by norm_num [ε]
  have htop : ε / D ≤ ε / H := div_le_div_of_nonneg_left hε.le hH' hHD
  have hbottom : (ε / H) / (2 : ℝ) ^ n ≤ ε / D := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hε.le hD hspan
  obtain ⟨j, hj, hlo, hhi⟩ :=
    exists_grid_rate (ε / H) (ε / D) n (div_pos hε hD) htop hbottom
  let r := (ε / H) / (2 : ℝ) ^ j
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨j, hj, hr, ?_, ?_⟩
  · have hmul : r * D ≤ ε := (le_div_iff₀ hD).mp hhi
    have hh : H + M ≤ D := by dsimp [D]; linarith
    exact (mul_le_mul_of_nonneg_left hh hr.le).trans hmul
  · have hlo' : (1 / 8192 : ℝ) / D ≤ r := by
      calc
        _ = (ε / D) / 2 := by dsimp [ε]; ring
        _ ≤ r := hlo
    exact tuned_rate_bound hL hH hM hV hlo' hhi

/-- Interpolates the two sign comparisons without changing the trajectory. -/
theorem interpolate_signs {f : ℝ → ℝ} {A B C u : ℝ}
    (hform : ∀ z, f z = A - B * z) (hu : |u| ≤ 1)
    (hneg : f (-1) ≤ C) (hpos : f 1 ≤ C) : f u ≤ C := by
  have hu' := abs_le.mp hu
  rw [hform] at hneg hpos ⊢
  by_cases hs : 0 ≤ B
  · have hmin := mul_le_mul_of_nonneg_left hu'.1 hs
    linarith
  · have hmax := mul_le_mul_of_nonpos_left hu'.2 (le_of_not_ge hs)
    linarith

/-- The weighted mass received at retirement is at most the mass removed. -/
theorem weighted_transfer_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (retired : Finset ι) (seed : ι → ι) (rate w : ι → ℝ)
    (hw : ∀ j ∈ retired, 0 ≤ w j)
    (hrate : ∀ j ∈ retired, rate (seed j) ≤ rate j) :
    (∑ i, rate i * (∑ j ∈ retired.filter (fun j ↦ seed j = i), w j)) ≤
      ∑ j ∈ retired, rate j * w j := by
  calc
    _ = ∑ i : ι, ∑ j ∈ retired, if seed j = i then rate i * w j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    _ = ∑ j ∈ retired, rate (seed j) * w j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_ite_eq Finset.univ (seed j)]
      simp
    _ ≤ _ := Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hrate j hj) (hw j hj)

end MovementRegret.OutgoingTuning
