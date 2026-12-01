import SharpBinRate

/-! # From the class scores to regret on one interval

We construct each class energy by summing the energies of adjacent complete groups. This
module combines the written proof's fee, endpoint and per-class score estimates with the
dyadic theorem, uniformly over the horizon. The learner and its protocol are external inputs.
-/

namespace CSC2421.SharpAssembly

open Finset

/-- The energies of adjacent target pairs in a contiguous window count every group at most twice. -/
theorem pair_energy_le (G : ℕ → ℝ) (hG : ∀ i, 0 ≤ G i) (a n : ℕ) :
    ∑ i ∈ range n, (G (a+i)+G (a+i+1)) ≤ 2 * ∑ i ∈ range (n+1), G (a+i) := by
  have id : (∑ i ∈ range n, (G (a+i)+G (a+i+1))) + G a + G (a+n) =
      2 * ∑ i ∈ range (n+1), G (a+i) := by
    induction n with
    | zero => simp; ring
    | succ n ih =>
      rw [sum_range_succ (fun i ↦ G (a+i) + G (a+i+1)) n,
        sum_range_succ (fun i ↦ G (a+i)) (n+1)]
      simp only [Nat.add_succ]
      linarith
  linarith [hG a, hG (a+n)]

/-- Energy assigned to a weight class and parity. The targets run from a through a+n-1. -/
noncomputable def classEnergy (G : ℕ → ℝ) (side : ℕ → Bool) (bin : ℕ → ℕ)
    (a n : ℕ) (e : Bool) (k : ℕ) : ℝ :=
  ∑ i ∈ (range n).filter (fun i ↦ side (a+i) = e) with bin (a+i) = k,
    (G (a+i)+G (a+i+1))

/-- Any set of weight classes at a fixed parity accounts for at most twice the energy
of the complete groups. -/
theorem class_energy_le (G : ℕ → ℝ) (hG : ∀ i, 0 ≤ G i) (side : ℕ → Bool)
    (bin : ℕ → ℕ) (a n : ℕ) (e : Bool) (classes : Finset ℕ) :
    ∑ k ∈ classes, classEnergy G side bin a n e k ≤ 2 * ∑ i ∈ range (n+1), G (a+i) := by
  simp only [classEnergy, sum_fiberwise_eq_sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (pair_energy_le G hG a n)
  · exact fun _ hi ↦ (mem_filter.mp (mem_filter.mp hi).1).1
  · exact fun i _ _ ↦ add_nonneg (hG _) (hG _)

/-- A constant in front of the local class score estimate produces a universal constant in
front of the fifth-root multiplier. All physical and learner-specific inputs are listed. -/
theorem normalized_multiplier (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T a n : ℕ) (G : ℕ → ℝ) (side : ℕ → Bool) (bin : ℕ → ℕ)
      (score : Bool → ℕ → ℝ) (S nodes move edge value regret : ℝ),
      let F := (T : ℝ) ^ (1/5 : ℝ)
      let bins := range (Nat.log 2 (2*T)+1)
      1 ≤ T → (∀ i, 0 ≤ G i) → (∑ i ∈ range (n+1), G (a+i)) ≤ S → 1 ≤ S →
      nodes ≤ 3*F^2 → move ≤ F*(Real.sqrt S+1) →
      edge ≤ (2+Real.sqrt 2)*Real.sqrt (nodes*S) →
      Real.sqrt S/(4*Real.sqrt 3) ≤ value →
      (∀ e k, k ∈ bins → score e k ≤
        B * Real.sqrt (SharpBinRate.binCoefficient T k) *
          Real.sqrt (classEnergy G side bin a n e k)) →
      regret ≤ move + edge + (∑ k ∈ bins, score false k) + (∑ k ∈ bins, score true k) →
      regret ≤ C*F*value := by
  obtain ⟨K, hK, hclasses⟩ := SharpBinRate.sum_class_scores_le
  let L := 2 + (2+Real.sqrt 2)*Real.sqrt 3 + 2*B*K*Real.sqrt 2
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L*(4*Real.sqrt 3), by positivity, ?_⟩
  intro T a n G side bin score S nodes move edge value regret F bins
    hT hG htot hS hnodes hmove hedge hvalue hscore hregret
  have hS0 : 0 ≤ S := by linarith
  have hF : 0 < F := by dsimp [F]; exact Real.rpow_pos_of_pos (by exact_mod_cast hT) _
  have hroot : 1 ≤ Real.sqrt S := by
    apply (Real.le_sqrt (by norm_num) hS0).mpr
    simpa using hS
  have hmove' : move ≤ 2*F*Real.sqrt S := by
    calc
      move ≤ F*(Real.sqrt S+1) := hmove
      _ ≤ F*(Real.sqrt S+Real.sqrt S) := by gcongr
      _ = _ := by ring
  have hn : Real.sqrt (nodes*S) ≤ Real.sqrt 3*F*Real.sqrt S := by
    calc
      _ ≤ Real.sqrt ((3*F^2)*S) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hnodes hS0)
      _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 3*F^2),
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_sq hF.le]
  have hedge' := hedge.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hscores (e : Bool) : (∑ k ∈ bins, score e k) ≤ B*K*Real.sqrt 2*F*Real.sqrt S := by
    let E := classEnergy G side bin a n e
    have hE (k : ℕ) : 0 ≤ E k :=
      sum_nonneg fun i _ ↦ add_nonneg (hG _) (hG _)
    have he := (class_energy_le G hG side bin a n e bins).trans
      (mul_le_mul_of_nonneg_left htot (by norm_num : (0:ℝ) ≤ 2))
    have hbound := hclasses T hT E (2*S) hE he
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hbound
    calc
      _ ≤ ∑ k ∈ bins, B * (Real.sqrt (SharpBinRate.binCoefficient T k) * Real.sqrt (E k)) :=
        sum_le_sum fun k hk ↦ by simpa only [mul_assoc] using hscore e k hk
      _ = B * ∑ k ∈ bins, Real.sqrt (SharpBinRate.binCoefficient T k) * Real.sqrt (E k) :=
        (mul_sum ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hbound hB).trans_eq (by ring)
  have hscale := (div_le_iff₀ (by positivity : 0 < 4*Real.sqrt (3:ℝ))).mp hvalue
  calc
    regret ≤ L*F*Real.sqrt S := by
      dsimp [L]
      linarith only [hregret, hmove', hedge', hscores false, hscores true]
    _ ≤ L*F*(value*(4*Real.sqrt 3)) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

end CSC2421.SharpAssembly
