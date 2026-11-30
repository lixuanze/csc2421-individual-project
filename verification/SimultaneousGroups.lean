import ScheduleMinimax

/-!
# Outgoing to incoming charges for complete groups

The outgoing learner is scored through the penultimate complete group, so every
gradient cap and every outgoing price used in the bound is local to the interval.
-/

open Finset

namespace MovementRegret.SimultaneousGroups

noncomputable section

/-- Squared length sum over the complete groups of a scoring interval. -/
def massSq (W : ℕ → ℝ) (a b : ℕ) : ℝ := ∑ j ∈ Icc a b, (W j)^2

/-- Outgoing energy for an auxiliary learner with incoming price twice the group length. -/
def energy (W g : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ j ∈ Ico a b, ((g j)^2 + 2 * W (j+1) * |g j|)

theorem mass_le_root {W : ℕ → ℝ} {a b t : ℕ} (ht : t ∈ Icc a b) :
    W t ≤ Real.sqrt (massSq W a b) := by
  have h : W t ^ 2 ≤ massSq W a b :=
    single_le_sum (fun j _ ↦ sq_nonneg (W j)) ht
  have hS : 0 ≤ massSq W a b := sum_nonneg fun j _ ↦ sq_nonneg (W j)
  by_contra! hh
  have hs := Real.sq_sqrt hS
  have hn := Real.sqrt_nonneg (massSq W a b)
  nlinarith

theorem energy_le_three_massSq {W g : ℕ → ℝ} {a b : ℕ}
    (hW : ∀ t ∈ Icc a b, 0 ≤ W t) (hg : ∀ t ∈ Ico a b, |g t| ≤ W t) :
    energy W g a b ≤ 3 * massSq W a b := by
  have hsub1 : Ico a b ⊆ Icc a b := by
    intro t ht
    exact mem_Icc.mpr ⟨(mem_Ico.mp ht).1, (mem_Ico.mp ht).2.le⟩
  have hsub2 : Ico (a+1) (b+1) ⊆ Icc a b := by
    intro t ht
    obtain ⟨hl, hu⟩ := mem_Ico.mp ht
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hpoint (t : ℕ) (ht : t ∈ Ico a b) :
      (g t)^2 + 2 * W (t+1) * |g t| ≤ 2 * (W t)^2 + (W (t+1))^2 := by
    have h0 := abs_nonneg (g t)
    have hs := (sq_le_sq₀ h0 (hW t (hsub1 ht))).2 (hg t ht)
    rw [sq_abs] at hs
    have hmem : t+1 ∈ Icc a b := by
      obtain ⟨hl, hu⟩ := mem_Ico.mp ht
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have ht' := mul_le_mul_of_nonneg_left (hg t ht) (hW (t+1) hmem)
    nlinarith [sq_nonneg (W t - W (t+1))]
  have hfirst : (∑ t ∈ Ico a b, (W t)^2) ≤ massSq W a b :=
    sum_le_sum_of_subset_of_nonneg hsub1 (fun t _ _ ↦ sq_nonneg (W t))
  have hnext : (∑ t ∈ Ico a b, (W (t+1))^2) ≤ massSq W a b := by
    rw [sum_Ico_add' (fun t ↦ (W t)^2) a b 1]
    exact sum_le_sum_of_subset_of_nonneg hsub2 (fun t _ _ ↦ sq_nonneg (W t))
  calc
    _ ≤ ∑ t ∈ Ico a b, (2 * (W t)^2 + (W (t+1))^2) :=
      sum_le_sum hpoint
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      linarith

/-- The completed interval uses outgoing accounting, plus just two endpoint charges. -/
theorem group_cost_identity (W score move : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ t ∈ Icc a b, (score t + 2 * W t * move t)) =
      (∑ t ∈ Ico a b, (score t + 2 * W (t+1) * move (t+1))) +
        score b + 2 * W a * move a := by
  have hscore : (∑ t ∈ Icc a b, score t) = (∑ t ∈ Ico a b, score t) + score b := by
    rw [← Nat.Ico_succ_right, sum_Ico_succ_top hab]
  have hmove : (∑ t ∈ Icc a b, 2 * W t * move t) =
      2 * W a * move a + ∑ t ∈ Ico a b, 2 * W (t+1) * move (t+1) := by
    rw [← Nat.Ico_succ_right, sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hab),
      sum_Ico_add' (fun t ↦ 2 * W t * move t) a b 1]
  rw [sum_add_distrib, sum_add_distrib, hscore, hmove]
  ring

/-- The outgoing guarantee gives a complete-group bound without any external group length. -/
theorem group_cost_of_outgoing (W g score move : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    {C L : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hW : ∀ t ∈ Icc a b, 1 ≤ W t) (hg : ∀ t ∈ Ico a b, |g t| ≤ W t)
    (hLast : score b ≤ W b) (hMove : move a ≤ 1)
    (hOut : ∀ A : ℝ, 1 ≤ A → (∀ t ∈ Ico a b, W t + 2 * W (t+1) ≤ A) →
      (∑ t ∈ Ico a b, (score t + 2 * W (t+1) * move (t+1))) ≤
        C * (L * A + Real.sqrt (L * energy W g a b) + 1)) :
    (∑ t ∈ Icc a b, (score t + 2 * W t * move t)) ≤
      9 * C * L * Real.sqrt (massSq W a b) := by
  let R := Real.sqrt (massSq W a b)
  have ha : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := mem_Icc.mpr ⟨hab, le_rfl⟩
  have hr : 1 ≤ R := (hW a ha).trans (mass_le_root ha)
  have hS : 0 ≤ massSq W a b := sum_nonneg fun j _ ↦ sq_nonneg (W j)
  have hR2 : R^2 = massSq W a b := Real.sq_sqrt hS
  have hcap (t : ℕ) (ht : t ∈ Ico a b) : W t + 2 * W (t+1) ≤ 3 * R := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp ht
    have h1 : W t ≤ R := mass_le_root (mem_Icc.mpr ⟨hl, hu.le⟩)
    have h2 : W (t+1) ≤ R := mass_le_root (mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith
  have hy := hOut (3*R) (by linarith) hcap
  have hV := energy_le_three_massSq (fun t ht ↦ (hW t ht).trans' zero_le_one) hg
  have hVL : L * energy W g a b ≤ (2 * L * R)^2 := by
    have h := mul_le_mul_of_nonneg_left hV (by linarith : 0 ≤ L)
    have hlinear : 3 * L ≤ 4 * L^2 := by
      nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ L - 1 by linarith)]
    have hsq := mul_le_mul_of_nonneg_right hlinear (sq_nonneg R)
    rw [← hR2] at h
    nlinarith only [h, hsq]
  have hRoot : Real.sqrt (L * energy W g a b) ≤ 2 * L * R :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hVL⟩
  have hEnd : score b + 2*W a*move a ≤ 3*R := by
    have h := mul_le_mul_of_nonneg_left hMove (by linarith [hW a ha] : 0 ≤ 2*W a)
    linarith [mass_le_root (W := W) ha, mass_le_root (W := W) hb]
  have hLR : 1 ≤ L * R := by
    nlinarith [mul_nonneg (show 0 ≤ L-1 by linarith) (show 0 ≤ R-1 by linarith)]
  have hCLR : R ≤ C * L * R := by
    have hc : 1 ≤ C*L := by
      nlinarith [mul_nonneg (show 0 ≤ C-1 by linarith) (show 0 ≤ L-1 by linarith)]
    simpa using mul_le_mul_of_nonneg_right hc (show 0 ≤ R by linarith)
  have hScale := mul_le_mul_of_nonneg_left hRoot (show 0 ≤ C by linarith)
  have hOne := mul_le_mul_of_nonneg_left hLR (show 0 ≤ C by linarith)
  rw [group_cost_identity W score move hab]
  change (∑ t ∈ Ico a b, _) + score b + 2 * W a * move a ≤ 9 * C * L * R
  nlinarith only [hy, hEnd, hScale, hOne, hCLR]

/-- The latter half of an interval-truncated forward block retains the price condition. -/
theorem fragment_suffix_covers {p a j n : ℕ} {G price : ℝ} (hG : 0 ≤ G)
    (hpa : p ≤ a) (hs : n / 2 < j) (hprice : G * (↑(a+j-p) : ℝ) ≤ price) :
    G * (↑(n-j) : ℝ) ≤ price := by
  apply MovementRegret.ScheduleMinimax.forward_suffix_covered hG hs
  apply le_trans _ hprice
  gcongr
  exact_mod_cast (show j ≤ a+j-p by omega)

end

end MovementRegret.SimultaneousGroups
