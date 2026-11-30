import DelayedMovement
import Mathlib.Data.Real.Sqrt

/-!
# Finite interval-local movement regret

The delayed-feedback accounting gives a reduction from the outgoing-price learner
to a bound in terms of the original internal transitions.
-/

namespace MovementRegret.LocalMovement

open Finset
open DelayedMovement

noncomputable section

abbrev Policy := (ℕ → ℝ) → ℕ → ℝ

def Causal (A : Policy) : Prop :=
  ∀ h h' t, (∀ s < t, h s = h' s) → A h t = A h' t

def cost (price h x : ℕ → ℝ) (a b : ℕ) (u : ℝ) : ℝ :=
  (∑ t ∈ Icc a b, h t * (x t - u)) +
  (∑ s ∈ Ioc a b, price s * |x s - x (s - 1)|)

def energy (price h : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ s ∈ Ioc a b, (h s ^ 2 + price s * |h s|)

def outgoingCost (price g x : ℕ → ℝ) (a b : ℕ) (u : ℝ) : ℝ :=
  (∑ t ∈ Ico a b, g t * (x t - u)) +
  (∑ t ∈ Ico a b, price (t + 1) * |x (t + 1) - x t|)

def outgoingEnergy (price g : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ t ∈ Ico a b, (g t ^ 2 + price (t + 1) * |g t|)

/-- Largest internal price, including zero to give a value to an empty interval of edges. -/
def localMax (price : ℕ → ℝ) (a b : ℕ) : ℝ := by
  classical
  exact (insert 0 ((Ioc a b).image price)).max' (by simp)

theorem localMax_nonneg (price : ℕ → ℝ) (a b : ℕ) : 0 ≤ localMax price a b := by
  classical
  exact Finset.le_max' _ _ (by simp)

theorem le_localMax (price : ℕ → ℝ) {a b s : ℕ} (hs : s ∈ Ioc a b) :
    price s ≤ localMax price a b := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))

theorem localMax_le (price : ℕ → ℝ) {a b : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s ∈ Ioc a b, price s ≤ M) : localMax price a b ≤ M := by
  classical
  apply (Finset.max'_le_iff _ _).mpr
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hM
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact h s hs

theorem outgoing_shift (price x : ℕ → ℝ) (a b : ℕ) :
    (∑ t ∈ Ico a b, price (t + 1) * |x (t + 1) - x t|) =
      ∑ s ∈ Ioc a b, price s * |x s - x (s - 1)| := by
  apply Finset.sum_bij (fun t _ ↦ t + 1)
  · intro t ht
    simp only [mem_Ico] at ht
    exact mem_Ioc.mpr (by omega)
  · intro t₁ _ t₂ _ hh
    omega
  · intro s hs
    simp only [mem_Ioc] at hs
    exact ⟨s - 1, mem_Ico.mpr (by omega), by omega⟩
  · intro t _
    simp

private theorem sqrt_budget {L K M V V' : ℝ}
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hKL : K ≤ L) (hM : 0 ≤ M)
    (hV : 0 ≤ V) (hV' : 0 ≤ V')
    (he : V' ≤ 5 * K * V + 9 * K ^ 2 * (1 + M)) :
    Real.sqrt (L * V') ≤ 3 * L * Real.sqrt V + 3 * L ^ 2 * (1 + M) := by
  let A := L * Real.sqrt V
  let B := L ^ 2 * (1 + M)
  have hLp : 0 ≤ L := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc₁ : L * (5 * K * V) ≤ 5 * A ^ 2 := by
    calc
      _ ≤ L * (5 * L * V) := by gcongr
      _ = _ := by dsimp [A]; rw [mul_pow, Real.sq_sqrt hV]; ring
  have hc₂ : L * (9 * K ^ 2 * (1 + M)) ≤ 9 * B ^ 2 := by
    have hLsq : L ≤ L ^ 2 := by nlinarith [mul_nonneg hLp (show 0 ≤ L - 1 by linarith)]
    have hMsq : 1 + M ≤ (1 + M) ^ 2 := by nlinarith [sq_nonneg M]
    calc
      _ ≤ L ^ 2 * (9 * L ^ 2 * (1 + M) ^ 2) := by gcongr
      _ = _ := by dsimp [B]; ring
  have hbound := mul_le_mul_of_nonneg_left he hLp
  have hsq := Real.sq_sqrt (mul_nonneg hLp hV')
  have hroot := Real.sqrt_nonneg (L * V')
  have htarget : 0 ≤ 3 * A + 3 * B := by positivity
  have hfinalsq : (Real.sqrt (L * V')) ^ 2 ≤ (3 * A + 3 * B) ^ 2 := by
    rw [hsq]
    nlinarith only [hc₁, hc₂, hbound, sq_nonneg A, mul_nonneg hA hB]
  have hfinal : Real.sqrt (L * V') ≤ 3 * A + 3 * B :=
    (sq_le_sq₀ hroot htarget).mp hfinalsq
  dsimp [A, B] at hfinal
  linarith

/-- Composes the finite delay comparison and local energy bound with a single
outgoing-price trajectory. The explicit logarithm parameter is supplied by its construction. -/
theorem interval_bound_of_outgoing
    {price threshold h x : ℕ → ℝ} {T K : ℕ} {release : ℕ → ℕ}
    (rule : ReleaseRule price threshold T release)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T) {δ M C L u : ℝ}
    (hδ : 0 ≤ δ) (hδT : δ * ((T : ℝ) + 1) ≤ 1)
    (hM : 0 ≤ M) (hLocal : ∀ s ∈ Ioc a b, price s ≤ M)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hKL : (K : ℝ) ≤ L)
    (hPrice : ∀ s ≤ T, 0 ≤ price s)
    (hSlope : ∀ s ≤ T, |h s| ≤ 1)
    (hThreshold : ∀ s ≤ T, |h s| ≤ threshold s)
    (hUpper : ∀ s ≤ T, threshold s ≤ 2 * (price s + |h s| + δ))
    (hCard : ∀ s ≤ T, (pending release s).card ≤ K)
    (hX : ∀ t ≤ T, |x t| ≤ 1) (hU : |u| ≤ 1)
    (hout : outgoingCost (fun s ↦ ((K : ℝ) + 1) * price s)
        (deliveredGradient release h) x a b u ≤
      C * (L * ((K : ℝ) + ((K : ℝ) + 1) * M) + Real.sqrt
        (L * outgoingEnergy (fun s ↦ ((K : ℝ) + 1) * price s)
          (deliveredGradient release h) a b) + 1)) :
    cost price h x a b u ≤
      10 * C * (L ^ 2 * (1 + M) + L * Real.sqrt (energy price h a b)) := by
  let g := deliveredGradient release h
  let μ := fun s ↦ ((K : ℝ) + 1) * price s
  let V := energy price h a b
  let E := outgoingEnergy μ g a b
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL : 1 ≤ L := hK'.trans hKL
  have hV : 0 ≤ V := by
    apply sum_nonneg
    intro s hs
    have hp := hPrice s ((mem_Ioc.mp hs).2.trans hb)
    positivity
  have hE : 0 ≤ E := by
    apply sum_nonneg
    intro t ht
    have hlt := (mem_Ico.mp ht).2
    have hp := hPrice (t + 1) (by omega)
    dsimp [μ]
    positivity
  have hd := delay_comparison rule x u hab hb hPrice hThreshold hCard hSlope hX hU
  have hd' : cost price h x a b u ≤ outgoingCost μ g x a b u + 4 * (K : ℝ) := by
    unfold outgoingCost
    rw [outgoing_shift]
    exact hd
  have hv := delay_internal_energy_le rule hab hb hδ hM hLocal hPrice hSlope hUpper hCard
  have hround : (∑ s ∈ Ioc a b, δ * |h s|) ≤ 1 := by
    calc
      _ ≤ ∑ _s ∈ Ioc a b, δ := by
        apply sum_le_sum
        intro s hs
        simpa using mul_le_mul_of_nonneg_left (hSlope s ((mem_Ioc.mp hs).2.trans hb)) hδ
      _ ≤ δ * ((T : ℝ) + 1) := by
        simp only [sum_const, nsmul_eq_mul]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hδ
        have hc : (Ioc a b).card ≤ T + 1 := by
          rw [← card_range (T + 1)]
          apply card_le_card
          intro s hs
          exact mem_range.mpr (by have := (mem_Ioc.mp hs).2; omega)
        exact_mod_cast hc
      _ ≤ 1 := hδT
  have hsplit : (∑ s ∈ Ioc a b, (h s ^ 2 + price s * |h s| + δ * |h s|)) =
      V + ∑ s ∈ Ioc a b, δ * |h s| := sum_add_distrib
  rw [hsplit] at hv
  change E ≤ (3 * (K : ℝ) + 2) * (V + _) + _ at hv
  have hEbound : E ≤ 5 * (K : ℝ) * V + 9 * (K : ℝ) ^ 2 * (1 + M) := by
    have haux : (3 * (K : ℝ) + 2) * (V + ∑ s ∈ Ioc a b, δ * |h s|) ≤
        (5 * (K : ℝ)) * (V + 1) := by
      gcongr
      linarith
    nlinarith only [haux, hv,
      mul_nonneg (show 0 ≤ (K : ℝ) - 1 by linarith) (by positivity : 0 ≤ (K : ℝ)),
      mul_nonneg (mul_nonneg (show 0 ≤ (K : ℝ) - 1 by linarith)
        (by positivity : 0 ≤ (K : ℝ))) hM,
      mul_nonneg (sq_nonneg (K : ℝ)) hM]
  have hsqrt := sqrt_budget hL (show 0 ≤ (K : ℝ) by positivity) hKL hM hV hE hEbound
  have hp : L * ((K : ℝ) + ((K : ℝ) + 1) * M) ≤ 2 * (L ^ 2 * (1 + M)) := by
    have hh : (K : ℝ) + ((K : ℝ) + 1) * M ≤ 2 * L * (1 + M) := by
      calc
        _ ≤ L + (L + 1) * M := by gcongr
        _ ≤ 2 * L * (1 + M) := by
          nlinarith only [hL, mul_nonneg (show 0 ≤ L - 1 by linarith) hM]
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ L by linarith)
    nlinarith only [hh']
  have hbase : L ≤ L ^ 2 * (1 + M) := by
    have hh : L ≤ L ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ L - 1 by linarith) (by positivity : 0 ≤ L)]
    nlinarith only [hh, mul_nonneg (sq_nonneg L) hM]
  change outgoingCost μ g x a b u ≤ C * (L * _ + Real.sqrt (L * E) + 1) at hout
  have hc : cost price h x a b u ≤ C * (6 * (L ^ 2 * (1 + M)) + 3 * (L * Real.sqrt V)) +
      4 * (K : ℝ) := by
    refine hd'.trans (add_le_add_right (hout.trans ?_) _)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  change cost price h x a b u ≤ 10 * C * (L ^ 2 * (1 + M) + L * Real.sqrt V)
  have hb0 : 0 ≤ L ^ 2 * (1 + M) := by positivity
  have hv0 : 0 ≤ L * Real.sqrt V := by positivity
  nlinarith only [hc, hKL, hbase, mul_nonneg (show 0 ≤ C - 1 by linarith) hb0,
    mul_nonneg (show 0 ≤ C by linarith) hv0]

/-- A causal action policy with a bound on all outgoing scoring intervals. -/
def OutgoingGuarantee (A : Policy) (price : ℕ → ℝ) (T : ℕ) (H L C : ℝ) : Prop :=
  Causal A ∧ ∀ g : ℕ → ℝ, (∀ t ≤ T, |g t| ≤ H) →
    (∀ t ≤ T, |A g t| ≤ 1) ∧
      ∀ a b : ℕ, a ≤ b → b ≤ T → ∀ M u : ℝ, 0 ≤ M → |u| ≤ 1 →
        (∀ t ∈ Ico a b, price (t + 1) ≤ M) →
          outgoingCost price g (A g) a b u ≤
            C * (L * (H + M) + Real.sqrt (L * outgoingEnergy price g a b) + 1)

/-- A single causal policy controls every scoring interval for every legal slope stream. -/
def LocalGuarantee (A : Policy) (price : ℕ → ℝ) (T : ℕ) (L C : ℝ) : Prop :=
  Causal A ∧ ∀ h : ℕ → ℝ, (∀ t ≤ T, |h t| ≤ 1) →
    (∀ t ≤ T, |A h t| ≤ 1) ∧
      ∀ a b : ℕ, a ≤ b → b ≤ T → ∀ u : ℝ, |u| ≤ 1 →
        cost price h (A h) a b u ≤
          C * (L ^ 2 * (1 + localMax price a b) + L * Real.sqrt (energy price h a b))

/-- The finite feedback-release schedule as a function of the observed slope stream. -/
structure DelayKernel (price : ℕ → ℝ) (T K : ℕ) (δ : ℝ) where
  threshold : (ℕ → ℝ) → ℕ → ℝ
  release : (ℕ → ℝ) → ℕ → ℕ
  legal : ∀ h : ℕ → ℝ, (∀ s ≤ T, |h s| ≤ 1) →
    ReleaseRule price (threshold h) T (release h) ∧
    (∀ s ≤ T, |h s| ≤ threshold h s) ∧
    (∀ s ≤ T, threshold h s ≤ 2 * (price s + |h s| + δ)) ∧
    (∀ s ≤ T, (pending (release h) s).card ≤ K)
  feedback_causal : ∀ h h' : ℕ → ℝ, ∀ t, (∀ s ≤ t, h s = h' s) →
    deliveredGradient (release h) h t = deliveredGradient (release h') h' t

/-- Composing a causal outgoing policy with the legal release kernel proves the
interval-local bound on the very same action policy for all intervals. -/
theorem causal_local_of_outgoing
    {price : ℕ → ℝ} {T K : ℕ} {δ L C : ℝ} (D : DelayKernel price T K δ)
    (hδ : 0 ≤ δ) (hδT : δ * ((T : ℝ) + 1) ≤ 1)
    (hK : 1 ≤ K) (hKL : (K : ℝ) ≤ L) (hC : 1 ≤ C)
    (hPrice : ∀ s ≤ T, 0 ≤ price s)
    {A : Policy}
    (hA : OutgoingGuarantee A (fun s ↦ ((K : ℝ) + 1) * price s) T K L C) :
    LocalGuarantee (fun h ↦ A (deliveredGradient (D.release h) h)) price T L (10 * C) := by
  refine ⟨?_, ?_⟩
  · intro h h' t hagree
    apply hA.1
    intro s hs
    exact D.feedback_causal h h' s (fun i hi ↦ hagree i (hi.trans_lt hs))
  · intro h hSlope
    obtain ⟨rule, hThreshold, hUpper, hCard⟩ := D.legal h hSlope
    let g := deliveredGradient (D.release h) h
    have hG : ∀ t ≤ T, |g t| ≤ (K : ℝ) := by
      intro t ht
      exact deliveredGradient_bound (D.release h) h t K
        (fun i hi ↦ hSlope i (hi.trans ht)) (hCard t ht)
    obtain ⟨hX, hout⟩ := hA.2 g hG
    refine ⟨hX, ?_⟩
    intro a b hab hb u hU
    let M := localMax price a b
    have hM : 0 ≤ M := localMax_nonneg price a b
    have hLocal : ∀ s ∈ Ioc a b, price s ≤ M := fun _ hs ↦ le_localMax price hs
    apply interval_bound_of_outgoing rule hab hb hδ hδT hM hLocal hC hK hKL hPrice
      hSlope hThreshold hUpper hCard hX hU
    apply hout a b hab hb (((K : ℝ) + 1) * M) u (by positivity) hU
    intro t ht
    simp only [mem_Ico] at ht
    exact mul_le_mul_of_nonneg_left (hLocal (t + 1) (mem_Ioc.mpr (by omega))) (by positivity)

end

end MovementRegret.LocalMovement
