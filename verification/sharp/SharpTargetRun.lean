import SharpRouting
import SharpAssembly
import SharpTargetFeedback

/-! # The targets actually issued by the parity/bin copies, and their joint score -/

namespace CSC2421.SharpTargetRun

open Finset SharpRouting
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def weight (blocks : ℕ → Finset ℕ) (w : ℕ → ℕ) (j : ℕ) := ∑ i ∈ blocks j, w i

def adjacent (W : ℕ → ℕ) (j : ℕ) := W j + W (j+1)

theorem adjacent_total (W : ℕ → ℕ) (J T : ℕ) (hlast : W J = 0)
    (htotal : ∑ j ∈ range J, W j ≤ T) : ∑ j ∈ range J, adjacent W j ≤ 2*T := by
  have he : (∑ j ∈ range J, W (j+1)) + W 0 = ∑ j ∈ range (J+1), W j := by
    exact (sum_range_succ' W J).symm
  rw [sum_range_succ, hlast, add_zero] at he
  simp only [adjacent, sum_add_distrib]
  omega

/-- Known scale and copy, evaluated at the member's actual chronological rank. -/
def target (master : ℕ → (ℕ → E) → ℕ → E) (J T : ℕ) (H : ℕ → ℕ) (h : ℕ → E) (j : ℕ) : E :=
  let k := bin T (H j)
  let s := pool J T H (decide (j % 2 = 1)) k
  master s.card (localVector s (fun i ↦ (scale T k)⁻¹ • h i)) (rank s j)

def scores (J T : ℕ) (H : ℕ → ℕ) (a n : ℕ) (f : ℕ → ℝ) (e : Bool) (k : ℕ) : ℝ :=
  ∑ i ∈ (range n).filter (fun i ↦ a+i ∈ pool J T H e k), f (a+i)

theorem scores_sum (J T : ℕ) (H : ℕ → ℕ) (a n : ℕ) (f : ℕ → ℝ)
    (hend : a+n ≤ J) (hH : ∀ j < J, 0 < H j ∧ H j ≤ 2*T) :
    let bins := range (Nat.log 2 (2*T)+1)
    (∑ k ∈ bins, scores J T H a n f false k) +
      (∑ k ∈ bins, scores J T H a n f true k) = ∑ i ∈ range n, f (a+i) := by
  intro bins
  have byside (e : Bool) : (∑ k ∈ bins, scores J T H a n f e k) =
      ∑ i ∈ (range n).filter (fun i ↦ decide ((a+i)%2 = 1) = e), f (a+i) := by
    let side := (range n).filter (fun i ↦ decide ((a+i)%2 = 1) = e)
    have member (i : ℕ) (hi : i ∈ range n) : a+i < J := by
      have := mem_range.mp hi
      omega
    have hs (k : ℕ) : ((range n).filter (fun i ↦ a+i ∈ pool J T H e k)) =
        side.filter (fun i ↦ bin T (H (a+i)) = k) := by
      ext i
      simp only [pool, side, mem_filter, mem_range]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.2.1⟩, h.2.2.2⟩, fun h ↦ ⟨h.1.1, by have := h.1.1; omega, h.1.2, h.2⟩⟩
    simp only [scores, hs]
    apply sum_fiberwise_of_maps_to
    intro i hi
    have hv := hH (a+i) (member i (mem_filter.mp hi).1)
    exact (bin_spec hv.1 hv.2).1
  rw [byside, byside]
  rw [show ((range n).filter (fun i ↦ decide ((a+i)%2 = 1) = true)) =
      ((range n).filter (fun i ↦ ¬decide ((a+i)%2 = 1) = false)) by ext; simp]
  apply sum_filter_add_sum_filter_not

def Learns (master : ℕ → (ℕ → E) → ℕ → E) (u : E) : Prop :=
  ∀ (v : ℕ → E) (N a r : ℕ), 0 < r → a+r ≤ N → (∀ t < N, ‖v t‖ ≤ 1) →
    (∑ t ∈ range r, ⟪v (a+t), master N v (a+t) - u⟫_ℝ) ≤
      56*Real.log (2*N)*Real.sqrt r

/-- Run the normalized learner on its actual subsequence. Both the chosen predictions and
the selected targets on the physical window are computed here. -/
theorem routed_regret {J T a n : ℕ} (hT : 0 < T) (H : ℕ → ℕ) (h : ℕ → E)
    (hH : ∀ j < J, 0 < H j ∧ H j ≤ 2*T) (hnorm : ∀ j < J, ‖h j‖ ≤ H j)
    (master : ℕ → (ℕ → E) → ℕ → E) (u : E) (hl : Learns master u) (e : Bool) (k : ℕ) :
    let s := pool J T H e k
    let U := (range n).filter (fun i ↦ a+i ∈ s)
    scores J T H a n (fun j ↦ ⟪h j, target master J T H h j - u⟫_ℝ) e k ≤
      56*Real.log (2*s.card)*(scale T k*Real.sqrt U.card) := by
  intro s U
  let τ := scale T k
  have hτ : 0 < τ := by dsimp [τ, scale]; positivity
  let v := localVector s (fun j ↦ τ⁻¹ • h j)
  have hv (t : ℕ) : ‖v t‖ ≤ 1 := by
    apply localVector_bound
    intro j hj
    obtain ⟨hjJ, _, hjk⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hjJ
    have hb := (bin_spec (hH j hj').1 (hH j hj').2).2.2
    rw [hjk] at hb
    exact SharpClassScores.unit_feedback _ hτ (hnorm j hj') hb
  let score := fun t ↦ ⟪v t, master s.card v t - u⟫_ℝ
  have eqn (i : ℕ) (hi : i ∈ U) :
      ⟪h (a+i), target master J T H h (a+i) - u⟫_ℝ = τ*score (rank s (a+i)) := by
    have hj := (mem_filter.mp hi).2
    obtain ⟨_, hside, hbin⟩ := mem_filter.mp hj
    simp only [target, hbin, hside]
    change _ = τ*⟪localVector s _ (rank s (a+i)), master s.card v (rank s (a+i)) - u⟫_ℝ
    rw [localVector_at _ _ hj, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  have hid : scores J T H a n (fun j ↦ ⟪h j, target master J T H h j-u⟫_ℝ) e k =
      τ*∑ t ∈ range U.card, score (rank s a+t) := by
    change (∑ i ∈ U, _) = _
    rw [sum_congr rfl eqn, ← mul_sum]
    congr 1
    change (∑ i ∈ (range n).filter (fun i ↦ a+i ∈ s), _) = _
    rw [window_sum, ← window_card]
  rw [hid]
  by_cases hr : U.card = 0
  · simp [hr]
  have hadd : rank s a + U.card = rank s (a+n) := by
    rw [show U.card = _ from window_card s a n]
    have := rank_mono s (show a ≤ a+n by omega)
    omega
  have hb := hl v s.card (rank s a) U.card (Nat.pos_of_ne_zero hr)
    (hadd.trans_le (rank_le_card s _)) (fun t _ ↦ hv t)
  exact (mul_le_mul_of_nonneg_left hb hτ.le).trans_eq (by ring)

/-- Score each bin from the actual normalized vector sequence, count of groups, and their
physical block weights. The caller supplies no per-bin estimate. -/
theorem score_bound {J T a n : ℕ} (hT : 0 < T) (hend : a+n ≤ J)
    (blocks : ℕ → Finset ℕ) (w : ℕ → ℕ) (master : ℕ → (ℕ → E) → ℕ → E)
    (h : ℕ → E) (u : E) (hl : Learns master u)
    (hlast : weight blocks w J = 0) (htotal : ∑ j ∈ range J, weight blocks w j ≤ T)
    (hpos : ∀ j < J, 0 < weight blocks w j)
    (hnorm : ∀ j < J, ‖h j‖ ≤ adjacent (weight blocks w) j)
    (hc : ∀ j, ((blocks j).card:ℝ) ≤ 1 + Real.sqrt T/(T:ℝ)^(1/5:ℝ) +
      Real.sqrt ((weight blocks w j : ℝ)/(T:ℝ)^(1/5:ℝ))) (e : Bool) (k : ℕ) :
    let H := adjacent (weight blocks w)
    let G := fun j ↦ ∑ i ∈ blocks j, (w i:ℝ)^2
    scores J T H a n (fun j ↦ ⟪h j, target master J T H h j-u⟫_ℝ) e k ≤
      336*Real.sqrt (SharpBinRate.binCoefficient T k)*
        Real.sqrt (SharpAssembly.classEnergy G (fun j ↦ decide (j%2=1)) (fun j ↦ bin T (H j)) a n e k) := by
  intro H G
  let s := pool J T H e k
  let U := (range n).filter (fun i ↦ a+i ∈ s)
  let F := (T:ℝ)^(1/5:ℝ)
  let d := 1+Real.sqrt T/F
  let τ := scale T k
  have hd : 0 ≤ d := by dsimp [d,F]; positivity
  have hmass : ∑ j ∈ range J, H j ≤ 2*T := adjacent_total _ _ _ hlast htotal
  have hH (j : ℕ) (hj : j < J) : 0 < H j ∧ H j ≤ 2*T :=
    ⟨lt_of_lt_of_le (hpos j hj) (Nat.le_add_right ..),
      (single_le_sum (f := H) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hj)).trans hmass⟩
  have hbin (j : ℕ) (hj : j ∈ s) : τ/2 < H j ∧ (H j:ℝ) ≤ τ := by
    obtain ⟨hjJ, _, hjk⟩ := mem_filter.mp hj
    have hh := hH j (mem_range.mp hjJ)
    simpa only [hjk] using (bin_spec hh.1 hh.2).2
  have hU : U = ((range n).filter (fun i ↦ decide ((a+i)%2=1) = e)).filter
      (fun i ↦ bin T (H (a+i))=k) := by
    ext i
    simp only [U,s,pool,mem_filter,mem_range]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.2.1⟩, h.2.2.2⟩, fun h ↦ ⟨h.1.1, by have := h.1.1; omega, h.1.2, h.2⟩⟩
  let S := SharpAssembly.classEnergy G (fun j ↦ decide (j%2=1)) (fun j ↦ bin T (H j)) a n e k
  have hS : 0 ≤ S := by dsimp [S,SharpAssembly.classEnergy,G]; positivity
  let score := scores J T H a n (fun j ↦ ⟪h j, target master J T H h j-u⟫_ℝ) e k
  have hb := routed_regret (a:=a) (n:=n) hT H h hH hnorm master u hl e k
  by_cases hsc : s.card = 0
  · have he : pool J T H e k = ∅ := card_eq_zero.mp hsc
    simp [scores, he]; positivity
  have localBound := SharpClassScores.class_score U (fun i ↦ blocks (a+i)) (fun i ↦ (w i:ℝ))
    (fun i ↦ (H (a+i):ℝ)) (N:=s.card) (k:=k) (F:=F) (d:=d) (τ:=τ) (C:=56) (score:=score)
    (Nat.pos_of_ne_zero hsc) (pool_card hT H e k (fun j hj ↦ (hH j hj).1) hmass)
    (by dsimp [F]; positivity) hd (by dsimp [τ,scale]; positivity) (by norm_num) (fun i ↦ Nat.cast_nonneg _)
    (by intro j _; simp [H,adjacent, weight, Nat.add_assoc])
    (fun j hj ↦ hbin _ (mem_filter.mp hj).2)
    (by intro j; simpa [d,F,weight] using hc (a+j)) hb
  have heq : (∑ j ∈ U, ((∑ i ∈ blocks (a+j), (w i:ℝ)^2) +
      ∑ i ∈ blocks (a+(j+1)), (w i:ℝ)^2)) = S := by
    rw [hU]; rfl
  rw [heq, Real.sqrt_mul (add_nonneg hd (Real.sqrt_nonneg _))] at localBound
  have hcoef : Real.sqrt (SharpBinRate.binCoefficient T k) =
      ((k:ℝ)+1)*Real.sqrt (d+Real.sqrt (τ/F)) := by
    rw [SharpBinRate.binCoefficient, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    rfl
  rw [hcoef]
  exact localBound.trans_eq (by ring)

end
end CSC2421.SharpTargetRun
