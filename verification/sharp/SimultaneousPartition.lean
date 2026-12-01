import Mathlib.Tactic

/-!
# Price-determined forward blocks

Rounds are indexed from zero. A block ends at the horizon or immediately before an
entering price below the gradient bound times its current length.
-/

open Finset

namespace CSC2421.SimultaneousPartition

/-- The start of the current block depends only on the prices up to this round. -/
noncomputable def blockStart (G : ℝ) (price : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    let r := blockStart G price t
    if price (t + 1) < G * ((t + 1 - r : ℕ) : ℝ) then t + 1 else r

/-- The number of rounds played so far in the current block, including the current round. -/
noncomputable def blockLength (G : ℝ) (price : ℕ → ℝ) (t : ℕ) : ℕ :=
  t + 1 - blockStart G price t

/-- The transition entering the next round starts a block. -/
abbrev cutAfter (G : ℝ) (price : ℕ → ℝ) (t : ℕ) : Prop :=
  price (t + 1) < G * (blockLength G price t : ℝ)

theorem blockStart_succ (G : ℝ) (price : ℕ → ℝ) (t : ℕ) :
    blockStart G price (t + 1) =
      if cutAfter G price t then t + 1 else blockStart G price t := rfl

theorem blockStart_le (G : ℝ) (price : ℕ → ℝ) (t : ℕ) :
    blockStart G price t ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [blockStart_succ]
    split <;> omega

theorem blockStart_mono (G : ℝ) (price : ℕ → ℝ) : Monotone (blockStart G price) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [blockStart_succ]
  split
  · exact (blockStart_le G price t).trans (Nat.le_succ _)
  · exact le_rfl

theorem blockLength_pos (G : ℝ) (price : ℕ → ℝ) (t : ℕ) :
    0 < blockLength G price t := by
  have h := blockStart_le G price t
  unfold blockLength
  omega

theorem blockStart_congr {G : ℝ} {price price' : ℕ → ℝ} {t : ℕ}
    (h : ∀ s ≤ t, price s = price' s) :
    blockStart G price t = blockStart G price' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht := ih fun s hs ↦ h s (hs.trans (Nat.le_succ _))
    rw [blockStart_succ, blockStart_succ]
    unfold cutAfter blockLength
    rw [ht, h (t + 1) le_rfl]

theorem incoming_price_ge_of_not_cut {G : ℝ} {price : ℕ → ℝ} {t : ℕ}
    (h : ¬cutAfter G price t) : G * (blockLength G price t : ℝ) ≤ price (t + 1) :=
  le_of_not_gt h

/-- The terminal round ends its block even if the price rule would continue it. -/
abbrev endsBlock (T : ℕ) (G : ℝ) (price : ℕ → ℝ) (t : ℕ) : Prop :=
  t < T ∧ (t + 1 = T ∨ cutAfter G price t)

private theorem exists_block_end {T t : ℕ} {G : ℝ} {price : ℕ → ℝ} (ht : t < T) :
    ∃ r, t ≤ r ∧ endsBlock T G price r := by
  refine ⟨T - 1, by omega, ?_⟩
  exact ⟨by omega, Or.inl (by omega)⟩

/-- The least block endpoint at or after the current round. Outside the horizon it returns
the current round. -/
noncomputable def blockEnd (T : ℕ) (G : ℝ) (price : ℕ → ℝ) (t : ℕ) : ℕ :=
  if ht : t < T then Nat.find (exists_block_end (G := G) (price := price) ht) else t

theorem blockEnd_spec {T t : ℕ} {G : ℝ} {price : ℕ → ℝ} (ht : t < T) :
    t ≤ blockEnd T G price t ∧ endsBlock T G price (blockEnd T G price t) := by
  simp only [blockEnd, dif_pos ht]
  exact Nat.find_spec (exists_block_end ht)

theorem blockEnd_le {T t r : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (htr : t ≤ r) (hr : endsBlock T G price r) : blockEnd T G price t ≤ r := by
  have ht := htr.trans_lt hr.1
  simp only [blockEnd, dif_pos ht]
  exact Nat.find_min' (exists_block_end ht) ⟨htr, hr⟩

theorem blockEnd_eq_self {T t : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (h : endsBlock T G price t) : blockEnd T G price t = t :=
  le_antisymm (blockEnd_le le_rfl h) (blockEnd_spec h.1).1

theorem blockEnd_succ_of_not_cut {T t : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (ht : t + 1 < T) (h : ¬cutAfter G price t) :
    blockEnd T G price (t + 1) = blockEnd T G price t := by
  have hs := blockEnd_spec (T := T) (G := G) (price := price) (t := t) (by omega)
  have hlt : t < blockEnd T G price t := by
    apply lt_of_le_of_ne hs.1
    intro he
    rw [← he] at hs
    exact hs.2.2.elim (by omega) h
  have hr := blockEnd_spec (T := T) (G := G) (price := price) ht
  exact le_antisymm (blockEnd_le (by omega) hs.2) (blockEnd_le (by omega) hr.2)

/-- The outgoing edge is active precisely at the end of a block of length at most `M`. -/
noncomputable def lightEnd (T M : ℕ) (G : ℝ) (price : ℕ → ℝ) (t : ℕ) : Bool :=
  decide (endsBlock T G price t ∧ blockLength G price t ≤ M)

/-- The gradient of an original round is used precisely when its block is light. -/
noncomputable def lightRound (T M : ℕ) (G : ℝ) (price : ℕ → ℝ) (t : ℕ) : Bool :=
  decide (t < T ∧ blockLength G price (blockEnd T G price t) ≤ M)

theorem lightEnd_eq_true {T M t : ℕ} {G : ℝ} {price : ℕ → ℝ} :
    lightEnd T M G price t = true ↔ endsBlock T G price t ∧ blockLength G price t ≤ M :=
  decide_eq_true_iff

theorem lightRound_at_end {T M t : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (h : endsBlock T G price t) : lightRound T M G price t = lightEnd T M G price t := by
  simp [lightRound, lightEnd, blockEnd_eq_self h, h, h.1]

theorem lightRound_succ_of_not_cut {T M t : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (ht : t + 1 < T) (h : ¬cutAfter G price t) :
    lightRound T M G price (t + 1) = lightRound T M G price t := by
  simp [lightRound, blockEnd_succ_of_not_cut ht h, ht, show t < T by omega]

theorem outgoing_price_lt_length {T t : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (ht : t + 1 < T) (h : endsBlock T G price t) :
    price (t + 1) < G * (blockLength G price t : ℝ) :=
  h.2.resolve_left (ne_of_lt ht)

/-- Every real edge leaving a light block has price at most `GM`. -/
theorem outgoing_price_le_light_cap {T M t : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (hG : 0 ≤ G) (ht : t + 1 < T) (h : lightEnd T M G price t = true) :
    price (t + 1) ≤ G * (M : ℝ) := by
  obtain ⟨hend, hlength⟩ := lightEnd_eq_true.mp h
  exact (outgoing_price_lt_length ht hend).le.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hlength) hG)

/-- The source rounds of the transition out of the block ending at `t`. -/
noncomputable def sourceBlock (G : ℝ) (price : ℕ → ℝ) (t : ℕ) : Finset ℕ :=
  Icc (blockStart G price t) t

theorem sourceBlock_card (G : ℝ) (price : ℕ → ℝ) (t : ℕ) :
    (sourceBlock G price t).card = blockLength G price t := by
  simp [sourceBlock, blockLength, Nat.card_Icc]

theorem not_cut_inside_source {t s : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (hbegin : blockStart G price t ≤ s) (hst : s < t) : ¬cutAfter G price s := by
  intro hcut
  have hmono := blockStart_mono G price (show s + 1 ≤ t by omega)
  rw [blockStart_succ, if_pos hcut] at hmono
  omega

theorem blockEnd_of_mem_source {T t s : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (ht : endsBlock T G price t) (hs : s ∈ sourceBlock G price t) :
    blockEnd T G price s = t := by
  have hmem := mem_Icc.mp hs
  have hupper := blockEnd_le hmem.2 ht
  apply le_antisymm hupper
  by_contra! hlt
  have hactual := blockEnd_spec (G := G) (price := price) (hmem.2.trans_lt ht.1)
  exact not_cut_inside_source (hmem.1.trans hactual.1) hlt
    (hactual.2.2.resolve_left (by have := ht.1; omega))

theorem lightRound_of_mem_source {T M t s : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (ht : endsBlock T G price t) (hs : s ∈ sourceBlock G price t) :
    lightRound T M G price s = lightEnd T M G price t := by
  have hlt := (mem_Icc.mp hs).2.trans_lt ht.1
  simp [lightRound, lightEnd, ht, hlt, blockEnd_of_mem_source ht hs]

theorem sourceBlock_disjoint {T t s : ℕ} {G : ℝ} {price : ℕ → ℝ}
    (ht : endsBlock T G price t) (hs : endsBlock T G price s) (hts : t < s) :
    Disjoint (sourceBlock G price t) (sourceBlock G price s) := by
  have hcut : cutAfter G price t := ht.2.resolve_left (by have := hs.1; omega)
  have hstart : t + 1 ≤ blockStart G price s := by
    have hmono := blockStart_mono G price (show t + 1 ≤ s by omega)
    rwa [blockStart_succ, if_pos hcut] at hmono
  apply disjoint_left.mpr
  intro x hxt hxs
  have h₁ := (mem_Icc.mp hxt).2
  have h₂ := (mem_Icc.mp hxs).1
  omega

end CSC2421.SimultaneousPartition

/- Compatibility with the original schedule-sensitive verification suite. -/
namespace MovementRegret.SimultaneousPartition
export CSC2421.SimultaneousPartition (
  blockStart blockLength cutAfter
  blockStart_succ blockStart_le blockStart_mono
  blockLength_pos blockStart_congr incoming_price_ge_of_not_cut
  endsBlock blockEnd blockEnd_spec
  blockEnd_le blockEnd_eq_self blockEnd_succ_of_not_cut
  lightEnd lightRound lightEnd_eq_true
  lightRound_at_end lightRound_succ_of_not_cut outgoing_price_lt_length
  outgoing_price_le_light_cap sourceBlock sourceBlock_card
  not_cut_inside_source blockEnd_of_mem_source lightRound_of_mem_source
  sourceBlock_disjoint)
end MovementRegret.SimultaneousPartition
