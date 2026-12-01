import ScheduleMinimax

/-! A deterministic adversarial sign path for any predictable (including expected) bets.
The same sign multiplies the first action on its fragment and the comparator's coefficient. -/

namespace CSC2421.SharpTrajectorySigns

open Finset CSC2421.ScheduleMinimax
noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Appending a sign to a history preserves all earlier entries. -/
private def extend (s : ℕ → Bool) (r : ℕ) (b : Bool) : ℕ → Bool := Function.update s r b

private theorem route (w : ℕ → ℝ) (bet : ℕ → (ℕ → Bool) → ℝ)
    (hpast : ∀ i s v, (∀ j < i, s j = v j) → bet i s = bet i v) (n r : ℕ)
    (s : ℕ → Bool) (v : ℝ) :
    ∃ u : ℕ → Bool, (∀ j < r, u j = s j) ∧
      signAverage abs ((List.range' r n).map w) v / 2 ≤
        (∑ t ∈ range n, w (r+t) * sign (u (r+t)) * bet (r+t) u) +
        |v + ∑ t ∈ range n, w (r+t) * sign (u (r+t))| / 2 := by
  induction n generalizing r s v with
  | zero => exact ⟨s, fun _ _ ↦ rfl, by simp [signAverage]⟩
  | succ n ih =>
    let future := fun b ↦ signAverage abs ((List.range' (r+1) n).map w)
      (v + w r * sign b) / 2 + w r * sign b * bet r s
    have havg : signAverage abs ((List.range' r (n+1)).map w) v / 2 =
        (future true + future false) / 2 := by
      simp [List.range'_succ, signAverage, future, sign, sub_eq_add_neg]
      ring
    have havgle (x y : ℝ) (h : x ≤ y) : (x+y)/2 ≤ y := by linarith
    obtain ⟨b,hb⟩ : ∃ b : Bool, (future true + future false) / 2 ≤ future b := by
      rcases le_total (future true) (future false) with h | h
      · exact ⟨false, havgle _ _ h⟩
      · exact ⟨true, by rw [add_comm]; exact havgle _ _ h⟩
    obtain ⟨u,hu,hgain⟩ := ih (r+1) (extend s r b) (v + w r * sign b)
    have he : ∀ j < r, u j = s j := by
      intro j hj
      rw [hu j (by omega)]
      simp [extend, Function.update_of_ne (ne_of_lt hj)]
    have hb' : u r = b := by rw [hu r (by omega)]; simp [extend]
    refine ⟨u, he, havg.le.trans (hb.trans ?_)⟩
    dsimp only [future]
    rw [sum_range_succ', sum_range_succ' (fun t ↦ w (r+t) * sign (u (r+t)))]
    simp only [Nat.add_zero, hb', hpast r u s he]
    have addidx (t : ℕ) : r + (t+1) = r+1+t := by omega
    have shift (f : ℕ → ℝ) : (∑ t ∈ range n, f (r+(t+1))) =
        ∑ t ∈ range n, f (r+1+t) := sum_congr rfl (fun t _ ↦ congrArg f (addidx t))
    rw [shift (fun i ↦ w i * sign (u i) * bet i u), shift (fun i ↦ w i * sign (u i))]
    have hval : v + ((∑ t ∈ range n, w (r+1+t) * sign (u (r+1+t))) + w r * sign b) =
        v + w r * sign b + ∑ t ∈ range n, w (r+1+t) * sign (u (r+1+t)) := by ring
    rw [hval]
    linarith only [hgain]

/-- A single fixed sign sequence gives the moment lower bound against predictable bets.
The bets can be expected decisions of a randomized policy. -/
theorem predictable_sign_lower (w : ℕ → ℝ) (bet : ℕ → (ℕ → Bool) → ℝ)
    (hpast : ∀ i s v, (∀ j < i, s j = v j) → bet i s = bet i v) (T : ℕ) :
    ∃ u : ℕ → Bool, Real.sqrt ((∑ t ∈ range T, (w t)^2) / 3) / 2 ≤
      (∑ t ∈ range T, w t * sign (u t) * bet t u) +
      |∑ t ∈ range T, w t * sign (u t)| / 2 := by
  obtain ⟨u,_,hu⟩ := route w bet hpast T 0 (fun _ ↦ false) 0
  have he : powerSum 2 ((List.range' 0 T).map w) = ∑ t ∈ range T, (w t)^2 := by
    simp only [powerSum, List.map_map, List.range'_eq_map_range, List.map_id_fun,
      Function.comp_def, Nat.zero_add]
    have eqRange : (List.range T).toFinset = range T := by ext i; simp
    simpa [Function.comp_def, eqRange] using
      (List.sum_toFinset (fun i ↦ (w i)^2) (List.nodup_range (n := T))).symm
  have hs := signAverage_abs_lower ((List.range' 0 T).map w)
  rw [he] at hs
  refine ⟨u, (div_le_div_of_nonneg_right hs (by norm_num)).trans ?_⟩
  simpa only [Nat.zero_add, zero_add] using hu

end
end CSC2421.SharpTrajectorySigns
