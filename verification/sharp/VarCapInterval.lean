import VarCapTune

/-! The local maximum and the logarithmic horizon factor in Lemma B.1. -/

namespace CSC2421.VarCapInterval

open Finset SharpNoticeBase SharpNoticeBaseTune

noncomputable section

/-- Maximum of the announced cap plus its own outgoing fee over the scored rounds. -/
def peak (H p : ℕ → ℝ) (a b : ℕ) (hab : a < b) : ℝ :=
  (Ico a b).sup' ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩ (fun t ↦ H t + p (t+1))

theorem peak_bounds {H p : ℕ → ℝ} {T a b : ℕ} (hab : a < b)
    (hH : ∀ t ∈ Ico a b, 1 ≤ H t ∧ H t ≤ (T:ℝ))
    (hp : ∀ t ∈ Ico a b, 0 ≤ p (t+1) ∧ p (t+1) ≤ 2*T) :
    (∀ t ∈ Ico a b, H t+p (t+1) ≤ peak H p a b hab) ∧
      1 ≤ peak H p a b hab ∧ peak H p a b hab ≤ 3*T := by
  let J := Ico a b
  have ha : a ∈ J := mem_Ico.mpr ⟨le_rfl, hab⟩
  have hle (t : ℕ) (ht : t ∈ J) : H t+p (t+1) ≤ peak H p a b hab :=
    le_sup' (fun k ↦ H k+p (k+1)) ht
  refine ⟨hle, le_trans ?_ (hle a ha), ?_⟩
  · linarith only [(hH a ha).1, (hp a ha).1]
  · apply sup'_le
    intro t ht
    linarith only [(hH t ht).2, (hp t ht).2]

theorem card_mono {N T n : ℕ} (h : N ≤ T) :
    (Fintype.card (Index N n) : ℝ) ≤ Fintype.card (Index T n) := by
  simp only [Index, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one]
  gcongr

/-- A numerical upper bound for the horizon-only factor in the formal statement. -/
theorem logarithmic_budget {T : ℕ} (hT : 1 ≤ T) :
    budget T ≤ (150 / Real.log 2) * (1 + Real.log (2*(T:ℝ))) := by
  have hpos : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h₁ : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hprod : 2*((T:ℝ)+1) ≤ 2*(2*(T:ℝ)) := by linarith
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2*((T:ℝ)+1)) hprod
  rw [Real.log_mul (x := 2) (y := 2*(T:ℝ)) (by norm_num) (by positivity)] at hl
  refine (budget_log T).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end
end CSC2421.VarCapInterval
