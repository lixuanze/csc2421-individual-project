import SharpLearner
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Operation counts for complete aligned dyadic intervals on a finite local horizon. -/

namespace CSC2421.SharpDyadicCost

open Finset

/-- The valid block numbers at scale k are exactly 0 through N / 2^k - 1. -/
theorem whole_block_iff (N k j : ℕ) :
    (j+1)*2^k ≤ N ↔ j < N/2^k := by
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).symm

/-- An active interval at this scale has a unique block number. -/
theorem active_index {t k j : ℕ} (lo : j*2^k ≤ t) (hi : t < (j+1)*2^k) :
    t/2^k = j := Nat.div_eq_of_lt_le lo hi

private theorem level_sum (N h : ℕ) :
    (∑ k ∈ range h, N / 2^k) + 2*(N/2^h) ≤ 2*N := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

/-- Storing one expert per complete dyadic interval takes fewer than 2N states. -/
theorem expert_count (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ range (Nat.log 2 N+1), N/2^k) < 2*N := by
  rw [sum_range_succ]
  have hpool := level_sum N (Nat.log 2 N)
  have hlast : 0 < N / 2 ^ Nat.log 2 N :=
    Nat.div_pos (Nat.pow_log_le_self 2 hN.ne') (by positivity)
  omega

/-- Count one update per active expert on each local round. -/
theorem update_count (N : ℕ) :
    (∑ k ∈ range (Nat.log 2 N+1), (N/2^k)*2^k) ≤ N*(Nat.log 2 N+1) := by
  calc
    _ ≤ ∑ _k ∈ range (Nat.log 2 N+1), N := sum_le_sum fun k _ ↦ Nat.div_mul_le_self N (2^k)
    _ = _ := by simp [Nat.mul_comm]

/-- All bin and parity streams together have J target rounds. -/
theorem total_updates {ι : Type*} (streams : Finset ι) (length : ι → ℕ) (J : ℕ)
    (total : ∑ i ∈ streams, length i = J) :
    (∑ i ∈ streams, ∑ k ∈ range (Nat.log 2 (length i)+1), (length i/2^k)*2^k)
      ≤ J*(Nat.log 2 J+1) := by
  calc
    _ ≤ ∑ i ∈ streams, length i*(Nat.log 2 J+1) := by
      refine sum_le_sum fun i hi ↦ (update_count (length i)).trans ?_
      have hiJ : length i ≤ J := total ▸ single_le_sum (f := length) (fun _ _ ↦ Nat.zero_le _) hi
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_monotone hiJ))
    _ = _ := by rw [← sum_mul, total]

/-- The same update bound directly for the active sets used in the verified prediction. -/
theorem actual_total_updates {ι : Type*} (streams : Finset ι) (length : ι → ℕ) (J : ℕ)
    (total : ∑ i ∈ streams, length i = J) :
    (∑ i ∈ streams, ∑ t ∈ range (length i), (SharpLearner.active (length i) t).card)
      ≤ J*(Nat.log 2 J+1) := by
  calc
    _ ≤ ∑ i ∈ streams, length i*(Nat.log 2 J+1) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hiJ : length i ≤ J := total ▸ single_le_sum (f := length) (fun _ _ ↦ Nat.zero_le _) hi
      calc
        _ ≤ ∑ _t ∈ range (length i), (Nat.log 2 J+1) :=
          sum_le_sum fun t _ ↦ (SharpLearner.active_card_le (length i) t).trans
            (Nat.succ_le_succ (Nat.log_monotone hiJ))
        _ = _ := by simp
    _ = _ := by rw [← sum_mul, total]

/-- There is one state for each expert of each local learner. -/
theorem actual_total_states {ι : Type*} (streams : Finset ι) (length : ι → ℕ) (J : ℕ)
    (total : ∑ i ∈ streams, length i = J) :
    (∑ i ∈ streams, (SharpLearner.pool (length i)).card) ≤ 2*J := by
  calc
    _ ≤ ∑ i ∈ streams, 2*length i := sum_le_sum fun i _ ↦ SharpLearner.pool_card_le (length i)
    _ = _ := by rw [← mul_sum, total]

end CSC2421.SharpDyadicCost
