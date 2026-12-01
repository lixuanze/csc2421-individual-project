import SharpClassScores
import SharpBinRate

/-! # Chronological routing to Algorithm 3's parity and weight classes -/

namespace CSC2421.SharpRouting

open Finset
noncomputable section

/-- Number of this copy's predictions strictly before group index j. -/
def rank (s : Finset ℕ) (j : ℕ) : ℕ := ((range j).filter (· ∈ s)).card

theorem rank_succ (s : Finset ℕ) (j : ℕ) :
    rank s (j+1) = rank s j + if j ∈ s then 1 else 0 := by
  by_cases hj : j ∈ s <;> simp [rank, range_succ, filter_insert, hj]

theorem rank_mono (s : Finset ℕ) : Monotone (rank s) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [rank_succ]
  omega

theorem rank_le_card (s : Finset ℕ) (j : ℕ) : rank s j ≤ s.card :=
  card_le_card fun _ hi ↦ (mem_filter.mp hi).2

theorem rank_strict {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (hij : i < j) :
    rank s i < rank s j := by
  have h := rank_mono s (show i+1 ≤ j by omega)
  rw [rank_succ, if_pos hi] at h
  omega

/-- Turn a physical target-indexed vector stream into the copy's local stream. Values beyond
the stream or at unused ranks are assigned zero. -/
def localVector {E : Type*} [Zero E] (s : Finset ℕ) (v : ℕ → E) (r : ℕ) : E :=
  if h : ∃ j ∈ s, rank s j = r then v h.choose else 0

theorem localVector_at {E : Type*} [Zero E] (s : Finset ℕ) (v : ℕ → E) {j : ℕ}
    (hj : j ∈ s) : localVector s v (rank s j) = v j := by
  have h : ∃ i ∈ s, rank s i = rank s j := ⟨j, hj, rfl⟩
  rw [localVector, dif_pos h]
  congr 1
  rcases lt_trichotomy h.choose j with hlt | heq | hgt
  · exact False.elim ((rank_strict h.choose_spec.1 hlt).ne h.choose_spec.2)
  · exact heq
  · exact False.elim ((rank_strict hj hgt).ne h.choose_spec.2.symm)

theorem localVector_bound {E : Type*} [NormedAddCommGroup E] (s : Finset ℕ) (v : ℕ → E)
    (hv : ∀ j ∈ s, ‖v j‖ ≤ 1) (r : ℕ) : ‖localVector s v r‖ ≤ 1 := by
  unfold localVector
  split
  next h => exact hv _ h.choose_spec.1
  next => simp

/-- Every input read before the local prediction at j belongs to a strictly earlier member
of the same copy. -/
theorem localVector_past {E : Type*} [Zero E] (s : Finset ℕ) (v w : ℕ → E)
    {j : ℕ} (h : ∀ i ∈ s, i < j → v i = w i) {r : ℕ} (hr : r < rank s j) :
    localVector s v r = localVector s w r := by
  unfold localVector
  split
  next he =>
    apply h _ he.choose_spec.1
    by_contra! hge
    have hm := rank_mono s hge
    omega
  next => rfl

/-- The filtered sum on the physical window is exactly the consecutive local sum. -/
theorem window_sum (s : Finset ℕ) (f : ℕ → ℝ) (a n : ℕ) :
    (∑ i ∈ (range n).filter (fun i ↦ a+i ∈ s), f (rank s (a+i))) =
      ∑ t ∈ range (rank s (a+n) - rank s a), f (rank s a+t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := rank_mono s (show a ≤ a+n by omega)
    rw [range_succ, filter_insert, Nat.add_succ, rank_succ]
    by_cases ht : a+n ∈ s
    · rw [if_pos ht, if_pos ht, sum_insert (by simp), ih,
        show rank s (a+n)+1-rank s a = (rank s (a+n)-rank s a)+1 by omega,
        sum_range_succ, show rank s a + (rank s (a+n)-rank s a) = rank s (a+n) by omega,
        add_comm]
    · simp [ht, ih]

theorem window_card (s : Finset ℕ) (a n : ℕ) :
    ((range n).filter (fun i ↦ a+i ∈ s)).card = rank s (a+n) - rank s a := by
  have h := window_sum s (fun _ ↦ (1:ℝ)) a n
  simpa using h

/-- Exact integer bin computed from the announced number of rounds in adjacent groups. -/
def bin (T H : ℕ) : ℕ := Nat.log 2 (2*T / H)

def scale (T k : ℕ) : ℝ := 2*(T:ℝ) / 2^k

theorem bin_spec {T H : ℕ} (hH : 0 < H) (hHT : H ≤ 2*T) :
    bin T H ∈ range (Nat.log 2 (2*T)+1) ∧
      scale T (bin T H)/2 < H ∧ (H:ℝ) ≤ scale T (bin T H) := by
  let k := bin T H
  have hq : 0 < 2*T/H := Nat.div_pos hHT hH
  have hl : 2^k ≤ 2*T/H := Nat.pow_log_le_self 2 hq.ne'
  have hu : 2*T/H < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl' := (Nat.le_div_iff_mul_le hH).mp hl
  have hu' := (Nat.div_lt_iff_lt_mul hH).mp hu
  have hk : k ≤ Nat.log 2 (2*T) := Nat.log_mono_right (Nat.div_le_self ..)
  have l : (2:ℝ)^k * H ≤ 2*T := by exact_mod_cast hl'
  have u : 2*(T:ℝ) < 2^(k+1) * H := by exact_mod_cast hu'
  rw [pow_succ] at u
  refine ⟨mem_range.mpr (by omega), ?_, ?_⟩
  · change 2*(T:ℝ)/2^k/2 < H
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2), div_lt_iff₀ (by positivity)]
    nlinarith only [u]
  · change (H:ℝ) ≤ 2*(T:ℝ)/2^k
    exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using l)

/-- The actual target list, known before play, for one bin and parity. -/
def pool (J T : ℕ) (H : ℕ → ℕ) (e : Bool) (k : ℕ) : Finset ℕ :=
  (range J).filter (fun j ↦ decide (j % 2 = 1) = e ∧ bin T (H j) = k)

theorem pool_card {J T : ℕ} (hT : 0 < T) (H : ℕ → ℕ) (e : Bool) (k : ℕ)
    (hH : ∀ j < J, 0 < H j) (hm : ∑ j ∈ range J, H j ≤ 2*T) :
    ((pool J T H e k).card:ℝ) ≤ 2^(k+1) := by
  apply SharpClassScores.dyadic_card (range J) _ (fun j ↦ (H j:ℝ)) (T := (T:ℝ))
    (τ := scale T k) k (by exact_mod_cast hT) rfl (filter_subset ..) (fun _ _ ↦ by positivity)
  · intro j hj
    obtain ⟨hjJ, _, hjk⟩ := mem_filter.mp hj
    have hcap := (single_le_sum (f := H) (fun i _ ↦ Nat.zero_le _) hjJ).trans hm
    simpa [scale, ← hjk] using (bin_spec (hH _ (mem_range.mp hjJ)) hcap).2.1
  · exact_mod_cast hm

end
end CSC2421.SharpRouting
