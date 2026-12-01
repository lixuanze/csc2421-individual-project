import AlgoTwoPartition
import SimultaneousScheduleSensitive

/-! The two groups at the ends of a physical window and all complete groups between them. -/
namespace CSC2421.AlgoTwoGeometry
open Finset AlgoTwoPartition SharpTrajectory SimultaneousPartition
open MovementRegret.SimultaneousScheduleSensitive
noncomputable section

def interior (T K a b : ℕ) (p : ℕ → ℝ) (ρ : ℝ) :=
  Ico (idx T K p ρ a + 1) (idx T K p ρ (b-1))

def boundary (T K a b : ℕ) (p : ℕ → ℝ) (ρ : ℝ) : Finset ℕ :=
  {idx T K p ρ a, idx T K p ρ (b-1)}

def sideBlocks (T K a b : ℕ) (p : ℕ → ℝ) (ρ : ℝ) :=
  (ends T p).filter fun i ↦ ret T p ρ i = true ∧ idx T K p ρ i ∈ boundary T K a b p ρ

theorem inside {T K a b i : ℕ} {p : ℕ → ℝ} {ρ : ℝ} (hi : endsBlock T 1 p i)
    (hj : idx T K p ρ i ∈ interior T K a b p ρ) : sourceBlock 1 p i ⊆ Ico a b := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hj
  intro t ht
  have he := index_on_block (K:=K) (ρ:=ρ) hi ht
  refine mem_Ico.mpr ⟨?_,?_⟩
  · by_contra! hn
    have hm := idx_mono T K p ρ hn.le
    change idx T K p ρ t ≤ idx T K p ρ a at hm
    change idx T K p ρ a + 1 ≤ _ at hl
    omega
  · by_contra! hn
    have hm := idx_mono T K p ρ (show b-1 ≤ t by omega)
    change idx T K p ρ (b-1) ≤ idx T K p ρ t at hm
    change _ < idx T K p ρ (b-1) at hr
    omega

theorem group_of_hit {T K a b i t : ℕ} {p : ℕ → ℝ} {ρ : ℝ} (hi : endsBlock T 1 p i)
    (ht : t ∈ sourceBlock 1 p i ∩ Ico a b) :
    idx T K p ρ i ∈ interior T K a b p ρ ∨ idx T K p ρ i ∈ boundary T K a b p ρ := by
  obtain ⟨hs,ht⟩ := mem_inter.mp ht
  obtain ⟨hl,hr⟩ := mem_Ico.mp ht
  have he := index_on_block (K:=K) (ρ:=ρ) hi hs
  have h₁ := idx_mono T K p ρ hl
  have h₂ := idx_mono T K p ρ (show t ≤ b-1 by omega)
  simp only [interior,boundary,mem_Ico, mem_insert, mem_singleton]
  change idx T K p ρ a ≤ idx T K p ρ t at h₁
  change idx T K p ρ t ≤ idx T K p ρ (b-1) at h₂
  omega

theorem partial_card {T K a b : ℕ} (hK : 0<K) (p : ℕ → ℝ) (ρ : ℝ) :
    (sideBlocks T K a b p ρ).card ≤ 2*K := by
  let Q := idx T K p ρ
  have hsub : sideBlocks T K a b p ρ ⊆ blocks T K p ρ (Q a) ∪ blocks T K p ρ (Q (b-1)) := by
    intro i hi
    obtain ⟨he,hr,hj⟩ := mem_filter.mp hi
    obtain h | h := mem_insert.mp hj
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hr,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,hr,mem_singleton.mp h⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h₁ := blocks_card (T:=T) hK p ρ (Q a)
  have h₂ := blocks_card (T:=T) hK p ρ (Q (b-1))
  omega

theorem partial_mass {T K a b : ℕ} (hK : 0<K) (p : ℕ → ℝ) (ρ : ℝ) :
    (∑ i ∈ sideBlocks T K a b p ρ, (fragment a b p i : ℝ)) ≤
      Real.sqrt (2 * (K:ℝ) * fragmentEnergy T a b p) := by
  let B := sideBlocks T K a b p ρ
  have hcard : (B.card:ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast partial_card (T:=T) (a:=a) (b:=b) hK p ρ
  have hE : (∑ i ∈ B, (fragment a b p i:ℝ)^2) ≤ fragmentEnergy T a b p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  have hs := sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1:ℝ)) (fun i ↦ (fragment a b p i:ℝ))
  simp only [one_mul,one_pow,sum_const, nsmul_eq_mul, mul_one] at hs
  exact Real.le_sqrt_of_sq_le (hs.trans (mul_le_mul hcard hE (by positivity) (by positivity)))

theorem middle_energy {T K a b : ℕ} (hK : 0<K) (p : ℕ → ℝ) (ρ : ℝ) :
    (∑ j ∈ interior T K a b p ρ, (mass T K p ρ j)^2) ≤
      (K:ℝ)*fragmentEnergy T a b p := by
  let J := interior T K a b p ρ
  let R := (ends T p).filter (fun i ↦ ret T p ρ i = true)
  let f := fun i ↦ (fragment a b p i:ℝ)^2
  have fibers (j : ℕ) : blocks T K p ρ j = R.filter (fun i ↦ idx T K p ρ i = j) := by
    ext i; simp only [blocks,R,mem_filter]; tauto
  have hlocal (j : ℕ) (hj : j ∈ J) :
      mass T K p ρ j ^ 2 ≤ (K:ℝ)* ∑ i ∈ blocks T K p ρ j, f i := by
    let B := blocks T K p ρ j
    have hlen : ∀ i ∈ B, (blockLength 1 p i:ℝ) = fragment a b p i := by
      intro i hi
      obtain ⟨he,_,hq⟩ := mem_filter.mp hi
      have hsub := inside (mem_filter.mp he).2 (show idx T K p ρ i ∈ J by rwa [hq])
      rw [fragment, inter_eq_left.mpr hsub, sourceBlock_card]
    rw [mass_eq_blocks]
    have heq := sum_congr (s₁:=B) rfl hlen
    rw [heq]
    have hs := sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1:ℝ)) (fun i ↦ (fragment a b p i:ℝ))
    simp only [one_mul,one_pow,sum_const, nsmul_eq_mul, mul_one] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast blocks_card (T:=T) hK p ρ j)
      (sum_nonneg fun i _ ↦ sq_nonneg _))
  calc
    _ ≤ ∑ j ∈ J, (K:ℝ)* ∑ i ∈ blocks T K p ρ j, f i := sum_le_sum hlocal
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simp_rw [fibers]
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
        (fun i _ _ ↦ sq_nonneg _)

end
end CSC2421.AlgoTwoGeometry
