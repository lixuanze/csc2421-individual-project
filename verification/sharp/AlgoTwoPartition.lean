import SharpWindow
import SimultaneousInterpolation

/-! Retained block ranks and their groups in Algorithm 2, in normalized units. -/
namespace CSC2421.AlgoTwoPartition
open Finset SimultaneousPartition SharpTrajectory
open MovementRegret.SimultaneousInterpolation
noncomputable section

def exitFee (T : ℕ) (p : ℕ → ℝ) (t : ℕ) : ℝ := if t+1<T then p (t+1) else 0

def ret (T : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (t : ℕ) : Bool :=
  decide (endsBlock T 1 p t ∧ exitFee T p t ≤ 1*ρ)

def kept (T : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (t : ℕ) : Bool :=
  decide (t<T ∧ exitFee T p (blockEnd T 1 p t) ≤ 1*ρ)

def idx (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (t : ℕ) : ℕ := lightCount (ret T p ρ) t / K

def blocks (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (j : ℕ) : Finset ℕ :=
  (ends T p).filter (fun i ↦ ret T p ρ i = true ∧ idx T K p ρ i = j)

def rounds (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (j : ℕ) : Finset ℕ :=
  groupRounds T K (ret T p ρ) (kept T p ρ) j

def mass (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (j : ℕ) : ℝ :=
  (rounds T K p ρ j).card

theorem idx_mono (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) : Monotone (idx T K p ρ) :=
  fun _ _ h ↦ Nat.div_le_div_right (lightCount_mono _ h)

theorem index_on_block {T K i t : ℕ} {p : ℕ → ℝ} {ρ : ℝ} (hi : endsBlock T 1 p i)
    (ht : t ∈ sourceBlock 1 p i) : idx T K p ρ t = idx T K p ρ i := by
  have hst := mem_Icc.mp ht
  have he : (range t).filter (fun s ↦ ret T p ρ s = true) =
      (range i).filter (fun s ↦ ret T p ρ s = true) := by
    ext s
    simp only [mem_filter,mem_range]
    constructor
    · exact fun h ↦ ⟨lt_of_lt_of_le h.1 hst.2,h.2⟩
    · rintro ⟨hsi,hs⟩
      refine ⟨?_,hs⟩
      by_contra! hts
      have hr : endsBlock T 1 p s := (of_decide_eq_true hs).1
      have hT := hi.1
      exact not_cut_inside_source (hst.1.trans hts) hsi (hr.2.resolve_left (by omega))
  unfold idx lightCount
  rw [he]

theorem kept_on_block {T i t : ℕ} {p : ℕ → ℝ} {ρ : ℝ} (hi : endsBlock T 1 p i)
    (ht : t ∈ sourceBlock 1 p i) : kept T p ρ t = ret T p ρ i := by
  have hlt := (mem_Icc.mp ht).2.trans_lt hi.1
  unfold kept ret
  rw [blockEnd_of_mem_source hi ht]
  by_cases h : exitFee T p i ≤ 1*ρ
  · rw [decide_eq_true ⟨hlt,h⟩, decide_eq_true ⟨hi,h⟩]
  · rw [decide_eq_false (fun x ↦ h x.2), decide_eq_false (fun x ↦ h x.2)]

theorem rounds_union (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (j : ℕ) :
    (blocks T K p ρ j).biUnion (sourceBlock 1 p) = rounds T K p ρ j := by
  ext t
  constructor
  · intro h
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h
    obtain ⟨hend,hret,hidx⟩ := mem_filter.mp hi
    have he := (mem_filter.mp hend).2
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_Icc.mp ht).2.trans_lt he.1),
      (kept_on_block he ht).trans hret,(index_on_block he ht).trans hidx⟩
  · intro h
    obtain ⟨ht,hr,hj⟩ := mem_filter.mp h
    have htT := mem_range.mp ht
    let i := blockEnd T 1 p t
    have hi : endsBlock T 1 p i := (blockEnd_spec htT).2
    have hs : t ∈ sourceBlock 1 p i := mem_own_source htT p
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi.1,hi⟩,
      (kept_on_block hi hs).symm.trans hr,(index_on_block hi hs).symm.trans hj⟩,hs⟩

theorem sum_blocks {A : Type*} [AddCommMonoid A] (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ)
    (j : ℕ) (f : ℕ → A) :
    ∑ t ∈ rounds T K p ρ j, f t = ∑ i ∈ blocks T K p ρ j, ∑ t ∈ sourceBlock 1 p i, f t := by
  rw [← rounds_union, sum_biUnion]
  intro i hi k hk hne
  have hi' := (mem_filter.mp (mem_filter.mp hi).1).2
  have hk' := (mem_filter.mp (mem_filter.mp hk).1).2
  rcases lt_or_gt_of_ne hne with h | h
  · exact sourceBlock_disjoint hi' hk' h
  · exact (sourceBlock_disjoint hk' hi' h).symm

theorem mass_eq_blocks (T K : ℕ) (p : ℕ → ℝ) (ρ : ℝ) (j : ℕ) :
    mass T K p ρ j = ∑ i ∈ blocks T K p ρ j, (blockLength 1 p i : ℝ) := by
  simpa [mass,sourceBlock_card] using sum_blocks T K p ρ j (fun _ ↦ (1:ℝ))

/-- In group j the retained block ranks are distinct integers in [jK,(j+1)K). -/
theorem blocks_card {T K : ℕ} (hK : 0 < K) (p : ℕ → ℝ) (ρ : ℝ) (j : ℕ) :
    (blocks T K p ρ j).card ≤ K := by
  let cnt := lightCount (ret T p ρ)
  let B := blocks T K p ρ j
  have strict (i : ℕ) (hi : i ∈ B) (k : ℕ) (hik : i < k) : cnt i < cnt k := by
    have he := (mem_filter.mp hi).2.1
    have hs := lightCount_succ (ret T p ρ) i
    change cnt (i+1) = cnt i + _ at hs
    rw [if_pos he] at hs
    have hm : cnt (i+1) ≤ cnt k := lightCount_mono _ hik
    omega
  have himg : B.image cnt ⊆ Ico (j*K) ((j+1)*K) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have he : cnt i / K = j := (mem_filter.mp hi).2.2
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hK).mp he.ge,
      (Nat.div_lt_iff_lt_mul hK).mp (by omega)⟩
  have hinj : Set.InjOn cnt B := by
    intro i hi k hk h
    rcases lt_trichotomy i k with hh|hh|hh
    · exact False.elim ((strict i hi k hh).ne h)
    · exact hh
    · exact False.elim ((strict k hk i hh).ne h.symm)
  have hc := card_le_card himg
  rw [card_image_of_injOn hinj,Nat.card_Ico,Nat.add_mul,Nat.one_mul] at hc
  change B.card ≤ K
  omega

end
end CSC2421.AlgoTwoPartition
