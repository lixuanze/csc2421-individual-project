import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! Fee caps and group sizes for the log-free simultaneous learner, in diameter-one units.
Here L is the square root of the horizon and a block of w rounds has outgoing price p ≤ w.
-/

namespace CSC2421.SharpFeeCapacity

open scoped BigOperators
noncomputable section

/-- The fraction of a target move available at a block boundary. -/
def capacity (F L w p : ℝ) : ℝ :=
  if p = 0 then 1 else min 1 (min (F / p) ((F / L) * (w * Real.sqrt w) / p))

theorem capacity_nonneg {F L w p : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hp : 0 ≤ p) : 0 ≤ capacity F L w p := by
  unfold capacity
  split
  · norm_num
  · exact le_min zero_le_one (le_min (by positivity) (by positivity))

/-- A truncated fraction times a target distance at most one meets both fee caps. -/
theorem edge_fee {F L w p b dist : ℝ} (hF : 0 ≤ F) (hL : 0 < L) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hcap : b ≤ capacity F L w p) (hd : dist ≤ 1) :
    p * (b * dist) ≤ F ∧ p * (b * dist) ≤ F / L * (w * Real.sqrt w) := by
  have hstep : p * (b * dist) ≤ b * p := by
    calc
      _ ≤ p * (b * 1) := by gcongr
      _ = b * p := by ring
  by_cases hp0 : p = 0
  · subst p
    simp only [zero_mul]
    exact ⟨hF, by positivity⟩
  · simp only [capacity, if_neg hp0] at hcap
    have hpos := lt_of_le_of_ne hp (Ne.symm hp0)
    obtain ⟨_, hsmall, hmass⟩ := le_min_iff.mp hcap |>.imp_right le_min_iff.mp
    exact ⟨hstep.trans ((le_div_iff₀ hpos).mp hsmall),
      hstep.trans ((le_div_iff₀ hpos).mp hmass)⟩

/-- The norm of a real interpolation step is exactly the fraction used times the target distance. -/
theorem move_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (s : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ‖((1 - (s + b)) • x + (s + b) • y) - ((1 - s) • x + s • y)‖ = b * ‖y - x‖ := by
  have h : ((1 - (s + b)) • x + (s + b) • y) - ((1 - s) • x + s • y) = b • (y - x) := by
    module
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]

/-- Cauchy--Schwarz in the form used to bound the sum of fees on complete blocks. -/
theorem sum_mass_three_halves {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, w i * Real.sqrt (w i) ≤
      Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i ^ 2) := by
  simpa only [Real.sqrt_sq (hw _), mul_comm (Real.sqrt (w _)) (w _)] using
    Real.sum_sqrt_mul_sqrt_le (f := w) (g := fun i ↦ w i ^ 2) s hw (fun _ ↦ sq_nonneg _)

/-- Complete-block fees, plus a possible left-end fee, are controlled on one interval.
L bounds the square root of the total complete length; S dominates their squared lengths. -/
theorem interval_fee {ι : Type*} (s : Finset ι) (w p b dist : ι → ℝ) {F L S left : ℝ}
    (hF : 0 ≤ F) (hL : 0 < L) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hcap : ∀ i ∈ s, b i ≤ capacity F L (w i) (p i))
    (hd : ∀ i ∈ s, dist i ≤ 1) (hmass : ∑ i ∈ s, w i ≤ L ^ 2)
    (henergy : ∑ i ∈ s, w i ^ 2 ≤ S) (hS : 1 ≤ S) (hleft : left ≤ F) :
    left + ∑ i ∈ s, p i * (b i * dist i) ≤ 2 * F * Real.sqrt S := by
  have hbound : ∑ i ∈ s, p i * (b i * dist i) ≤ F * Real.sqrt S := by
    calc
      _ ≤ ∑ i ∈ s, F / L * (w i * Real.sqrt (w i)) := Finset.sum_le_sum fun i hi ↦
        (edge_fee hF hL (hw i) (hp i hi) (hb i hi) (hcap i hi) (hd i hi)).2
      _ = (F / L) * ∑ i ∈ s, w i * Real.sqrt (w i) := by rw [Finset.mul_sum]
      _ ≤ (F / L) * (Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (sum_mass_three_halves s w hw) (by positivity)
      _ ≤ (F / L) * (L * Real.sqrt S) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul _ (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _) hL.le
        simpa [Real.sqrt_sq hL.le] using Real.sqrt_le_sqrt hmass
      _ = F * Real.sqrt S := by field_simp; ring
  have hF' := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hS) hF
  linarith

/-- The edges charged on [a,b) satisfy a < right i < b. A charged block starting
before a contains a. Two disjoint blocks cannot both do so. -/
theorem exposed_card {ι : Type*} (edges : Finset ι) (left right : ι → ℕ) {a b : ℕ}
    (hcharged : ∀ i ∈ edges, a < right i ∧ right i < b)
    (hdisjoint : ∀ i ∈ edges, ∀ j ∈ edges, i ≠ j → right i ≤ left j ∨ right j ≤ left i) :
    (edges.filter fun i ↦ left i < a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
  by_contra hne
  rcases hdisjoint i hi j hj hne with h | h
  · exact (not_lt_of_ge h) (hj'.trans (hcharged i hi).1)
  · exact (not_lt_of_ge h) (hi'.trans (hcharged j hj).1)

/-- Movement on an arbitrary set of disjoint block exits internal to a physical window.
The mass and energy bounds only concern complete blocks whose exits are charged. -/
theorem charged_exits_fee {ι : Type*} (edges : Finset ι) (left right : ι → ℕ)
    (w p frac dist : ι → ℝ) {a b : ℕ} {F L S : ℝ} (hF : 0 ≤ F) (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i ∈ edges, 0 ≤ p i) (hb : ∀ i ∈ edges, 0 ≤ frac i)
    (hcap : ∀ i ∈ edges, frac i ≤ capacity F L (w i) (p i)) (hd : ∀ i ∈ edges, dist i ≤ 1)
    (hcharged : ∀ i ∈ edges, a < right i ∧ right i < b)
    (hdisjoint : ∀ i ∈ edges, ∀ j ∈ edges, i ≠ j → right i ≤ left j ∨ right j ≤ left i)
    (hmass : ∑ i ∈ edges.filter (fun i ↦ ¬ left i < a), w i ≤ L ^ 2)
    (henergy : ∑ i ∈ edges.filter (fun i ↦ ¬ left i < a), w i ^ 2 ≤ S) (hS : 1 ≤ S) :
    ∑ i ∈ edges, p i * (frac i * dist i) ≤ 2 * F * Real.sqrt S := by
  let partials := edges.filter fun i ↦ left i < a
  let full := edges.filter fun i ↦ ¬ left i < a
  have inEdges {i : ι} (hi : i ∈ full) : i ∈ edges := (Finset.mem_filter.mp hi).1
  have hleft : ∑ i ∈ partials, p i * (frac i * dist i) ≤ F := by
    calc
      _ ≤ ∑ _i ∈ partials, F := by
        apply Finset.sum_le_sum
        intro i hi
        have h := (Finset.mem_filter.mp hi).1
        exact (edge_fee hF hL (hw i) (hp i h) (hb i h) (hcap i h) (hd i h)).1
      _ = (partials.card : ℝ) * F := by simp
      _ ≤ F := by
        have hc : (partials.card : ℝ) ≤ 1 := by
          exact_mod_cast exposed_card edges left right hcharged hdisjoint
        simpa using mul_le_mul_of_nonneg_right hc hF
  have hsum := interval_fee full w p frac dist hF hL hw
    (fun _ hi ↦ hp _ (inEdges hi)) (fun _ hi ↦ hb _ (inEdges hi))
    (fun _ hi ↦ hcap _ (inEdges hi)) (fun _ hi ↦ hd _ (inEdges hi)) hmass henergy hS hleft
  simpa only [partials, full, Finset.sum_filter_add_sum_filter_not] using hsum

/-- Each preterminal block consumes enough capacity to contribute one to the group count.
The two summands correspond to the two fee caps. -/
private theorem count_one {F L w p : ℝ} (hF : 0 < F) (hL : 0 < L) (hw : 1 ≤ w)
    (hp : 0 ≤ p) (hpw : p ≤ w) (hlt : capacity F L w p < 1) :
    1 ≤ capacity F L w p * (L / F) + Real.sqrt (capacity F L w p) * Real.sqrt (w / F) := by
  have hw0 := zero_le_one.trans hw
  have ha0 := capacity_nonneg hF.le hL.le hw0 hp
  have hp0 : p ≠ 0 := by
    intro h
    simp [capacity, h] at hlt
  have hp' := lt_of_le_of_ne hp (Ne.symm hp0)
  have hmin : min (F / p) (F / L * (w * Real.sqrt w) / p) < 1 := by
    apply lt_of_not_ge
    intro hge
    rw [capacity, if_neg hp0, min_eq_left hge] at hlt
    exact (lt_irrefl _ hlt)
  have ha : capacity F L w p = min (F / p) (F / L * (w * Real.sqrt w) / p) := by
    simp [capacity, hp0, min_eq_right hmin.le]
  rcases le_total (F / p) (F / L * (w * Real.sqrt w) / p) with h | h
  · rw [min_eq_left h] at ha
    have hwF : 0 ≤ w / F := by positivity
    have hc : 1 ≤ capacity F L w p * (w / F) := by
      rw [ha]
      calc
        1 = F / p * (p / F) := by field_simp
        _ ≤ _ := by gcongr
    have hs := Real.one_le_sqrt.mpr hc
    rw [Real.sqrt_mul ha0] at hs
    linarith [mul_nonneg ha0 (div_nonneg hL.le hF.le)]
  · rw [min_eq_right h] at ha
    have hwp : p ≤ w * Real.sqrt w :=
      hpw.trans (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hw) hw0)
    have hlow : F / L ≤ capacity F L w p := by
      rw [ha, le_div_iff₀ hp']
      exact mul_le_mul_of_nonneg_left hwp (by positivity)
    have hacc := mul_le_mul_of_nonneg_right hlow (div_nonneg hL.le hF.le)
    have hcancel : F / L * (L / F) = 1 := by field_simp
    rw [hcancel] at hacc
    linarith [mul_nonneg (Real.sqrt_nonneg (capacity F L w p)) (Real.sqrt_nonneg (w / F))]

/-- In any group, its prefix before the closing block has total capacity less than one.
Given that defining prefix property, Lean derives the bound on the whole group's count. -/
theorem group_card {ι : Type*} (s : Finset ι) (w p : ι → ℝ) {F L W : ℝ}
    (hF : 0 < F) (hL : 0 < L) (hw : ∀ i, 1 ≤ w i) (hp : ∀ i, 0 ≤ p i)
    (hpw : ∀ i ∈ s, p i ≤ w i) (hmass : ∑ i ∈ s, w i ≤ W)
    (hbefore : ∑ i ∈ s, capacity F L (w i) (p i) < 1) :
    (s.card : ℝ) + 1 ≤ 1 + L / F + Real.sqrt (W / F) := by
  let a := fun i ↦ capacity F L (w i) (p i)
  have ha : ∀ i, 0 ≤ a i := fun i ↦
    capacity_nonneg hF.le hL.le (zero_le_one.trans (hw i)) (hp i)
  change ∑ i ∈ s, a i < 1 at hbefore
  have hc : (s.card : ℝ) ≤ ∑ i ∈ s, (a i * (L / F) + Real.sqrt (a i) * Real.sqrt (w i / F)) := by
    calc
      _ = ∑ _i ∈ s, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ count_one hF hL (hw i) (hp i) (hpw i hi)
        ((Finset.single_le_sum (fun j _ ↦ ha j) hi).trans_lt hbefore)
  have hterm := Real.sum_sqrt_mul_sqrt_le (f := a) (g := fun i ↦ w i / F) s ha
    (fun i ↦ div_nonneg (zero_le_one.trans (hw i)) hF.le)
  have hroot : Real.sqrt (∑ i ∈ s, a i) ≤ 1 := by simpa using Real.sqrt_le_sqrt hbefore.le
  have hweight : Real.sqrt (∑ i ∈ s, w i / F) ≤ Real.sqrt (W / F) := by
    rw [← Finset.sum_div]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmass hF.le)
  have hpdt : Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, w i / F) ≤ Real.sqrt (W / F) := by
    simpa using mul_le_mul hroot hweight (Real.sqrt_nonneg _) zero_le_one
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hc
  have hfirst := mul_le_mul_of_nonneg_right hbefore.le (div_nonneg hL.le hF.le)
  linarith

/-- The zero-based index where the capacities first reach one from the current group start. -/
def closingIndex (c : ℕ → ℝ) (h : ∃ n : ℕ, 1 ≤ ∑ i ∈ Finset.range (n + 1), c i) : ℕ :=
  Nat.find h

theorem before_closing {c : ℕ → ℝ} (h : ∃ n : ℕ, 1 ≤ ∑ i ∈ Finset.range (n + 1), c i) :
    ∑ i ∈ Finset.range (closingIndex c h), c i < 1 := by
  cases heq : closingIndex c h with
  | zero => simp
  | succ k =>
    have hlt : k < Nat.find h := by change k < closingIndex c h; omega
    exact lt_of_not_ge (Nat.find_min h hlt)

/-- The last fraction exactly completes a move and lies between zero and its capacity. -/
theorem closing_fraction {c : ℕ → ℝ} (h : ∃ n : ℕ, 1 ≤ ∑ i ∈ Finset.range (n + 1), c i) :
    let n := closingIndex c h
    let used := ∑ i ∈ Finset.range n, c i
    let b := min (c n) (1 - used)
    0 ≤ b ∧ b ≤ c n ∧ used + b = 1 := by
  dsimp only
  have hbefore := before_closing h
  have hafter : 1 ≤ ∑ i ∈ Finset.range (closingIndex c h + 1), c i := Nat.find_spec h
  rw [Finset.sum_range_succ] at hafter
  rw [min_eq_right (by linarith)]
  constructor
  · linarith
  constructor <;> linarith

/-- A zero-fee terminal boundary closes this or an earlier group. The block count bound
uses the actual first closing index and the mass all the way through that index. -/
theorem greedy_group_card (w p : ℕ → ℝ) {F L : ℝ} (hF : 0 < F) (hL : 0 < L)
    (hw : ∀ i, 1 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hpw : ∀ i, p i ≤ w i)
    (last : ℕ) (hterminal : p last = 0) :
    let c := fun i ↦ capacity F L (w i) (p i)
    ∃ h : ∃ n : ℕ, 1 ≤ ∑ i ∈ Finset.range (n + 1), c i,
      let n := closingIndex c h
      n ≤ last ∧ (n : ℝ) + 1 ≤ 1 + L / F + Real.sqrt ((∑ i ∈ Finset.range (n + 1), w i) / F) := by
  dsimp only
  let c := fun i ↦ capacity F L (w i) (p i)
  have hterminalCap : 1 ≤ ∑ i ∈ Finset.range (last + 1), c i := by
    have hpos : 0 ≤ ∑ i ∈ Finset.range last, c i :=
      Finset.sum_nonneg fun i _ ↦ capacity_nonneg hF.le hL.le (zero_le_one.trans (hw i)) (hp i)
    rw [Finset.sum_range_succ]
    have h1 : c last = 1 := by simp [c, capacity, hterminal]
    linarith
  let h : ∃ n : ℕ, 1 ≤ ∑ i ∈ Finset.range (n + 1), c i := ⟨last, hterminalCap⟩
  refine ⟨h, Nat.find_min' h hterminalCap, ?_⟩
  let n := closingIndex c h
  have hm : ∑ i ∈ Finset.range n, w i ≤ ∑ i ∈ Finset.range (n + 1), w i := by
    rw [Finset.sum_range_succ]
    linarith [hw n]
  simpa only [Finset.card_range] using
    group_card (Finset.range n) w p hF hL hw hp (fun i _ ↦ hpw i) hm (before_closing h)

end
end CSC2421.SharpFeeCapacity
