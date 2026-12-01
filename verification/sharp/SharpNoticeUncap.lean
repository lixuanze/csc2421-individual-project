import SharpVectorNotice
import LocalMovementTheorem

/-! Removing the fee cap for Euclidean actions. The auxiliary estimate is required for the
linear scores at the auxiliary actions, using the feedback observed at the played actions. -/
namespace CSC2421.SharpNoticeUncap

open Finset CSC2421.LocalMovement CSC2421.SharpVectorNotice
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def movement (p : ℕ → ℝ) (x : ℕ → E) (a b : ℕ) : ℝ :=
  ∑ t ∈ Ico a b, p (t+1) * dist (x t) (x (t+1))

def variation (p : ℕ → ℝ) (h : ℕ → E) (a b : ℕ) : ℝ :=
  ∑ s ∈ Ioc a b, (‖h s‖ ^ 2 + p s * ‖h s‖)

def linear (h y : ℕ → E) (u : E) (a b : ℕ) : ℝ :=
  ∑ t ∈ Icc a b, ⟪h t, y t-u⟫

def regret (f : ℕ → E → ℝ) (p : ℕ → ℝ) (x : ℕ → E) (u : E) (a b : ℕ) : ℝ :=
  (∑ t ∈ Icc a b, (f t (x t)-f t u)) + movement p x a b

private theorem sum_window (v : ℕ → ℝ) (a n : ℕ) :
    (∑ t ∈ Ico a (a+n), v t) = ∑ i ∈ range n, v (a+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, sum_Ico_succ_top (by omega), sum_range_succ, ih]

private theorem sum_closed (v : ℕ → ℝ) (a n : ℕ) :
    (∑ t ∈ Icc a (a+n), v t) = ∑ i ∈ range (n+1), v (a+i) := by
  simpa only [Nat.Ico_succ_right, Nat.add_succ] using sum_window v a (n+1)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem held_mem (X : Set E) (H : ℝ) (p : ℕ → ℝ) (y : ℕ → E) {T : ℕ}
    (hy : ∀ t ≤ T, y t ∈ X) {t : ℕ} (ht : t ≤ T) : held H p y t ∈ X := by
  induction t with
  | zero => exact hy 0 ht
  | succ t ih => simp only [held]; split_ifs <;> first | exact hy _ ht | exact ih (by omega)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem held_agree (H : ℝ) {p q : ℕ → ℝ} {y z : ℕ → E} (t : ℕ)
    (hp : ∀ s ≤ t, p s = q s) (hy : ∀ s ≤ t, y s = z s) :
    held H p y t = held H q z t := by
  induction t with
  | zero => exact hy 0 le_rfl
  | succ t ih =>
    simp only [held, hp _ le_rfl, hy _ le_rfl]
    split_ifs
    · rfl
    · exact ih (fun s hs ↦ hp _ (by omega)) (fun s hs ↦ hy _ (by omega))

private theorem loss_magnitude {h y : ℕ → E} {u : E} {X : Set E} {t : ℕ}
    (diam : ∀ v ∈ X, ∀ w ∈ X, dist v w ≤ 1) (hy : y t ∈ X) (hu : u ∈ X)
    (hh : ‖h t‖ ≤ 1) : |⟪h t, y t-u⟫| ≤ 1 := by
  have d : ‖y t-u‖ ≤ 1 := by simpa [dist_eq_norm] using diam _ hy _ hu
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hh d (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- Every interval under unrestricted fees, including singletons. The hypothesis on the
auxiliary run is only for the capped schedule. Rounds are numbered from 0 through T. -/
theorem uncap (X : Set E) (diam : ∀ v ∈ X, ∀ w ∈ X, dist v w ≤ 1)
    (T : ℕ) (p : ℕ → ℝ) (hp : ∀ s, 0 ≤ p s) (h y : ℕ → E)
    (hy : ∀ t ≤ T, y t ∈ X) (hh : ∀ t ≤ T, ‖h t‖ ≤ 1) (f : ℕ → E → ℝ)
    (u : E) (hu : u ∈ X) {L C : ℝ} (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hs : ∀ t ≤ T, f t (held ((T:ℝ)+1) p y t) - f t u ≤
      ⟪h t, held ((T:ℝ)+1) p y t-u⟫)
    (aux : ∀ a b, a ≤ b → b ≤ T → ∀ M : ℝ, 0 ≤ M →
      (∀ s ∈ Ioc a b, min (p s) ((T:ℝ)+1) ≤ M) →
      linear h y u a b + movement (fun s ↦ min (p s) ((T:ℝ)+1)) y a b ≤
        C * (L^2 * (1+M) + L * Real.sqrt (variation (fun s ↦ min (p s) ((T:ℝ)+1)) h a b)))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T) :
    regret f p (held ((T:ℝ)+1) p y) u a b ≤
      8*C * (L^2 * (1+localMax p a b) + L * Real.sqrt (variation p h a b)) := by
  let H : ℝ := T+1
  let q := fun s ↦ min (p s) H
  let x := held H p y
  let M := localMax p a b
  have hH : 1 ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hM : 0 ≤ M := localMax_nonneg _ _ _
  have hq (s : ℕ) : 0 ≤ q s := le_min (hp s) (by linarith)
  have hR : 0 ≤ L*Real.sqrt (variation p h a b) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hL2 : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hLL : L ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hpot : 1+M ≤ C*(L^2*(1+M)) := by
    calc
      _ = 1*(1*(1+M)) := by ring
      _ ≤ _ := by gcongr
  have hx {t} (ht : t ≤ T) : x t ∈ X := held_mem X H p y hy ht
  by_cases cheap : ∀ s ∈ Ioc a b, p s ≤ H
  · let n := b-a
    have hn : b = a+n := by dsimp [n]; omega
    have cmp := cheap_window H M hM p hp y h f u a n
      (fun i hi ↦ ⟨le_localMax p (mem_Ioc.mpr (by omega)), cheap _ (mem_Ioc.mpr (by omega))⟩)
      (fun i hi ↦ hs _ (by omega))
    have ce : regret f p x u a b ≤ linear h y u a b + movement q y a b +
        (‖h a‖+M)*dist (x a) (y a) := by
      simpa only [regret, linear, movement, hn, sum_closed, sum_window, x, q] using cmp
    have ve : variation q h a b = variation p h a b := by
      apply sum_congr rfl; intro s hs'; rw [show q s = p s from min_eq_left (cheap s hs')]
    have haux := aux a b hab hb M hM (fun s hsi ↦ (min_le_left _ _).trans (le_localMax p hsi))
    change linear h y u a b + movement q y a b ≤ C*(L^2*(1+M)+L*_) at haux
    change linear h y u a b + movement q y a b ≤ C*(L^2*(1+M)+L*Real.sqrt (variation q h a b)) at haux
    rw [ve] at haux
    have hgap : (‖h a‖+M)*dist (x a) (y a) ≤ 1+M := by
      simpa using mul_le_mul (add_le_add_right (hh a (hab.trans hb)) M)
        (diam _ (hx (hab.trans hb)) _ (hy _ (hab.trans hb))) dist_nonneg (by linarith : 0 ≤ 1+M)
    change regret f p x u a b ≤ 8*C*(L^2*(1+M)+L*Real.sqrt (variation p h a b))
    nlinarith only [ce, haux, hgap, hpot, mul_nonneg (by linarith : 0 ≤ C) hR, hM]
  · push_neg at cheap
    obtain ⟨s, hsi, hbig⟩ := cheap
    have hHM : H ≤ M := hbig.le.trans (le_localMax _ hsi)
    have hfull := aux 0 T (Nat.zero_le T) le_rfl H (by linarith) (fun s _ ↦ min_le_right _ _)
    change linear h y u 0 T + movement q y 0 T ≤
      C*(L^2*(1+H)+L*Real.sqrt (variation q h 0 T)) at hfull
    have hV : variation q h 0 T ≤ H^2*4 := by
      calc
        _ ≤ ∑ _s ∈ Ioc 0 T, (1+H) := by
          apply sum_le_sum; intro s hsi
          have hh' := hh s (mem_Ioc.mp hsi).2
          have hs2 : ‖h s‖^2 ≤ 1 := by simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hh'
          have hmix := mul_le_mul (min_le_right (p s) H) hh' (norm_nonneg _) (by linarith : 0 ≤ H)
          change _ + q s * ‖h s‖ ≤ _
          dsimp [q]; linarith
        _ ≤ H^2*4 := by simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; dsimp [H]; nlinarith [sq_nonneg (T:ℝ), Nat.cast_nonneg (α := ℝ) T]
    have hroot : Real.sqrt (variation q h 0 T) ≤ 2*H := by
      apply (Real.sqrt_le_iff).mpr; constructor <;> nlinarith
    have lower : -H ≤ linear h y u 0 T := by
      calc
        -H = ∑ _t ∈ Icc 0 T, (-1:ℝ) := by simp [H, Nat.card_Icc]
        _ ≤ _ := sum_le_sum fun t ht ↦ (abs_le.mp
          (loss_magnitude diam (hy _ (mem_Icc.mp ht).2) hu (hh _ (mem_Icc.mp ht).2))).1
    have fullMove : movement p x 0 T ≤ movement q y 0 T := by
      have cm := movement_prefix H (by linarith) p hp y T
      simp only [movement, Nat.Ico_zero_eq_range]
      dsimp only [x,q]
      linarith only [cm, mul_nonneg (by linarith : 0 ≤ H) (dist_nonneg (x := held H p y T) (y := y T))]
    have localMove : movement p x a b ≤ movement p x 0 T :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le _) hb)
        (fun t _ _ ↦ mul_nonneg (hp _) dist_nonneg)
    have localLoss : (∑ t ∈ Icc a b, (f t (x t)-f t u)) ≤ H := by
      calc
        _ ≤ ∑ _t ∈ Icc a b, (1:ℝ) := sum_le_sum fun t ht ↦
          (hs t ((mem_Icc.mp ht).2.trans hb)).trans (abs_le.mp
            (loss_magnitude diam (hx ((mem_Icc.mp ht).2.trans hb)) hu
              (hh _ ((mem_Icc.mp ht).2.trans hb)))).2
        _ = ((Icc a b).card : ℝ) := by simp
        _ ≤ ((Icc 0 T).card : ℝ) := by exact_mod_cast card_le_card (Icc_subset_Icc (Nat.zero_le a) hb)
        _ = H := by simp [H, Nat.card_Icc]
    have hr' := mul_le_mul_of_nonneg_left hroot (by linarith : 0 ≤ L)
    have hbnd : L^2*(1+H)+L*Real.sqrt (variation q h 0 T) ≤ 3*(L^2*(1+M)) := by
      nlinarith only [hr', mul_le_mul_of_nonneg_left hHM (sq_nonneg L),
        mul_le_mul_of_nonneg_right hLL (by linarith : 0 ≤ H), sq_nonneg L]
    have hmul := mul_le_mul_of_nonneg_left hbnd (by linarith : 0 ≤ C)
    change _ + movement p x a b ≤ 8*C*(L^2*(1+M)+L*Real.sqrt (variation p h a b))
    nlinarith only [hfull,lower,fullMove,localMove,localLoss,hmul,hpot,hHM,hM,
      mul_nonneg (by linarith : 0 ≤ C) hR]

end
end CSC2421.SharpNoticeUncap
