import SharpFreshGameCore

/-! The fresh-start benchmark also permits the learner to choose its own source of randomness.
The infimum below ranges over small probability spaces, including the singleton seed. -/
namespace CSC2421.SharpSeedValue

open MeasureTheory
noncomputable section

structure Seed where
  Ω : Type
  measurable : MeasurableSpace Ω
  measure : @Measure Ω measurable
  probability : @IsProbabilityMeasure Ω measurable measure

attribute [instance] Seed.measurable Seed.probability

def singleton : Seed where
  Ω := Unit
  measurable := inferInstance
  measure := Measure.dirac ()
  probability := inferInstance

instance : Nonempty Seed := ⟨singleton⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

def benchmark (X : Set E) (G : ℝ) (a b : ℕ) (p : ℕ → ℝ) : ℝ :=
  sInf (Set.range fun s : Seed ↦ SharpFreshGameCore.value s.measure X G a b p)

theorem le_benchmark {X : Set E} {G c : ℝ} {a b : ℕ} {p : ℕ → ℝ}
    (h : ∀ s : Seed, c ≤ SharpFreshGameCore.value s.measure X G a b p) :
    c ≤ benchmark X G a b p :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨s,rfl⟩; exact h s)

theorem benchmark_le {X : Set E} {G c : ℝ} {a b : ℕ} {p : ℕ → ℝ}
    (h : ∀ s : Seed, c ≤ SharpFreshGameCore.value s.measure X G a b p) (s : Seed) :
    benchmark X G a b p ≤ SharpFreshGameCore.value s.measure X G a b p :=
  csInf_le ⟨c,by rintro _ ⟨v,rfl⟩; exact h v⟩ ⟨s,rfl⟩

end
end CSC2421.SharpSeedValue
