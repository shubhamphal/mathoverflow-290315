module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.GDelta.Basic

@[expose] public section

namespace Mathoverflow290315

open Filter MeasureTheory Set TopologicalSpace

/-- The set of test probability measures witnessing Haar-nullness of `A ⊆ ℝ`. -/
def testMeasures (A : Set ℝ) : Set (ProbabilityMeasure ℝ) :=
  {μ | ∀ x : ℝ, (μ : Measure ℝ) ((fun y => y + x) '' A) = 0}

/-- A subset `A ⊆ ℝ` is generically Haar-null if `testMeasures A` is comeager in
`ProbabilityMeasure ℝ`. -/
def GenHaarNull (A : Set ℝ) : Prop :=
  testMeasures A ∈ residual (ProbabilityMeasure ℝ)

/-- Membership in the sigma-ideal `E` of subsets of `ℝ` covered by countably many compact
Lebesgue-null sets. -/
def CoveredByCompactNull (A : Set ℝ) : Prop :=
  ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n

/-- Disproof of the conjunctive MathOverflow 290315 statement. -/
theorem mathoverflow_290315 :
    ¬ ((∃ A : Set ℝ, MeasurableSet A ∧ GenHaarNull A ∧
        ¬ ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n) ∧
      (∃ A : Set ℝ, MeasurableSet A ∧ IsMeagre A ∧ volume A = 0 ∧ ¬ GenHaarNull A)) := by
  sorry

/-- Analytic characterization of generically Haar-null subsets of `ℝ`. -/
theorem analytic_genHaarNull_iff {A : Set ℝ} (hA : AnalyticSet A) :
    GenHaarNull A ↔
      ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n := by
  sorry

/-- Borel characterization of generically Haar-null subsets of `ℝ`. -/
theorem borel_genHaarNull_iff {A : Set ℝ} (hA : MeasurableSet A) :
    GenHaarNull A ↔
      ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n := by
  sorry

/-- Borel-hull equivalence with countable unions of closed Lebesgue-null sets. -/
theorem borel_hull_genHaarNull_iff_closed {A : Set ℝ} :
    (∃ B : Set ℝ, MeasurableSet B ∧ A ⊆ B ∧ GenHaarNull B) ↔
      ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n) ∧ volume (F n) = 0) ∧ A ⊆ ⋃ n, F n := by
  sorry

/-- Disproof of Banakh's Conjecture 1 (MathOverflow 290315). -/
theorem not_conjecture_one :
    ¬ ∃ A : Set ℝ, MeasurableSet A ∧ GenHaarNull A ∧
      ¬ ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n := by
  sorry

/-- Proof of Banakh's Conjecture 2 (MathOverflow 290315). -/
theorem conjecture_two :
    ∃ A : Set ℝ, MeasurableSet A ∧ IsMeagre A ∧ volume A = 0 ∧ ¬ GenHaarNull A := by
  sorry

/-- Classification of Dodos's trichotomy for Borel subsets of `ℝ`. -/
theorem borel_testMeasures_trichotomy {A : Set ℝ} (hA : MeasurableSet A) :
    (testMeasures A = ∅ ↔ volume A ≠ 0) ∧
    (Dense (testMeasures A) ∧ IsMeagre (testMeasures A) ↔
      volume A = 0 ∧ ¬ CoveredByCompactNull A) ∧
    (GenHaarNull A ↔ CoveredByCompactNull A) := by
  sorry

end Mathoverflow290315

end
