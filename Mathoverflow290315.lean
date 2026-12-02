module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.GDelta.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Generically Haar-Null Sets in the Real Line (MathOverflow 290315)

We resolve both conjectures of Taras Banakh (MathOverflow 290315, January 9, 2018) on generically
Haar-null subsets of `ℝ` (in the sense of P. Dodos), together with the real-line case of the
corresponding open problem of T. Banakh, Sz. Glab, E. Jablonska, and J. Swaczyna (*Dissertationes
Mathematicae* 564, 2021, `arXiv:1803.06712`), by proving a complete characterization for analytic
(and hence all Borel) sets: an analytic set `A ⊆ ℝ` is generically Haar-null if and only if `A`
can be covered by countably many compact (equivalently, closed) Lebesgue-null sets.

Consequently:
1. Banakh's Conjecture 1 is **false** (`not_conjecture_one`): every Borel (indeed analytic)
   generically Haar-null subset of `ℝ` can be covered by countably many compact Lebesgue-null
   sets (`analytic_genHaarNull_iff`, `borel_genHaarNull_iff`, `borel_hull_genHaarNull_iff_closed`).
   This refutes the conjunction of both conjectures (`mathoverflow_290315`).
2. Banakh's Conjecture 2 is **true** (`conjecture_two`): there exists a Borel (`G_delta`), meager,
   Lebesgue-null subset of `[0, 1]` that is not generically Haar-null (obtained as a dense
   `G_delta` Lebesgue-null subset of the Lebesgue support of a fat Cantor set).
3. Dodos's trichotomy for Borel subsets of `ℝ` is completely classified
   (`borel_testMeasures_trichotomy`): `testMeasures A` is empty iff `volume A ≠ 0`, dense and
   meager iff `volume A = 0` and `A` is not covered by countably many compact Lebesgue-null sets,
   and comeager iff `A` is covered by countably many compact Lebesgue-null sets.
-/

namespace Mathoverflow290315

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ## Section 1: Core Definitions and Sigma-Ideal Closure -/

/-- The set of test probability measures witnessing Haar-nullness of `A ⊆ ℝ`. -/
@[expose] public def testMeasures (A : Set ℝ) : Set (ProbabilityMeasure ℝ) :=
  {μ | ∀ x : ℝ, (μ : Measure ℝ) ((fun y => y + x) '' A) = 0}

/-- A subset `A ⊆ ℝ` is generically Haar-null if `testMeasures A` is comeager in
`ProbabilityMeasure ℝ`. -/
@[expose] public def GenHaarNull (A : Set ℝ) : Prop :=
  testMeasures A ∈ residual (ProbabilityMeasure ℝ)

/-- Membership in the sigma-ideal `E` of subsets of `ℝ` covered by countably many compact
Lebesgue-null sets. -/
@[expose] public def CoveredByCompactNull (A : Set ℝ) : Prop :=
  ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n

lemma translate_eq_preimage (A : Set ℝ) (x : ℝ) :
    (fun y : ℝ => y + x) '' A = (fun y : ℝ => y - x) ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hy
    exact ⟨y - x, hy, sub_add_cancel y x⟩

lemma volume_translate (A : Set ℝ) (x : ℝ) :
    volume ((fun y : ℝ => y + x) '' A) = volume A := by
  rw [translate_eq_preimage]
  simp [sub_eq_add_neg, measure_preimage_add_right]

lemma volume_sub_left_preimage (A : Set ℝ) (y : ℝ) :
    volume {x : ℝ | y - x ∈ A} = volume A := by
  have heq : {x : ℝ | y - x ∈ A} =
      (fun x : ℝ => (-1 : ℝ) * x) ⁻¹' ((fun x : ℝ => x + y) ⁻¹' A) := by
    ext x
    simp [sub_eq_add_neg, add_comm]
  rw [heq, Real.volume_preimage_mul_left (show (-1 : ℝ) ≠ 0 by norm_num),
    measure_preimage_add_right]
  simp

lemma coveredByCompactNull_empty : CoveredByCompactNull ∅ :=
  ⟨fun _ => ∅, fun _ => ⟨isCompact_empty, measure_empty⟩, empty_subset _⟩

lemma CoveredByCompactNull.mono {A B : Set ℝ} (hB : CoveredByCompactNull B) (hAB : A ⊆ B) :
    CoveredByCompactNull A := by
  rcases hB with ⟨K, hK, hBK⟩
  exact ⟨K, hK, hAB.trans hBK⟩

lemma coveredByCompactNull_of_isCompact {K : Set ℝ} (hK : IsCompact K) (hvol : volume K = 0) :
    CoveredByCompactNull K :=
  ⟨fun _ => K, fun _ => ⟨hK, hvol⟩, fun _ hx => mem_iUnion.2 ⟨0, hx⟩⟩

lemma coveredByCompactNull_iUnion {S : ℕ → Set ℝ}
    (hS : ∀ m, CoveredByCompactNull (S m)) : CoveredByCompactNull (⋃ m, S m) := by
  choose K hK hsub using hS
  refine ⟨fun p => K p.unpair.1 p.unpair.2, fun p => hK p.unpair.1 p.unpair.2, ?_⟩
  intro x hx
  rcases mem_iUnion.1 hx with ⟨m, hm⟩
  rcases mem_iUnion.1 (hsub m hm) with ⟨n, hn⟩
  refine mem_iUnion.2 ⟨Nat.pair m n, ?_⟩
  simpa [Nat.unpair_pair] using hn

lemma coveredByCompactNull_biUnion_countable {ι : Type*} [Countable ι] {I : Set ι}
    {S : ι → Set ℝ} (hS : ∀ i ∈ I, CoveredByCompactNull (S i)) :
    CoveredByCompactNull (⋃ i ∈ I, S i) := by
  have hIc : I.Countable := to_countable I
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simpa using coveredByCompactNull_empty
  · rcases hIc.exists_eq_range hne with ⟨e, rfl⟩
    have hcov : CoveredByCompactNull (⋃ n, S (e n)) :=
      coveredByCompactNull_iUnion fun n => hS (e n) (mem_range_self n)
    refine hcov.mono ?_
    intro x hx
    rcases mem_iUnion₂.1 hx with ⟨_, ⟨n, rfl⟩, hxn⟩
    exact mem_iUnion.2 ⟨n, hxn⟩

lemma exists_nat_not_covered_inter_Ioo {A : Set ℝ} (hA : ¬ CoveredByCompactNull A) :
    ∃ R : ℕ, 1 ≤ R ∧ ¬ CoveredByCompactNull (A ∩ Ioo (-(R : ℝ)) (R : ℝ)) := by
  by_contra hall
  apply hA
  have hcov : CoveredByCompactNull (⋃ n : ℕ, A ∩ Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) := by
    refine coveredByCompactNull_iUnion fun n => ?_
    by_contra hn
    exact hall ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), hn⟩
  refine hcov.mono fun x hx => ?_
  rcases exists_nat_gt |x| with ⟨m, hm⟩
  have hlt : |x| < ((m + 1 : ℕ) : ℝ) := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
  exact mem_iUnion.2 ⟨m, hx, (abs_lt.1 hlt).1, (abs_lt.1 hlt).2⟩

lemma testMeasures_mono {A B : Set ℝ} (hAB : A ⊆ B) : testMeasures B ⊆ testMeasures A := by
  intro μ hμ x
  exact measure_mono_null (image_mono hAB) (hμ x)

lemma testMeasures_iUnion (S : ℕ → Set ℝ) :
    (⋂ n, testMeasures (S n)) ⊆ testMeasures (⋃ n, S n) := by
  intro μ hμ x
  rw [image_iUnion]
  exact measure_iUnion_null fun n => (mem_iInter.1 hμ n) x

lemma GenHaarNull.mono {A B : Set ℝ} (hB : GenHaarNull B) (hAB : A ⊆ B) : GenHaarNull A :=
  Filter.mem_of_superset hB (testMeasures_mono hAB)

lemma genHaarNull_iUnion {S : ℕ → Set ℝ} (hS : ∀ n, GenHaarNull (S n)) :
    GenHaarNull (⋃ n, S n) :=
  Filter.mem_of_superset (countable_iInter_mem.2 hS) (testMeasures_iUnion S)

/-! ## Section 2: Weak Topology, Baireness, and Dense Families in `ProbabilityMeasure ℝ` -/

lemma isOpen_measure_open_gt {G : Set ℝ} (hG : IsOpen G) (c : ℝ≥0∞) :
    IsOpen {μ : ProbabilityMeasure ℝ | c < (μ : Measure ℝ) G} := by
  rw [isOpen_iff_mem_nhds]
  intro μ hμ
  by_contra hnot
  let S : Set (ProbabilityMeasure ℝ) := {ν | (ν : Measure ℝ) G ≤ c}
  have hnb : (𝓝 μ ⊓ 𝓟 S).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    by_contra hempty
    apply hnot
    filter_upwards [hU] with ν hν
    by_contra hle
    exact hempty ⟨ν, hν, le_of_not_gt hle⟩
  rcases exists_seq_tendsto (𝓝 μ ⊓ 𝓟 S) with ⟨μs, hlim_inf⟩
  have hlim : Tendsto μs atTop (𝓝 μ) := (tendsto_inf.1 hlim_inf).1
  have hle : ∀ᶠ n in atTop, (μs n : Measure ℝ) G ≤ c := by
    have hmem : ∀ᶠ n in atTop, μs n ∈ S := tendsto_principal.1 (tendsto_inf.1 hlim_inf).2
    exact hmem
  have hport : (μ : Measure ℝ) G ≤ atTop.liminf fun n => (μs n : Measure ℝ) G :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG
  have hsup : (atTop.liminf fun n => (μs n : Measure ℝ) G) ≤ c :=
    liminf_le_of_frequently_le' hle.frequently
  exact (not_le_of_gt hμ) (hport.trans hsup)

lemma isOpen_forall_translate_lt {K : Set ℝ} (hK : IsCompact K) (R : ℝ) (c : ℝ≥0∞) :
    IsOpen {μ : ProbabilityMeasure ℝ |
      ∀ x ∈ Icc (-R) R, (μ : Measure ℝ) ((fun y => y + x) '' K) < c} := by
  rw [isOpen_iff_mem_nhds]
  intro μ hμ
  by_contra hnot
  let S : Set (ProbabilityMeasure ℝ) :=
    {ν | ∃ x ∈ Icc (-R) R, c ≤ (ν : Measure ℝ) ((fun y => y + x) '' K)}
  have hnb : (𝓝 μ ⊓ 𝓟 S).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    by_contra hempty
    apply hnot
    filter_upwards [hU] with ν hν x hx
    by_contra hge
    exact hempty ⟨ν, hν, x, hx, le_of_not_gt hge⟩
  rcases exists_seq_tendsto (𝓝 μ ⊓ 𝓟 S) with ⟨μs₀, hlim_inf⟩
  have hlim₀ : Tendsto μs₀ atTop (𝓝 μ) := (tendsto_inf.1 hlim_inf).1
  rcases eventually_atTop.1 (tendsto_principal.1 (tendsto_inf.1 hlim_inf).2) with ⟨N₀, hN₀⟩
  let μs : ℕ → ProbabilityMeasure ℝ := fun n => μs₀ (n + N₀)
  have hlim : Tendsto μs atTop (𝓝 μ) := hlim₀.comp (tendsto_add_atTop_nat N₀)
  have hex : ∀ n : ℕ, ∃ x ∈ Icc (-R) R, c ≤ (μs n : Measure ℝ) ((fun y => y + x) '' K) :=
    fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  choose xs hxs hge using hex
  rcases isCompact_Icc.tendsto_subseq hxs with ⟨x₀, hx₀, φ, hφmono, hxφ⟩
  have hμlim : Tendsto (μs ∘ φ) atTop (𝓝 μ) := hlim.comp hφmono.tendsto_atTop
  let K₀ : Set ℝ := (fun y => y + x₀) '' K
  have hK₀closed : IsClosed K₀ := (hK.image (continuous_add_const x₀)).isClosed
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hFj : ∀ j : ℕ, c ≤ (μ : Measure ℝ) (Metric.cthickening (δ j) K₀) := by
    intro j
    have hδpos : 0 < δ j := by positivity
    have hev : ∀ᶠ n in atTop, dist (xs (φ n)) x₀ < δ j :=
      eventually_atTop.2 (Metric.tendsto_atTop.1 hxφ (δ j) hδpos)
    have hle_ev : ∀ᶠ n in atTop,
        c ≤ ((μs (φ n) : ProbabilityMeasure ℝ) : Measure ℝ) (Metric.cthickening (δ j) K₀) := by
      filter_upwards [hev] with n hn
      refine (hge (φ n)).trans (measure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      refine Metric.mem_cthickening_of_edist_le (y + xs (φ n)) (y + x₀) (δ j) K₀ ⟨y, hy, rfl⟩ ?_
      have hd : dist (y + xs (φ n)) (y + x₀) = dist (xs (φ n)) x₀ := by
        simp [Real.dist_eq]
      rw [edist_dist, hd]
      exact ENNReal.ofReal_le_ofReal hn.le
    have hls : c ≤ atTop.limsup fun n =>
        ((μs (φ n) : ProbabilityMeasure ℝ) : Measure ℝ) (Metric.cthickening (δ j) K₀) :=
      le_limsup_of_frequently_le (Eventually.frequently hle_ev)
        ⟨1, eventually_map.2 (Eventually.of_forall fun _ => prob_le_one)⟩
    exact hls.trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμlim Metric.isClosed_cthickening)
  have hanti : Antitone fun j : ℕ => Metric.cthickening (δ j) K₀ := by
    intro i j hij
    refine Metric.cthickening_mono ?_ K₀
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hinter : (⋂ j : ℕ, Metric.cthickening (δ j) K₀) = K₀ := by
    refine Subset.antisymm ?_
      (subset_iInter fun j => Metric.self_subset_cthickening K₀)
    intro z hz
    rw [← hK₀closed.closure_eq, Metric.mem_closure_iff_infEDist_zero]
    refine nonpos_iff_eq_zero.1 ?_
    have hle_all : ∀ j : ℕ, Metric.infEDist z K₀ ≤ ENNReal.ofReal (δ j) := fun j =>
      Metric.mem_cthickening_iff.1 (mem_iInter.1 hz j)
    have hδlim : Tendsto (fun j : ℕ => ENNReal.ofReal (δ j)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto' hδlim hle_all
  have hmeas_eq : (μ : Measure ℝ) K₀ = ⨅ j : ℕ, (μ : Measure ℝ) (Metric.cthickening (δ j) K₀) := by
    conv_lhs => rw [← hinter]
    exact hanti.measure_iInter (fun _ => Metric.isClosed_cthickening.nullMeasurableSet)
      ⟨0, measure_ne_top (μ : Measure ℝ) _⟩
  have hc_le : c ≤ (μ : Measure ℝ) K₀ := hmeas_eq ▸ le_iInf hFj
  exact (not_le_of_gt (hμ x₀ hx₀)) hc_le

lemma exists_nat_measure_Ioo_gt (μ : ProbabilityMeasure ℝ) {c : ℝ≥0∞} (hc : c < 1) :
    ∃ M : ℕ, 1 ≤ M ∧ c < (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ)) := by
  have hmono : Monotone fun n : ℕ => Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) := by
    intro i j hij x hx
    have hle : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.add_le_add_right hij 1
    exact ⟨lt_of_le_of_lt (neg_le_neg hle) hx.1, lt_of_lt_of_le hx.2 hle⟩
  have hunion : (⋃ n : ℕ, Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Ioo, mem_univ, iff_true]
    rcases exists_nat_gt |x| with ⟨n, hn⟩
    have hlt : |x| < ((n + 1 : ℕ) : ℝ) := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
    exact ⟨n, (abs_lt.1 hlt).1, (abs_lt.1 hlt).2⟩
  have hsup : (⨆ n : ℕ, (μ : Measure ℝ) (Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ))) = 1 := by
    rw [← hmono.measure_iUnion, hunion, measure_univ]
  rw [← hsup, lt_iSup_iff] at hc
  rcases hc with ⟨n, hn⟩
  exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), hn⟩

/-- `ProbabilityMeasure ℝ` is a Baire space, proved directly via metrizable regularity and
Prokhorov's tightness theorem. -/
public theorem baireSpace_probabilityMeasure_real : BaireSpace (ProbabilityMeasure ℝ) := by
  refine ⟨fun U hU hUd => ?_⟩
  rw [dense_iff_inter_open]
  intro O hO hOne
  let tailThresh : ℕ → ℝ≥0∞ := fun n => 1 - ((1 / 2 : ℝ≥0∞) ^ (n + 1))
  have hthresh_lt : ∀ n, tailThresh n < 1 := by
    intro n
    refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
    exact ne_of_gt (ENNReal.pow_pos (by simp) _)
  have hstep : ∀ (n : ℕ) (A : Set (ProbabilityMeasure ℝ)), IsOpen A → A.Nonempty →
      ∃ (V : Set (ProbabilityMeasure ℝ)) (ν : ProbabilityMeasure ℝ) (M : ℕ),
        IsOpen V ∧ ν ∈ V ∧ closure V ⊆ A ∩ U n ∧
        ∀ μ ∈ closure V, tailThresh n < (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ)) := by
    intro n A hA hAne
    rcases (hUd n).inter_open_nonempty A hA hAne with ⟨ν, hνA, hνU⟩
    rcases exists_nat_measure_Ioo_gt ν (hthresh_lt n) with ⟨M, _, hM⟩
    let W : Set (ProbabilityMeasure ℝ) :=
      (A ∩ U n) ∩ {μ | tailThresh n < (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ))}
    have hWopen : IsOpen W :=
      (hA.inter (hU n)).inter (isOpen_measure_open_gt isOpen_Ioo (tailThresh n))
    have hνW : ν ∈ W := ⟨⟨hνA, hνU⟩, hM⟩
    rcases exists_mem_nhds_isClosed_subset (hWopen.mem_nhds hνW) with ⟨F, hFnhds, hFcl, hFW⟩
    rcases mem_nhds_iff.1 hFnhds with ⟨V, hVF, hVopen, hνV⟩
    have hclW : closure V ⊆ W := (closure_minimal hVF hFcl).trans hFW
    exact ⟨V, ν, M, hVopen, hνV, fun μ hμ => (hclW hμ).1, fun μ hμ => (hclW hμ).2⟩
  choose Vstep νstep Mstep hstep_spec using fun (n : ℕ)
      (A : {A : Set (ProbabilityMeasure ℝ) // IsOpen A ∧ A.Nonempty}) =>
    hstep n A.1 A.2.1 A.2.2
  let buildA : ℕ → {A : Set (ProbabilityMeasure ℝ) // IsOpen A ∧ A.Nonempty} :=
    Nat.rec
      ⟨Vstep 0 ⟨O, hO, hOne⟩, (hstep_spec 0 ⟨O, hO, hOne⟩).1,
        ⟨νstep 0 ⟨O, hO, hOne⟩, (hstep_spec 0 ⟨O, hO, hOne⟩).2.1⟩⟩
      fun n prev =>
        ⟨Vstep (n + 1) prev, (hstep_spec (n + 1) prev).1,
          ⟨νstep (n + 1) prev, (hstep_spec (n + 1) prev).2.1⟩⟩
  let prevA : ℕ → {A : Set (ProbabilityMeasure ℝ) // IsOpen A ∧ A.Nonempty}
    | 0 => ⟨O, hO, hOne⟩
    | n + 1 => buildA n
  have hbuild_eq : ∀ n, (buildA n).1 = Vstep n (prevA n) := by
    intro n; cases n <;> rfl
  have hcl_prev : ∀ n, closure (buildA n).1 ⊆ (prevA n).1 := by
    intro n μ hμ
    rw [hbuild_eq n] at hμ
    exact ((hstep_spec n (prevA n)).2.2.1 hμ).1
  have hcl_U : ∀ n, closure (buildA n).1 ⊆ U n := by
    intro n μ hμ
    rw [hbuild_eq n] at hμ
    exact ((hstep_spec n (prevA n)).2.2.1 hμ).2
  let νseq : ℕ → ProbabilityMeasure ℝ := fun k => νstep k (prevA k)
  let Mseq : ℕ → ℕ := fun k => Mstep k (prevA k)
  have hcl_tail : ∀ n, ∀ μ ∈ closure (buildA n).1,
      tailThresh n < (μ : Measure ℝ) (Ioo (-(Mseq n : ℝ)) (Mseq n : ℝ)) := by
    intro n μ hμ
    rw [hbuild_eq n] at hμ
    exact (hstep_spec n (prevA n)).2.2.2 μ hμ
  have hnest : ∀ {m k : ℕ}, m ≤ k → closure (buildA k).1 ⊆ closure (buildA m).1 := by
    intro m k hmk
    induction hmk with
    | refl => exact Subset.rfl
    | @step j _ ih =>
      exact (hcl_prev (j + 1)).trans (subset_closure.trans ih)
  have hνmem : ∀ {m k : ℕ}, m ≤ k → νseq k ∈ closure (buildA m).1 := by
    intro m k hmk
    refine hnest hmk (subset_closure ?_)
    rw [hbuild_eq k]
    exact (hstep_spec k (prevA k)).2.1
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range νseq} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε1 : 1 ≤ ε
    · exact ⟨∅, isCompact_empty, fun μ _ => by
        rcases ‹μ ∈ _› with ⟨ρ, _, rfl⟩
        exact prob_le_one.trans hε1⟩
    have hpow_lim : Tendsto (fun n : ℕ => ((1 / 2 : ℝ≥0∞) ^ (n + 1))) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    rcases (hpow_lim.eventually (gt_mem_nhds hε)).exists with ⟨n₀, hn₀⟩
    have hfin : ∀ j : ℕ, ∃ K : ℕ, ((νseq j : Measure ℝ) (Icc (-(K : ℝ)) (K : ℝ))ᶜ) ≤ ε := by
      intro j
      have h1sub : 1 - ε < 1 :=
        ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ne_of_gt hε)
      rcases exists_nat_measure_Ioo_gt (νseq j) h1sub with ⟨K, _, hK⟩
      refine ⟨K, ?_⟩
      have hle : 1 - ε ≤ (νseq j : Measure ℝ) (Icc (-(K : ℝ)) (K : ℝ)) :=
        hK.le.trans (measure_mono Ioo_subset_Icc_self)
      rw [prob_compl_eq_one_sub isClosed_Icc.measurableSet]
      have hadd : (1 : ℝ≥0∞) ≤ ε + (νseq j : Measure ℝ) (Icc (-(K : ℝ)) (K : ℝ)) := by
        simpa [add_comm] using tsub_le_iff_right.1 hle
      exact tsub_le_iff_right.2 (by simpa [add_comm] using hadd)
    choose Kfin hKfin using hfin
    let B : ℕ := max (Mseq n₀) ((Finset.range (n₀ + 1)).sup Kfin)
    refine ⟨Icc (-(B : ℝ)) (B : ℝ), isCompact_Icc, ?_⟩
    rintro _ ⟨ρ, ⟨k, rfl⟩, rfl⟩
    by_cases hkn : k ≤ n₀
    · have hKB : (Kfin k : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast le_trans
          (Finset.le_sup (f := Kfin) (Finset.mem_range.2 (Nat.lt_succ_of_le hkn)))
          (le_max_right _ _)
      refine (measure_mono (compl_subset_compl.2 ?_)).trans (hKfin k)
      exact Icc_subset_Icc (neg_le_neg hKB) hKB
    · have hn₀k : n₀ ≤ k := le_of_not_ge hkn
      have hgt : tailThresh n₀ <
          (νseq k : Measure ℝ) (Ioo (-(Mseq n₀ : ℝ)) (Mseq n₀ : ℝ)) :=
        hcl_tail n₀ (νseq k) (hνmem hn₀k)
      have hMB : (Mseq n₀ : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_max_left _ _
      have hsub : Ioo (-(Mseq n₀ : ℝ)) (Mseq n₀ : ℝ) ⊆ Icc (-(B : ℝ)) (B : ℝ) :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc (neg_le_neg hMB) hMB)
      have hle : tailThresh n₀ ≤ (νseq k : Measure ℝ) (Icc (-(B : ℝ)) (B : ℝ)) :=
        hgt.le.trans (measure_mono hsub)
      rw [prob_compl_eq_one_sub isClosed_Icc.measurableSet]
      have hadd : (1 : ℝ≥0∞) ≤
          (νseq k : Measure ℝ) (Icc (-(B : ℝ)) (B : ℝ)) + (1 / 2 : ℝ≥0∞) ^ (n₀ + 1) :=
        tsub_le_iff_right.1 hle
      have hcompl : 1 - (νseq k : Measure ℝ) (Icc (-(B : ℝ)) (B : ℝ)) ≤
          (1 / 2 : ℝ≥0∞) ^ (n₀ + 1) :=
        tsub_le_iff_left.2 hadd
      exact hcompl.trans hn₀.le
  have hcomp : IsCompact (closure (range νseq)) :=
    isCompact_closure_of_isTightMeasureSet htight
  have hmem_cl : ∀ᶠ k in atTop, νseq k ∈ closure (range νseq) :=
    Eventually.of_forall fun k => subset_closure (mem_range_self k)
  rcases hcomp.exists_mapClusterPt_of_frequently (Eventually.frequently hmem_cl) with
    ⟨μ₀, _, hclpt⟩
  have hμ₀_in : ∀ m : ℕ, μ₀ ∈ closure (buildA m).1 := by
    intro m
    refine isClosed_closure.mem_of_mapClusterPt hclpt ?_
    exact eventually_atTop.2 ⟨m, fun k hmk => hνmem hmk⟩
  exact ⟨μ₀, hcl_prev 0 (hμ₀_in 0), mem_iInter.2 fun m => hcl_U m (hμ₀_in m)⟩

/-- Finite atomic probability measure `∑ i, w i • δ_{y i}` on `ℝ`. -/
noncomputable def atomicProb {r : ℕ} (w : Fin r → ℝ≥0) (hw : ∑ i, w i = 1) (y : Fin r → ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨∑ i : Fin r, (w i : ℝ≥0∞) • Measure.dirac (y i), ⟨by
    simp only [Measure.coe_finsetSum, Measure.smul_apply, Finset.sum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact_mod_cast hw⟩⟩

lemma atomicProb_apply {r : ℕ} (w : Fin r → ℝ≥0) (hw : ∑ i, w i = 1) (y : Fin r → ℝ)
    {E : Set ℝ} [DecidablePred (· ∈ E)] (hE : MeasurableSet E) :
    (atomicProb w hw y : Measure ℝ) E =
      ∑ i ∈ Finset.univ.filter (fun i => y i ∈ E), (w i : ℝ≥0∞) := by
  change (∑ i : Fin r, (w i : ℝ≥0∞) • Measure.dirac (y i)) E = _
  simp only [Measure.coe_finsetSum, Measure.smul_apply, Finset.sum_apply,
    Measure.dirac_apply' _ hE, smul_eq_mul, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_filter]

lemma lintegral_atomicProb {r : ℕ} (w : Fin r → ℝ≥0) (hw : ∑ i, w i = 1) (y : Fin r → ℝ)
    (f : BoundedContinuousFunction ℝ ℝ≥0) :
    ∫⁻ z, (f z : ℝ≥0∞) ∂(atomicProb w hw y : Measure ℝ) =
      ∑ i : Fin r, (w i : ℝ≥0∞) * (f (y i) : ℝ≥0∞) := by
  change ∫⁻ z, (f z : ℝ≥0∞) ∂(∑ i : Fin r, (w i : ℝ≥0∞) • Measure.dirac (y i)) = _
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ f.continuous.measurable.coe_nnreal_ennreal,
    smul_eq_mul]

lemma continuous_atomicProb {r : ℕ} (w : Fin r → ℝ≥0) (hw : ∑ i, w i = 1) :
    Continuous (atomicProb w hw : (Fin r → ℝ) → ProbabilityMeasure ℝ) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  simp_rw [lintegral_atomicProb]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.coe_ne_top))
  exact (ENNReal.continuous_coe.comp (f.continuous.comp (continuous_apply i))).continuousAt

/-- Every nonempty open set in `ProbabilityMeasure ℝ` contains a finite atomic probability
measure, constructed by dyadic partitioning of `[-m, m)` together with its complement. -/
lemma exists_atomicProb_mem_of_isOpen {V : Set (ProbabilityMeasure ℝ)}
    (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ (r : ℕ) (w : Fin r → ℝ≥0) (hw : ∑ i, w i = 1) (y : Fin r → ℝ),
      atomicProb w hw y ∈ V := by
  rcases hVne with ⟨μ, hμV⟩
  let cellCount : ℕ → ℕ := fun m => 2 * (m + 1) * 2 ^ m
  let leftPt : ∀ m : ℕ, ℕ → ℝ := fun m j => -((m + 1 : ℕ) : ℝ) + (j : ℝ) / (2 : ℝ) ^ m
  let piece : ∀ m : ℕ, Fin (cellCount m + 1) → Set ℝ := fun m i =>
    if h : (i : ℕ) < cellCount m then
      Ico (leftPt m i) (leftPt m (i + 1))
    else
      (Ico (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ))ᶜ
  let rep : ∀ m : ℕ, Fin (cellCount m + 1) → ℝ := fun m i =>
    if (i : ℕ) < cellCount m then leftPt m i else 0
  have hleft_end : ∀ m : ℕ, leftPt m (cellCount m) = ((m + 1 : ℕ) : ℝ) := by
    intro m
    simp only [leftPt, cellCount]
    push_cast
    have h2 : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    field_simp [h2]
    ring
  have hleft_mono : ∀ m : ℕ, Monotone (leftPt m) := by
    intro m a b hab
    dsimp only [leftPt]
    have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [div_le_div_of_nonneg_right hle (show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity)]
  have hpiece_meas : ∀ (m : ℕ) (i : Fin (cellCount m + 1)), MeasurableSet (piece m i) := by
    intro m i
    dsimp only [piece]
    split_ifs
    · exact measurableSet_Ico
    · exact measurableSet_Ico.compl
  have hIco_union : ∀ (m k : ℕ),
      (⋃ j < k, Ico (leftPt m j) (leftPt m (j + 1))) = Ico (leftPt m 0) (leftPt m k) := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : (⋃ j < k + 1, Ico (leftPt m j) (leftPt m (j + 1))) =
          (⋃ j < k, Ico (leftPt m j) (leftPt m (j + 1))) ∪
            Ico (leftPt m k) (leftPt m (k + 1)) := by
        ext x
        simp only [mem_iUnion, mem_union, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro ⟨j, hj | rfl, hx⟩
          · exact Or.inl ⟨j, hj, hx⟩
          · exact Or.inr hx
        · rintro (⟨j, hj, hx⟩ | hx)
          · exact ⟨j, Or.inl hj, hx⟩
          · exact ⟨k, Or.inr rfl, hx⟩
      rw [hsplit, ih]
      exact Ico_union_Ico_eq_Ico (hleft_mono m (Nat.zero_le k))
        (hleft_mono m (Nat.le_succ k))
  have hpiece_union : ∀ m : ℕ, (⋃ i : Fin (cellCount m + 1), piece m i) = univ := by
    intro m
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x ∈ Ico (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)
    · have h0 : leftPt m 0 = -((m + 1 : ℕ) : ℝ) := by simp [leftPt]
      have hx' : x ∈ Ico (leftPt m 0) (leftPt m (cellCount m)) := by
        rwa [h0, hleft_end m]
      rw [← hIco_union m (cellCount m)] at hx'
      simp only [mem_iUnion] at hx'
      rcases hx' with ⟨j, hj, hxj⟩
      refine ⟨⟨j, Nat.lt_succ_of_lt hj⟩, ?_⟩
      simpa [piece, hj] using hxj
    · refine ⟨⟨cellCount m, Nat.lt_succ_self _⟩, ?_⟩
      simpa [piece] using hx
  have hpiece_disj : ∀ m : ℕ,
      Pairwise (Function.onFun Disjoint (piece m)) := by
    intro m i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    by_cases hi : (i : ℕ) < cellCount m <;> by_cases hj : (j : ℕ) < cellCount m
    · simp only [piece, hi, hj, ↓reduceDIte, mem_Ico] at hxi hxj
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · linarith [hleft_mono m (Nat.succ_le_of_lt hlt)]
      · linarith [hleft_mono m (Nat.succ_le_of_lt hgt)]
    · simp only [piece, hi, hj, ↓reduceDIte, mem_Ico, mem_compl_iff] at hxi hxj
      apply hxj
      refine ⟨le_trans ?_ hxi.1, lt_of_lt_of_le hxi.2 ?_⟩
      · simpa [leftPt] using hleft_mono m (Nat.zero_le (i : ℕ))
      · rw [← hleft_end m]
        exact hleft_mono m (Nat.succ_le_of_lt hi)
    · simp only [piece, hi, hj, ↓reduceDIte, mem_Ico, mem_compl_iff] at hxi hxj
      apply hxi
      refine ⟨le_trans ?_ hxj.1, lt_of_lt_of_le hxj.2 ?_⟩
      · simpa [leftPt] using hleft_mono m (Nat.zero_le (j : ℕ))
      · rw [← hleft_end m]
        exact hleft_mono m (Nat.succ_le_of_lt hj)
    · omega
  let wt : ∀ m : ℕ, Fin (cellCount m + 1) → ℝ≥0 := fun m i => μ (piece m i)
  have hwt_sum : ∀ m : ℕ, ∑ i : Fin (cellCount m + 1), wt m i = 1 := by
    intro m
    apply ENNReal.coe_injective
    rw [ENNReal.ofNNReal_finsetSum]
    have hsum : (∑ i : Fin (cellCount m + 1), (μ : Measure ℝ) (piece m i)) =
        (μ : Measure ℝ) (⋃ i, piece m i) := by
      rw [measure_iUnion (hpiece_disj m) (hpiece_meas m), tsum_fintype]
    calc ∑ i : Fin (cellCount m + 1), ((wt m i : ℝ≥0) : ℝ≥0∞)
        = ∑ i : Fin (cellCount m + 1), (μ : Measure ℝ) (piece m i) := by
          refine Finset.sum_congr rfl fun i _ =>
            ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure μ _
      _ = (μ : Measure ℝ) (⋃ i, piece m i) := hsum
      _ = 1 := by rw [hpiece_union m, measure_univ]
  let ν : ℕ → ProbabilityMeasure ℝ := fun m => atomicProb (wt m) (hwt_sum m) (rep m)
  suffices hlim : Tendsto ν atTop (𝓝 μ) by
    rcases (hlim.eventually (hV.mem_nhds hμV)).exists with ⟨m, hm⟩
    exact ⟨cellCount m + 1, wt m, hwt_sum m, rep m, hm⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := ‖f‖ + 1
  have hBpos : 0 < B := by positivity
  have htail_eps : 0 < ε / (4 * B) := by positivity
  have h1sub : (1 : ℝ≥0∞) - ENNReal.ofReal (min (1 / 2) (ε / (4 * B))) < 1 := by
    refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
    exact ne_of_gt (ENNReal.ofReal_pos.2 (lt_min (by norm_num) htail_eps))
  rcases exists_nat_measure_Ioo_gt μ h1sub with ⟨M, _, hM⟩
  have hMcompl : ((μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ))ᶜ).toReal ≤ ε / (4 * B) := by
    have hle1 : (1 : ℝ≥0∞) - ENNReal.ofReal (min (1 / 2) (ε / (4 * B))) ≤
        (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ)) := hM.le
    rw [prob_compl_eq_one_sub isOpen_Ioo.measurableSet]
    have hle2 : (1 : ℝ≥0∞) - (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ)) ≤
        ENNReal.ofReal (min (1 / 2) (ε / (4 * B))) :=
      tsub_le_iff_left.2 (tsub_le_iff_right.1 hle1)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2
    rw [ENNReal.toReal_ofReal (le_min (by norm_num) htail_eps.le)] at htr
    exact htr.trans (min_le_right _ _)
  have huc : UniformContinuousOn (fun x : ℝ => f x) (Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  rcases Metric.uniformContinuousOn_iff.1 huc (ε / 3) (by positivity) with ⟨δ, hδpos, hδ⟩
  have hpow : Tendsto (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    have hp : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div] using hp
  rcases (eventually_atTop.1 (hpow.eventually (gt_mem_nhds hδpos))) with ⟨m₁, hm₁⟩
  refine ⟨max M m₁, fun m hm => ?_⟩
  classical
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hmm₁ : m₁ ≤ m := le_trans (le_max_right _ _) hm
  have hstep_lt : (1 : ℝ) / (2 : ℝ) ^ m < δ := hm₁ m hmm₁
  have hint_f : Integrable (fun x : ℝ => f x) (μ : Measure ℝ) := f.integrable (μ := (μ : Measure ℝ))
  have hint_μ : ∫ x, f x ∂(μ : Measure ℝ) =
      ∑ i : Fin (cellCount m + 1), ∫ x in piece m i, f x ∂(μ : Measure ℝ) := by
    have h := (integral_biUnion_finset (μ := (μ : Measure ℝ)) (f := fun x => f x)
      Finset.univ (fun i _ => hpiece_meas m i)
      (fun i _ j _ hij => hpiece_disj m hij) (fun i _ => hint_f.integrableOn)).symm
    have hu : (⋃ i ∈ (Finset.univ : Finset (Fin (cellCount m + 1))), piece m i) = univ := by
      simpa using hpiece_union m
    rw [hu, Measure.restrict_univ] at h
    exact h.symm
  have hint_ν : ∫ x, f x ∂(ν m : Measure ℝ) =
      ∑ i : Fin (cellCount m + 1), ((μ : Measure ℝ) (piece m i)).toReal * f (rep m i) := by
    change ∫ x, f x ∂(∑ i : Fin (cellCount m + 1),
      (wt m i : ℝ≥0∞) • Measure.dirac (rep m i)) = _
    rw [integral_finsetSum_measure
      (fun i _ => (f.integrable (μ := Measure.dirac (rep m i))).smul_measure ENNReal.coe_ne_top)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac' (fun x => f x) (rep m i)
      f.continuous.stronglyMeasurable, ENNReal.coe_toReal, smul_eq_mul]
    congr 1
  have hwt_piece : ∀ i : Fin (cellCount m + 1),
      ∫ x in piece m i, f (rep m i) ∂(μ : Measure ℝ) =
        ((μ : Measure ℝ) (piece m i)).toReal * f (rep m i) := by
    intro i
    rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul]
  rw [Real.dist_eq, hint_ν, hint_μ, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  let good : Finset (Fin (cellCount m + 1)) :=
    Finset.univ.filter fun i => (piece m i ∩ Ioo (-(M : ℝ)) (M : ℝ)).Nonempty
  have hpiece_bound : ∀ i : Fin (cellCount m + 1),
      |((μ : Measure ℝ) (piece m i)).toReal * f (rep m i) -
        ∫ x in piece m i, f x ∂(μ : Measure ℝ)| ≤
        if i ∈ good then (ε / 3) * ((μ : Measure ℝ) (piece m i)).toReal
        else (2 * B) * ((μ : Measure ℝ) (piece m i)).toReal := by
    intro i
    rw [← hwt_piece i, ← integral_sub (integrable_const _) hint_f.integrableOn]
    have hnorm_le : |∫ x in piece m i, (f (rep m i) - f x) ∂(μ : Measure ℝ)| ≤
        ∫ x in piece m i, |f (rep m i) - f x| ∂(μ : Measure ℝ) := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := (μ : Measure ℝ).restrict (piece m i))
          (fun x => f (rep m i) - f x)
    refine hnorm_le.trans ?_
    have hdiff_int : IntegrableOn (fun x => |f (rep m i) - f x|) (piece m i) (μ : Measure ℝ) :=
      ((integrable_const (f (rep m i))).sub hint_f).norm.integrableOn
    split_ifs with hig
    · have hi_lt : (i : ℕ) < cellCount m := by
        by_contra hge
        rcases (Finset.mem_filter.1 hig).2 with ⟨z, hzp, hzM⟩
        simp only [piece, hge, ↓reduceDIte, mem_compl_iff, mem_Ico] at hzp
        apply hzp
        have hMm : (M : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
          by exact_mod_cast Nat.le_succ_of_le hmM
        exact ⟨le_of_lt (lt_of_le_of_lt (neg_le_neg hMm) hzM.1),
          lt_of_lt_of_le hzM.2 hMm⟩
      have hpt : ∀ x ∈ piece m i, |f (rep m i) - f x| ≤ ε / 3 := by
        intro x hx
        rcases (Finset.mem_filter.1 hig).2 with ⟨z, hzp, hzM⟩
        simp only [piece, hi_lt, ↓reduceDIte, mem_Ico] at hx hzp
        have hwidth : leftPt m ((i : ℕ) + 1) - leftPt m i = 1 / (2 : ℝ) ^ m := by
          simp only [leftPt]
          push_cast
          ring
        have h1le : (1 : ℝ) / (2 : ℝ) ^ m ≤ 1 :=
          div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
        have hrep_eq : rep m i = leftPt m i := if_pos hi_lt
        have hrep_in : rep m i ∈ Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) := by
          rw [hrep_eq]
          push_cast
          exact ⟨by linarith [hzM.1, hzp.2, hwidth, h1le],
            by linarith [hzM.2, hzp.1]⟩
        have hx_in : x ∈ Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) := by
          push_cast
          exact ⟨by linarith [hzM.1, hzp.2, hx.1, hwidth, h1le],
            by linarith [hzM.2, hzp.1, hx.2, hwidth, h1le]⟩
        have hdist : dist (rep m i) x < δ := by
          rw [Real.dist_eq, hrep_eq, abs_of_nonpos (by linarith [hx.1])]
          linarith [hx.2, hwidth, hstep_lt]
        exact le_of_lt (hδ (rep m i) hrep_in x hx_in hdist)
      have hle_int := setIntegral_mono_on hdiff_int (integrableOn_const (hs := measure_ne_top _ _))
        (hpiece_meas m i) hpt
      simpa [Measure.real, mul_comm] using hle_int
    · have hpt : ∀ x ∈ piece m i, |f (rep m i) - f x| ≤ 2 * B := by
        intro x _
        have h1 : |f (rep m i)| ≤ ‖f‖ := f.norm_coe_le_norm (rep m i)
        have h2 : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
        calc |f (rep m i) - f x| ≤ |f (rep m i)| + |f x| := abs_sub _ _
          _ ≤ 2 * B := by dsimp [B]; linarith
      have hle_int := setIntegral_mono_on hdiff_int (integrableOn_const (hs := measure_ne_top _ _))
        (hpiece_meas m i) hpt
      simpa [Measure.real, mul_comm] using hle_int
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hpiece_bound i) ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ good)]
  have hgood_sum : (∑ i ∈ Finset.univ.filter (fun i => i ∈ good),
      if i ∈ good then (ε / 3) * ((μ : Measure ℝ) (piece m i)).toReal
      else (2 * B) * ((μ : Measure ℝ) (piece m i)).toReal) ≤ ε / 3 := by
    calc _ = (ε / 3) * ∑ i ∈ good, ((μ : Measure ℝ) (piece m i)).toReal := by
          rw [Finset.mul_sum]
          have hfeq : Finset.univ.filter (fun i => i ∈ good) = good := by
            ext i; simp
          rw [hfeq]
          exact Finset.sum_congr rfl fun i hi => if_pos hi
      _ ≤ (ε / 3) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : ∑ i ∈ good, (μ : Measure ℝ) (piece m i) ≤ 1 := by
            rw [← measure_biUnion_finset (fun i _ j _ hij => hpiece_disj m hij)
              (fun i _ => hpiece_meas m i)]
            exact prob_le_one
          rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top hsub).trans_eq ENNReal.toReal_one
      _ = ε / 3 := mul_one _
  have hbad_sum : (∑ i ∈ Finset.univ.filter (fun i => i ∉ good),
      if i ∈ good then (ε / 3) * ((μ : Measure ℝ) (piece m i)).toReal
      else (2 * B) * ((μ : Measure ℝ) (piece m i)).toReal) ≤ ε / 2 := by
    let bad := Finset.univ.filter (fun i => i ∉ good)
    calc _ = (2 * B) * ∑ i ∈ bad, ((μ : Measure ℝ) (piece m i)).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_filter.1 hi).2
      _ ≤ (2 * B) * (ε / (4 * B)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
          have hsub : (⋃ i ∈ bad, piece m i) ⊆ (Ioo (-(M : ℝ)) (M : ℝ))ᶜ := by
            intro x hx
            rcases mem_iUnion₂.1 hx with ⟨i, hi, hxi⟩
            intro hxM
            exact (Finset.mem_filter.1 hi).2
              (Finset.mem_filter.2 ⟨Finset.mem_univ i, x, hxi, hxM⟩)
          have hle_m : ∑ i ∈ bad, (μ : Measure ℝ) (piece m i) ≤
              (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ))ᶜ := by
            rw [← measure_biUnion_finset (fun i _ j _ hij => hpiece_disj m hij)
              (fun i _ => hpiece_meas m i)]
            exact measure_mono hsub
          exact (ENNReal.toReal_mono (measure_ne_top _ _) hle_m).trans hMcompl
      _ = ε / 2 := by field_simp [ne_of_gt hBpos]; ring
  linarith

/-- Mollified bounded-density probability measure replacing each atom `δ_{y i}` with the normalized
Lebesgue measure on `Ioo (y i - δ) (y i + δ)`. -/
noncomputable def mollifiedProb {r : ℕ} (w : Fin r → ℝ≥0) (hw : ∑ i, w i = 1) (y : Fin r → ℝ)
    {δ : ℝ} (hδ : 0 < δ) : ProbabilityMeasure ℝ :=
  ⟨∑ i : Fin r, ((w i : ℝ≥0∞) / ENNReal.ofReal (2 * δ)) •
      volume.restrict (Ioo (y i - δ) (y i + δ)), ⟨by
    have hvol : ∀ i : Fin r, volume (Ioo (y i - δ) (y i + δ)) = ENNReal.ofReal (2 * δ) := by
      intro i
      rw [Real.volume_Ioo]
      congr 1
      ring
    have hne0 : ENNReal.ofReal (2 * δ) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (by linarith))
    have hnet : ENNReal.ofReal (2 * δ) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [Measure.coe_finsetSum, Measure.smul_apply, Finset.sum_apply,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol, smul_eq_mul,
      ENNReal.div_mul_cancel hne0 hnet]
    exact_mod_cast hw⟩⟩

lemma mollifiedProb_mem_testMeasures {r : ℕ} (w : Fin r → ℝ≥0) (hw : ∑ i, w i = 1)
    (y : Fin r → ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ} (hvol : volume A = 0) :
    mollifiedProb w hw y hδ ∈ testMeasures A := by
  intro x
  change (∑ i : Fin r, ((w i : ℝ≥0∞) / ENNReal.ofReal (2 * δ)) •
    volume.restrict (Ioo (y i - δ) (y i + δ))) ((fun z => z + x) '' A) = 0
  simp only [Measure.coe_finsetSum, Measure.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hzero : (volume.restrict (Ioo (y i - δ) (y i + δ))) ((fun z => z + x) '' A) = 0 :=
    nonpos_iff_eq_zero.1
      ((Measure.restrict_apply_le _ _).trans_eq (by rw [volume_translate, hvol]))
  rw [hzero, mul_zero]

lemma exists_mollifiedProb_mem_of_isOpen {V : Set (ProbabilityMeasure ℝ)}
    (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ (r : ℕ) (w : Fin r → ℝ≥0) (hw : ∑ i, w i = 1) (y : Fin r → ℝ) (δ : ℝ) (hδ : 0 < δ),
      mollifiedProb w hw y hδ ∈ V := by
  rcases exists_atomicProb_mem_of_isOpen hV hVne with ⟨r, w, hw, y, hyV⟩
  let δseq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδpos : ∀ n : ℕ, 0 < δseq n := fun n => by dsimp [δseq]; positivity
  suffices hlim : Tendsto (fun n : ℕ => mollifiedProb w hw y (hδpos n)) atTop
      (𝓝 (atomicProb w hw y)) by
    rcases (hlim.eventually (hV.mem_nhds hyV)).exists with ⟨n, hn⟩
    exact ⟨r, w, hw, y, δseq n, hδpos n, hn⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  have hlint : ∀ n : ℕ,
      ∫⁻ z, (f z : ℝ≥0∞) ∂(mollifiedProb w hw y (hδpos n) : Measure ℝ) =
        ∑ i : Fin r, ((w i : ℝ≥0∞) / ENNReal.ofReal (2 * δseq n)) *
          ∫⁻ z in Ioo (y i - δseq n) (y i + δseq n), (f z : ℝ≥0∞) ∂volume := by
    intro n
    change ∫⁻ z, (f z : ℝ≥0∞) ∂(∑ i : Fin r,
      ((w i : ℝ≥0∞) / ENNReal.ofReal (2 * δseq n)) •
        volume.restrict (Ioo (y i - δseq n) (y i + δseq n))) = _
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  simp_rw [hlint, lintegral_atomicProb]
  refine tendsto_finsetSum _ fun i _ => ?_
  have havg : Tendsto (fun n : ℕ =>
      (∫⁻ z in Ioo (y i - δseq n) (y i + δseq n), (f z : ℝ≥0∞) ∂volume) /
        ENNReal.ofReal (2 * δseq n)) atTop (𝓝 (f (y i) : ℝ≥0∞)) := by
    rw [ENNReal.tendsto_nhds ENNReal.coe_ne_top]
    intro ε hε
    rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hε with ⟨η, hη0, hηlt⟩
    have hηpos : (0 : ℝ≥0) < η := by exact_mod_cast hη0
    have hηr : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hηpos
    rcases Metric.continuousAt_iff.1 (f.continuous.continuousAt (x := y i)) (η : ℝ) hηr with
      ⟨γ, hγpos, hγ⟩
    rcases exists_nat_one_div_lt hγpos with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have hδlt : δseq n < γ := by
      refine lt_of_le_of_lt ?_ hN
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hvol : volume (Ioo (y i - δseq n) (y i + δseq n)) = ENNReal.ofReal (2 * δseq n) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have hne0 : ENNReal.ofReal (2 * δseq n) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.2 (by linarith [hδpos n]))
    have hnet : ENNReal.ofReal (2 * δseq n) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hupper : ∀ z ∈ Ioo (y i - δseq n) (y i + δseq n),
        (f z : ℝ≥0∞) ≤ (f (y i) : ℝ≥0∞) + ε := by
      intro z hz
      have hdist : dist z (y i) < γ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hfdiff : |(f z : ℝ) - (f (y i) : ℝ)| < (η : ℝ) := by
        simpa [NNReal.dist_eq] using hγ hdist
      have hle_nn : f z ≤ f (y i) + η := by
        exact_mod_cast (show (f z : ℝ) ≤ (f (y i) : ℝ) + (η : ℝ) by
          linarith [(abs_lt.1 hfdiff).2])
      exact (ENNReal.coe_le_coe.2 hle_nn).trans
        (by rw [ENNReal.coe_add]; exact add_le_add_right hηlt.le _)
    have hlower : ∀ z ∈ Ioo (y i - δseq n) (y i + δseq n),
        (f (y i) : ℝ≥0∞) - ε ≤ (f z : ℝ≥0∞) := by
      intro z hz
      have hdist : dist z (y i) < γ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hfdiff : |(f z : ℝ) - (f (y i) : ℝ)| < (η : ℝ) := by
        simpa [NNReal.dist_eq] using hγ hdist
      have hle_nn : f (y i) ≤ f z + η := by
        exact_mod_cast (show (f (y i) : ℝ) ≤ (f z : ℝ) + (η : ℝ) by
          linarith [(abs_lt.1 hfdiff).1])
      refine tsub_le_iff_right.2 ?_
      exact (ENNReal.coe_le_coe.2 hle_nn).trans
        (by rw [ENNReal.coe_add]; exact add_le_add_right hηlt.le _)
    constructor
    · have h1 : ((f (y i) : ℝ≥0∞) - ε) * ENNReal.ofReal (2 * δseq n) ≤
          ∫⁻ z in Ioo (y i - δseq n) (y i + δseq n), (f z : ℝ≥0∞) ∂volume := by
        rw [← hvol, ← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ioo hlower
      exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnet)).2 h1
    · have h2 : (∫⁻ z in Ioo (y i - δseq n) (y i + δseq n), (f z : ℝ≥0∞) ∂volume) ≤
          ((f (y i) : ℝ≥0∞) + ε) * ENNReal.ofReal (2 * δseq n) := by
        rw [← hvol, ← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ioo hupper
      exact (ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnet)).2 h2
  have heq : ∀ n : ℕ,
      ((w i : ℝ≥0∞) / ENNReal.ofReal (2 * δseq n)) *
          (∫⁻ z in Ioo (y i - δseq n) (y i + δseq n), (f z : ℝ≥0∞) ∂volume) =
        (w i : ℝ≥0∞) *
          ((∫⁻ z in Ioo (y i - δseq n) (y i + δseq n), (f z : ℝ≥0∞) ∂volume) /
            ENNReal.ofReal (2 * δseq n)) := by
    intro n
    simp only [div_eq_mul_inv]
    ac_rfl
  simp_rw [heq]
  exact ENNReal.Tendsto.const_mul havg (Or.inr ENNReal.coe_ne_top)

/-- For every Lebesgue-null subset `A ⊆ ℝ`, `testMeasures A` is dense in `ProbabilityMeasure ℝ`. -/
public theorem dense_testMeasures_of_volume_zero {A : Set ℝ} (hvol : volume A = 0) :
    Dense (testMeasures A) := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  rcases exists_mollifiedProb_mem_of_isOpen hV hVne with ⟨r, w, hw, y, δ, hδ, hmem⟩
  exact ⟨mollifiedProb w hw y hδ, hmem, mollifiedProb_mem_testMeasures w hw y hδ hvol⟩

/-- Dodos's converse on `ℝ`: every compact Lebesgue-null subset of `ℝ` is generically Haar-null. -/
lemma genHaarNull_of_isCompact_null {K : Set ℝ} (hK : IsCompact K) (hvol : volume K = 0) :
    GenHaarNull K := by
  let U : ℕ × ℕ → Set (ProbabilityMeasure ℝ) := fun p =>
    {μ | ∀ x ∈ Icc (-(p.1 : ℝ)) (p.1 : ℝ),
      (μ : Measure ℝ) ((fun y => y + x) '' K) < (1 : ℝ≥0∞) / ((p.2 : ℝ≥0∞) + 1)}
  have hpos : ∀ m : ℕ, (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) := fun m =>
    ENNReal.div_pos one_ne_zero (by simp)
  have hUopen : ∀ p : ℕ × ℕ, IsOpen (U p) := fun p =>
    isOpen_forall_translate_lt hK (p.1 : ℝ) _
  have hUdense : ∀ p : ℕ × ℕ, Dense (U p) := by
    intro p
    refine (dense_testMeasures_of_volume_zero hvol).mono fun μ hμ x _ => ?_
    rw [hμ x]
    exact hpos p.2
  have hmem : (⋂ p : ℕ × ℕ, U p) ∈ residual (ProbabilityMeasure ℝ) :=
    countable_iInter_mem.2 fun p => residual_of_dense_open (hUopen p) (hUdense p)
  refine Filter.mem_of_superset hmem fun μ hμ x => ?_
  rcases exists_nat_gt |x| with ⟨R, hR⟩
  have hxR : x ∈ Icc (-(R : ℝ)) (R : ℝ) := ⟨(abs_lt.1 hR).1.le, (abs_lt.1 hR).2.le⟩
  have hle : ∀ m : ℕ,
      (μ : Measure ℝ) ((fun y => y + x) '' K) ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro m
    simpa [one_div] using ((mem_iInter.1 hμ (R, m)) x hxR).le
  have hlim : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim hle)

/-- Every set in the sigma-ideal `E` generated by compact Lebesgue-null sets is generically
Haar-null. -/
public theorem genHaarNull_of_coveredByCompactNull {A : Set ℝ}
    (hA : CoveredByCompactNull A) : GenHaarNull A := by
  rcases hA with ⟨K, hK, hsub⟩
  exact (genHaarNull_iUnion fun n => genHaarNull_of_isCompact_null (hK n).1 (hK n).2).mono hsub

/-- Christensen's theorem (forward direction) on `ℝ`: if a Borel set `A ⊆ ℝ` admits a test measure,
then `volume A = 0`. -/
public theorem volume_eq_zero_of_testMeasures_nonempty {A : Set ℝ} (hA : MeasurableSet A)
    (hne : (testMeasures A).Nonempty) : volume A = 0 := by
  rcases hne with ⟨μ, hμ⟩
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 ∈ A} :=
    hA.preimage (measurable_fst.sub measurable_snd)
  have hzero : ∫⁻ x : ℝ, (μ : Measure ℝ) ((fun y => y + x) '' A) ∂volume = 0 := by
    have hfn : (fun x : ℝ => (μ : Measure ℝ) ((fun y => y + x) '' A)) = fun _ => 0 :=
      funext hμ
    rw [hfn, lintegral_zero]
  have htonelli : ∫⁻ x : ℝ, (μ : Measure ℝ) ((fun y => y + x) '' A) ∂volume =
      ∫⁻ y : ℝ, volume {x : ℝ | y - x ∈ A} ∂(μ : Measure ℝ) := by
    have h1 : ∀ x : ℝ, (μ : Measure ℝ) ((fun y => y + x) '' A) =
        ∫⁻ y : ℝ, Set.indicator {p : ℝ × ℝ | p.1 - p.2 ∈ A} 1 (y, x) ∂(μ : Measure ℝ) := by
      intro x
      rw [translate_eq_preimage]
      have hind : (fun y : ℝ =>
          Set.indicator {p : ℝ × ℝ | p.1 - p.2 ∈ A} (1 : ℝ × ℝ → ℝ≥0∞) (y, x)) =
          Set.indicator ((fun y : ℝ => y - x) ⁻¹' A) (1 : ℝ → ℝ≥0∞) := by
        ext y; simp only [Set.indicator]; rfl
      rw [hind, lintegral_indicator_one (hA.preimage (measurable_sub_const x))]
    simp_rw [h1]
    have haem : AEMeasurable
        (Function.uncurry fun (x y : ℝ) =>
          Set.indicator {p : ℝ × ℝ | p.1 - p.2 ∈ A} (1 : ℝ × ℝ → ℝ≥0∞) (y, x))
        (volume.prod (μ : Measure ℝ)) :=
      ((measurable_one.indicator hmeas).comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap haem]
    refine lintegral_congr fun y => ?_
    have hind : (fun x : ℝ =>
        Set.indicator {p : ℝ × ℝ | p.1 - p.2 ∈ A} (1 : ℝ × ℝ → ℝ≥0∞) (y, x)) =
        Set.indicator ((fun x : ℝ => y - x) ⁻¹' A) (1 : ℝ → ℝ≥0∞) := by
      ext x; simp only [Set.indicator]; rfl
    rw [hind, lintegral_indicator_one (hA.preimage (measurable_const_sub y))]
    rfl
  simp_rw [volume_sub_left_preimage A, lintegral_const, measure_univ, mul_one] at htonelli
  exact htonelli.symm.trans hzero

/-! ## Section 3: Suslin-Tree Pruning, Konig Convergence, and Lebesgue-Density Refinement -/

/-- Basic clopen cylinder in Baire space `ℕ → ℕ` determined by a finite prefix `s : List ℕ`. -/
def cyl (s : List ℕ) : Set (ℕ → ℕ) :=
  {α | ∀ i : Fin s.length, α i.1 = s.get i}

lemma cyl_anti {s t : List ℕ} (hst : s <+: t) : cyl t ⊆ cyl s := by
  rcases hst with ⟨u, rfl⟩
  intro α hα i
  have hlt : i.1 < (s ++ u).length := by simp; omega
  have h := hα ⟨i.1, hlt⟩
  simpa [List.get_eq_getElem, List.getElem_append_left i.2] using h

lemma exists_cyl_ext_subset_of_mem_nhds {α : ℕ → ℕ} {U : Set (ℕ → ℕ)} (hU : U ∈ 𝓝 α)
    (s : List ℕ) (hαs : α ∈ cyl s) :
    ∃ t : List ℕ, s <+: t ∧ s.length < t.length ∧ α ∈ cyl t ∧ cyl t ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨I, p, hp, hsub⟩
  let L : ℕ := max (s.length + 1) (I.sup id + 1)
  let t : List ℕ := List.ofFn (fun i : Fin L => α i.1)
  have hlen : t.length = L := List.length_ofFn
  have hpref : s <+: t := by
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp [t, L]; omega
    · have hi : i < s.length := h1
      have h := hαs ⟨i, hi⟩
      simp only [List.get_eq_getElem] at h
      simp [t, h]
  have hαt : α ∈ cyl t := by
    intro i
    simp [t]
  refine ⟨t, hpref, by omega, hαt, fun β hβ => hsub fun k hk => ?_⟩
  have hkL : k < t.length := by
    rw [hlen]
    exact lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_trans (Nat.succ_le_succ (Finset.le_sup (f := id) hk)) (le_max_right _ _))
  have hβk : β k = α k := by
    have h := hβ ⟨k, hkL⟩
    simpa [t] using h
  rw [hβk]
  exact mem_of_mem_nhds (hp k)

/-- Open domain in `ℕ → ℕ` mapping into `(-R, R)`. -/
def baseOpen (φ : (ℕ → ℕ) → ℝ) (R : ℕ) : Set (ℕ → ℕ) :=
  φ ⁻¹' Ioo (-(R : ℝ)) (R : ℝ)

/-- Hereditarily `E`-non-negligible locus in `baseOpen φ R`. -/
def pruned (φ : (ℕ → ℕ) → ℝ) (R : ℕ) : Set (ℕ → ℕ) :=
  baseOpen φ R \
    ⋃ s ∈ {s : List ℕ | CoveredByCompactNull (φ '' (baseOpen φ R ∩ cyl s))}, cyl s

/-- Tree node subset in Baire space. -/
def nodeSet (φ : (ℕ → ℕ) → ℝ) (R : ℕ) (s : List ℕ) : Set (ℕ → ℕ) :=
  pruned φ R ∩ cyl s

/-- Compact closure of a tree node's image in `[-R, R]`. -/
def nodeCompact (φ : (ℕ → ℕ) → ℝ) (R : ℕ) (s : List ℕ) : Set ℝ :=
  closure (φ '' nodeSet φ R s)

/-- Finite union of node compacta for a finite tree slice `T`. -/
def sliceCompact (φ : (ℕ → ℕ) → ℝ) (R : ℕ) (T : Finset (List ℕ)) : Set ℝ :=
  ⋃ s ∈ T, nodeCompact φ R s

lemma nodeCompact_subset_Icc (φ : (ℕ → ℕ) → ℝ) (R : ℕ) (s : List ℕ) :
    nodeCompact φ R s ⊆ Icc (-(R : ℝ)) (R : ℝ) := by
  refine closure_minimal ?_ isClosed_Icc
  rintro _ ⟨α, ⟨⟨hα, _⟩, _⟩, rfl⟩
  exact Ioo_subset_Icc_self hα

lemma isCompact_nodeCompact (φ : (ℕ → ℕ) → ℝ) (R : ℕ) (s : List ℕ) :
    IsCompact (nodeCompact φ R s) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (nodeCompact_subset_Icc φ R s)

lemma isCompact_sliceCompact (φ : (ℕ → ℕ) → ℝ) (R : ℕ) (T : Finset (List ℕ)) :
    IsCompact (sliceCompact φ R T) :=
  T.isCompact_biUnion fun s _ => isCompact_nodeCompact φ R s

lemma nodeCompact_anti (φ : (ℕ → ℕ) → ℝ) (R : ℕ) {s t : List ℕ} (hst : s <+: t) :
    nodeCompact φ R t ⊆ nodeCompact φ R s :=
  closure_mono (image_mono (inter_subset_inter_right _ (cyl_anti hst)))

lemma covered_image_baseOpen_diff_pruned (φ : (ℕ → ℕ) → ℝ) (R : ℕ) :
    CoveredByCompactNull (φ '' (baseOpen φ R \ pruned φ R)) := by
  let bad : Set (List ℕ) :=
    {s : List ℕ | CoveredByCompactNull (φ '' (baseOpen φ R ∩ cyl s))}
  have hcov : CoveredByCompactNull (⋃ s ∈ bad, φ '' (baseOpen φ R ∩ cyl s)) :=
    coveredByCompactNull_biUnion_countable fun s hs => hs
  refine hcov.mono ?_
  rintro _ ⟨α, ⟨hαbase, hαnot⟩, rfl⟩
  have hαu : α ∈ ⋃ s ∈ bad, cyl s := by
    by_contra hnu
    exact hαnot ⟨hαbase, hnu⟩
  rcases mem_iUnion₂.1 hαu with ⟨s, hs, hαs⟩
  exact mem_iUnion₂.2 ⟨s, hs, ⟨α, ⟨hαbase, hαs⟩, rfl⟩⟩

lemma not_covered_nodeSet (φ : (ℕ → ℕ) → ℝ) (R : ℕ) {s : List ℕ}
    (hne : (nodeSet φ R s).Nonempty) :
    ¬ CoveredByCompactNull (φ '' nodeSet φ R s) := by
  rcases hne with ⟨α, ⟨_, hαnot⟩, hαs⟩
  intro hcov
  have hsbad : CoveredByCompactNull (φ '' (baseOpen φ R ∩ cyl s)) := by
    have hu : CoveredByCompactNull
        (φ '' nodeSet φ R s ∪ φ '' (baseOpen φ R \ pruned φ R)) := by
      let pairSet : ℕ → Set ℝ := fun b =>
        if b = 0 then φ '' nodeSet φ R s else φ '' (baseOpen φ R \ pruned φ R)
      have h2 : CoveredByCompactNull (⋃ b : ℕ, pairSet b) := by
        refine coveredByCompactNull_iUnion fun b => ?_
        dsimp only [pairSet]
        split_ifs
        · exact hcov
        · exact covered_image_baseOpen_diff_pruned φ R
      refine h2.mono ?_
      rintro y (hy | hy)
      · exact mem_iUnion.2 ⟨0, by simpa [pairSet] using hy⟩
      · exact mem_iUnion.2 ⟨1, by simpa [pairSet] using hy⟩
    refine hu.mono ?_
    rintro _ ⟨β, ⟨hβbase, hβs⟩, rfl⟩
    by_cases hβp : β ∈ pruned φ R
    · exact Or.inl ⟨β, ⟨hβp, hβs⟩, rfl⟩
    · exact Or.inr ⟨β, ⟨hβbase, hβp⟩, rfl⟩
  exact hαnot (mem_iUnion₂.2 ⟨s, hsbad, hαs⟩)

lemma volume_nodeCompact_pos (φ : (ℕ → ℕ) → ℝ) (R : ℕ) {s : List ℕ}
    (hne : (nodeSet φ R s).Nonempty) :
    0 < volume (nodeCompact φ R s) := by
  rw [pos_iff_ne_zero]
  intro hvol
  apply not_covered_nodeSet φ R hne
  exact (coveredByCompactNull_of_isCompact (isCompact_nodeCompact φ R s) hvol).mono subset_closure

lemma exists_root_node {φ : (ℕ → ℕ) → ℝ} (hφ : Continuous φ) (R : ℕ)
    (hnot : ¬ CoveredByCompactNull (range φ ∩ Ioo (-(R : ℝ)) (R : ℝ))) :
    ∃ s₀ : List ℕ, (nodeSet φ R s₀).Nonempty := by
  have hpr : (pruned φ R).Nonempty := by
    by_contra hempty
    have hpeq : pruned φ R = ∅ := not_nonempty_iff_eq_empty.1 hempty
    apply hnot
    refine (covered_image_baseOpen_diff_pruned φ R).mono ?_
    rintro _ ⟨⟨α, rfl⟩, hα⟩
    exact ⟨α, ⟨hα, by simp [hpeq]⟩, rfl⟩
  rcases hpr with ⟨α, hα⟩
  have hnhds : baseOpen φ R ∈ 𝓝 α := (isOpen_Ioo.preimage hφ).mem_nhds hα.1
  rcases exists_cyl_ext_subset_of_mem_nhds hnhds [] (by intro i; exact Fin.elim0 i) with
    ⟨s₀, _, _, hαs₀, _⟩
  exact ⟨s₀, ⟨α, hα, hαs₀⟩⟩

/-- Given `z ∈ nodeCompact φ R s` (with `nodeSet φ R s` nonempty), any tolerance `ε > 0`, and any
diameter scale `δ > 0`, there is a strict extension `t` of `s` with nonempty `nodeSet φ R t`,
`Metric.diam (nodeCompact φ R t) ≤ δ`, and a Lebesgue density-1 point `z' ∈ nodeCompact φ R t`
within distance `ε` of `z`. -/
lemma exists_child_density_point {φ : (ℕ → ℕ) → ℝ} (hφ : Continuous φ) (R : ℕ)
    {s : List ℕ} (z : ℝ) (hz : z ∈ nodeCompact φ R s) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (t : List ℕ) (z' : ℝ),
      s <+: t ∧ s.length < t.length ∧ (nodeSet φ R t).Nonempty ∧
      Metric.diam (nodeCompact φ R t) ≤ δ ∧
      z' ∈ nodeCompact φ R t ∧ |z' - z| < ε ∧
      Tendsto (fun r => volume (nodeCompact φ R t ∩ Metric.closedBall z' r) /
        volume (Metric.closedBall z' r)) (𝓝[>] 0) (𝓝 1) := by
  rcases Metric.mem_closure_iff.1 hz ε hε with ⟨_, ⟨α, hα, rfl⟩, hyz⟩
  let η : ℝ := min (δ / 2) ((ε - dist z (φ α)) / 2)
  have hηpos : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.2 hyz))
  have hnhds : φ ⁻¹' Metric.ball (φ α) η ∈ 𝓝 α :=
    (Metric.isOpen_ball.preimage hφ).mem_nhds (Metric.mem_ball_self hηpos)
  rcases exists_cyl_ext_subset_of_mem_nhds hnhds s hα.2 with ⟨t, hst, hlen, hαt, hsub⟩
  have ht_ne : (nodeSet φ R t).Nonempty := ⟨α, hα.1, hαt⟩
  have hKt_sub : nodeCompact φ R t ⊆ Metric.closedBall (φ α) η := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨β, ⟨_, hβt⟩, rfl⟩
    exact Metric.ball_subset_closedBall (hsub hβt)
  have hdiam : Metric.diam (nodeCompact φ R t) ≤ δ := by
    refine (Metric.diam_mono hKt_sub Metric.isBounded_closedBall).trans ?_
    refine (Metric.diam_closedBall hηpos.le).trans ?_
    have hle : η ≤ δ / 2 := min_le_left _ _
    linarith
  have hKt_ball : nodeCompact φ R t ⊆ Metric.ball z ε := by
    intro w hw
    have hw1 : dist w (φ α) ≤ η := Metric.mem_closedBall.1 (hKt_sub hw)
    have hle : η ≤ (ε - dist z (φ α)) / 2 := min_le_right _ _
    have hsym : dist (φ α) z = dist z (φ α) := dist_comm _ _
    calc dist w z ≤ dist w (φ α) + dist (φ α) z := dist_triangle w (φ α) z
      _ < ε := by linarith [hηpos, hsym]
  have hvol_pos : 0 < volume (nodeCompact φ R t) := volume_nodeCompact_pos φ R ht_ne
  have hae := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) (nodeCompact φ R t)
  have hrest_ne : (volume.restrict (nodeCompact φ R t)) univ ≠ 0 := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ne_of_gt hvol_pos
  have hex : ∃ z' ∈ nodeCompact φ R t,
      Tendsto (fun r => volume (nodeCompact φ R t ∩ Metric.closedBall z' r) /
        volume (Metric.closedBall z' r)) (𝓝[>] 0) (𝓝 1) := by
    have hae' : ∀ᵐ z' ∂volume.restrict (nodeCompact φ R t),
        z' ∈ nodeCompact φ R t ∧
        Tendsto (fun r => volume (nodeCompact φ R t ∩ Metric.closedBall z' r) /
          volume (Metric.closedBall z' r)) (𝓝[>] 0) (𝓝 1) := by
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet, hae] with z' hz' hlim
      exact ⟨hz', hlim⟩
    by_contra hall
    have h0 := ae_iff.1 hae'
    have huniv : {z' | ¬(z' ∈ nodeCompact φ R t ∧
        Tendsto (fun r => volume (nodeCompact φ R t ∩ Metric.closedBall z' r) /
          volume (Metric.closedBall z' r)) (𝓝[>] 0) (𝓝 1))} = univ :=
      eq_univ_of_forall fun z' ⟨hz'1, hz'2⟩ => hall ⟨z', hz'1, hz'2⟩
    rw [huniv] at h0
    exact hrest_ne h0
  rcases hex with ⟨z', hz'K, hdens⟩
  have hz'dist : |z' - z| < ε := by
    simpa [Real.dist_eq] using Metric.mem_ball.1 (hKt_ball hz'K)
  exact ⟨t, z', hst, hlen, ht_ne, hdiam, hz'K, hz'dist, hdens⟩

/-- A strict prefix-extension relation between finite tree slices. -/
def StrictExtSlice (T T' : Finset (List ℕ)) : Prop :=
  ∀ t ∈ T', ∃ s ∈ T, s <+: t ∧ s.length < t.length

/-- Finite-branching Konig's lemma for sequences of nonempty finite `List ℕ` slices connected by
strict prefix extensions. -/
lemma konig_prefix_chain (F : ℕ → Finset (List ℕ)) (hne : ∀ k, (F k).Nonempty)
    (hext : ∀ k, StrictExtSlice (F k) (F (k + 1))) :
    ∃ u : ℕ → List ℕ, (∀ k, u k ∈ F k) ∧
      ∀ k, u k <+: u (k + 1) ∧ (u k).length < (u (k + 1)).length := by
  let Node (k : ℕ) : Type := {s : List ℕ // s ∈ F k}
  have hpar : ∀ (k : ℕ) (t : Node (k + 1)),
      ∃ s : Node k, s.1 <+: t.1 ∧ s.1.length < t.1.length := by
    intro k t
    rcases hext k t.1 t.2 with ⟨s, hs, hst, hlen⟩
    exact ⟨⟨s, hs⟩, hst, hlen⟩
  choose par hpar_spec using hpar
  let ancD : ∀ (k d : ℕ), Node (k + d) → Node k := fun k d =>
    Nat.rec (motive := fun d => Node (k + d) → Node k)
      (fun x => x)
      (fun d ih x => ih (par (k + d) x)) d
  let castNode : ∀ {a b : ℕ}, a = b → Node a → Node b
    | _, _, rfl, x => x
  let pick : ∀ m : ℕ, Node m := fun m => ⟨Classical.choose (hne m), Classical.choose_spec (hne m)⟩
  let ancPick (k d : ℕ) : Node k := ancD k d (pick (k + d))
  have hsub : ∀ {a b : ℕ} (h : a = b) (x : Node (a + 1)),
      castNode h (par a x) = par b (castNode (congr_arg (· + 1) h) x) := by
    rintro a _ rfl x; rfl
  have hstepD : ∀ (k j : ℕ) (x : Node (k + 1 + j)),
      par k (ancD (k + 1) j x) =
        ancD k (j + 1) (castNode (show k + 1 + j = k + (j + 1) by omega) x) := by
    intro k j
    induction j with
    | zero => intro x; rfl
    | succ j ihj =>
      intro x
      have h1 : par k (ancD (k + 1) (j + 1) x) =
          par k (ancD (k + 1) j (par (k + 1 + j) x)) := rfl
      have h2 : ancD k (j + 2) (castNode (show k + 1 + (j + 1) = k + (j + 2) by omega) x) =
          ancD k (j + 1) (par (k + (j + 1))
            (castNode (show k + 1 + (j + 1) = k + (j + 1) + 1 by omega) x)) := rfl
      rw [h1, ihj, h2]
      exact congr_arg (ancD k (j + 1)) (hsub (show k + 1 + j = k + (j + 1) by omega) x)
  have hanc_succ : ∀ (k d : ℕ), par k (ancPick (k + 1) d) = ancPick k (d + 1) := by
    intro k d
    have h := hstepD k d (pick (k + 1 + d))
    have hpk : ∀ {a b : ℕ} (e : a = b), castNode e (pick a) = pick b := by
      intro a b e
      subst e
      rfl
    simpa [ancPick, hpk (show k + 1 + d = k + (d + 1) by omega)] using h
  let infAt (k : ℕ) (s : Node k) : Prop := Set.Infinite {d : ℕ | ancPick k d = s}
  have hroot : ∃ s₀ : Node 0, infAt 0 s₀ := by
    let _ : Finite (Node 0) := Finset.finite_toSet (F 0)
    rcases Finite.exists_infinite_fiber (ancPick 0) with ⟨s₀, hs₀⟩
    exact ⟨s₀, Set.infinite_coe_iff.1 hs₀⟩
  have hstep : ∀ (k : ℕ) (s : Node k), infAt k s →
      ∃ t : Node (k + 1), par k t = s ∧ infAt (k + 1) t := by
    intro k s hinf
    let S₁ : Set ℕ := {d : ℕ | ancPick k (d + 1) = s}
    have hS₁_inf : S₁.Infinite := by
      intro hfin
      have hsubS : {d : ℕ | ancPick k d = s} ⊆ insert 0 ((· + 1) '' S₁) := by
        intro d hd
        cases d with
        | zero => exact Or.inl rfl
        | succ d => exact Or.inr ⟨d, hd, rfl⟩
      exact hinf (((hfin.image (· + 1)).insert 0).subset hsubS)
    let _ : Infinite S₁ := hS₁_inf.to_subtype
    let _ : Finite (Node (k + 1)) := Finset.finite_toSet (F (k + 1))
    rcases Finite.exists_infinite_fiber (fun d : S₁ => ancPick (k + 1) d.1) with ⟨t, htinf⟩
    have htinf' : {d : S₁ | ancPick (k + 1) d.1 = t}.Infinite := Set.infinite_coe_iff.1 htinf
    rcases htinf'.nonempty with ⟨d₀, hd₀⟩
    have hpt : par k t = s := by
      change ancPick (k + 1) d₀.1 = t at hd₀
      rw [← hd₀, hanc_succ k d₀.1]
      exact d₀.2
    have ht_inf : infAt (k + 1) t := by
      have himg : ((Subtype.val : S₁ → ℕ) '' {d : S₁ | ancPick (k + 1) d.1 = t}).Infinite :=
        htinf'.image (fun _ _ _ _ h => Subtype.ext h)
      refine himg.mono ?_
      rintro _ ⟨d, hd, rfl⟩
      exact hd
    exact ⟨t, hpt, ht_inf⟩
  rcases hroot with ⟨s₀, hs₀⟩
  let chain : (k : ℕ) → {s : Node k // infAt k s} :=
    Nat.rec ⟨s₀, hs₀⟩ fun k prev =>
      let hex := hstep k prev.1 prev.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  refine ⟨fun k => (chain k).1.1, fun k => (chain k).1.2, fun k => ?_⟩
  have hspec := Classical.choose_spec (hstep k (chain k).1 (chain k).2)
  have hpeq : par k (chain (k + 1)).1 = (chain k).1 := hspec.1
  have hp := hpar_spec k (chain (k + 1)).1
  rwa [hpeq] at hp

/-- Intersection of slice compacta along a strict-extension chain with vanishing node diameters
lands inside `range φ`. -/
lemma iInter_sliceCompact_subset_range {φ : (ℕ → ℕ) → ℝ} (hφ : Continuous φ) (R : ℕ)
    (T : ℕ → Finset (List ℕ))
    (hne : ∀ k, ∀ s ∈ T k, (nodeSet φ R s).Nonempty)
    (hext : ∀ k, StrictExtSlice (T k) (T (k + 1)))
    (hdiam : ∀ k, ∀ t ∈ T (k + 1), Metric.diam (nodeCompact φ R t) ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    (⋂ k : ℕ, sliceCompact φ R (T k)) ⊆ range φ := by
  classical
  intro y hy
  let F : ℕ → Finset (List ℕ) := fun k => (T k).filter fun s => y ∈ nodeCompact φ R s
  have hFne : ∀ k, (F k).Nonempty := by
    intro k
    have hyk : y ∈ sliceCompact φ R (T k) := mem_iInter.1 hy k
    rcases mem_iUnion₂.1 hyk with ⟨s, hs, hys⟩
    exact ⟨s, Finset.mem_filter.2 ⟨hs, hys⟩⟩
  have hFext : ∀ k, StrictExtSlice (F k) (F (k + 1)) := by
    intro k t ht
    rcases Finset.mem_filter.1 ht with ⟨htT, hyt⟩
    rcases hext k t htT with ⟨s, hsT, hst, hlen⟩
    exact ⟨s, Finset.mem_filter.2 ⟨hsT, nodeCompact_anti φ R hst hyt⟩, hst, hlen⟩
  rcases konig_prefix_chain F hFne hFext with ⟨u, huF, huext⟩
  have hulen : ∀ k : ℕ, k ≤ (u k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := (huext k).2; omega
  have hupref : ∀ {a b : ℕ}, a ≤ b → u a <+: u b := by
    intro a b hab
    induction hab with
    | refl => exact List.prefix_refl _
    | @step j _ ih => exact ih.trans (huext j).1
  let α : ℕ → ℕ := fun n => (u (n + 1)).get ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hulen (n + 1))⟩
  have hα_cyl : ∀ k : ℕ, α ∈ cyl (u k) := by
    intro k i
    dsimp [α]
    have hlt1 : i.1 < (u (i.1 + 1)).length :=
      lt_of_lt_of_le (Nat.lt_succ_self i.1) (hulen (i.1 + 1))
    let m : ℕ := max k (i.1 + 1)
    have hp1 : u (i.1 + 1) <+: u m := hupref (le_max_right _ _)
    have hp2 : u k <+: u m := hupref (le_max_left _ _)
    change (u (i.1 + 1))[i.1] = (u k)[i.1]
    rw [List.IsPrefix.getElem hp1 hlt1, List.IsPrefix.getElem hp2 i.2]
  choose β hβ using fun k : ℕ => hne (k + 1) (u (k + 1)) (Finset.mem_filter.1 (huF (k + 1))).1
  have hβ_lim : Tendsto β atTop (𝓝 α) := by
    rw [tendsto_pi_nhds]
    intro n
    refine tendsto_atTop_of_eventually_const (i₀ := n) fun k hnk => ?_
    have hnlen : n < (u (k + 1)).length :=
      lt_of_lt_of_le (Nat.lt_succ_of_le hnk) (hulen (k + 1))
    have h1 := (hβ k).2 ⟨n, hnlen⟩
    have h2 := hα_cyl (k + 1) ⟨n, hnlen⟩
    exact h1.trans h2.symm
  have hφ_lim : Tendsto (fun k => φ (β k)) atTop (𝓝 (φ α)) := hφ.continuousAt.tendsto.comp hβ_lim
  have hφ_y : Tendsto (fun k => φ (β k)) atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    rcases (eventually_atTop.1 (hpow.eventually (gt_mem_nhds hε))) with ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    have hβin : φ (β k) ∈ nodeCompact φ R (u (k + 1)) :=
      subset_closure ⟨β k, hβ k, rfl⟩
    have hyin : y ∈ nodeCompact φ R (u (k + 1)) :=
      (Finset.mem_filter.1 (huF (k + 1))).2
    have hbd : Bornology.IsBounded (nodeCompact φ R (u (k + 1))) :=
      (isCompact_nodeCompact φ R (u (k + 1))).isBounded
    have hd : dist (φ (β k)) y ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      (Metric.dist_le_diam_of_mem hbd hβin hyin).trans
        (hdiam k (u (k + 1)) (Finset.mem_filter.1 (huF (k + 1))).1)
    exact lt_of_le_of_lt hd (hK k hk)
  exact ⟨α, tendsto_nhds_unique hφ_lim hφ_y⟩

lemma limsup_thickening_subset_iInter (H : ℕ → Set ℝ) (hclosed : ∀ k, IsClosed (H k))
    (hanti : Antitone H) :
    (⋂ n : ℕ, ⋃ k ≥ n, Metric.thickening ((1 / 2 : ℝ) ^ (k + 1)) (H (k + 1))) ⊆ ⋂ m : ℕ, H m := by
  intro y hy
  refine mem_iInter.2 fun m => ?_
  rw [← (hclosed m).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  rcases (eventually_atTop.1 (hpow.eventually (gt_mem_nhds hε))) with ⟨K, hK⟩
  let n : ℕ := max m K
  have hyn : y ∈ ⋃ k ≥ n, Metric.thickening ((1 / 2 : ℝ) ^ (k + 1)) (H (k + 1)) :=
    mem_iInter.1 hy n
  rcases mem_iUnion₂.1 hyn with ⟨k, hnk, hyk⟩
  rcases Metric.mem_thickening_iff.1 hyk with ⟨z, hz, hyz⟩
  have hmk : m ≤ k + 1 := Nat.le_succ_of_le (le_trans (le_max_left _ _) hnk)
  have hKk : K ≤ k := le_trans (le_max_right _ _) hnk
  exact ⟨z, hanti hmk hz, lt_trans hyz (hK k hKk)⟩

/-! ## Section 4: Category Argument in `ProbabilityMeasure ℝ` and Meagerness Theorem -/

/-- Integral average invariant: `(1 / (b - a)) ∫_{x ∈ (a, b)} μ(H + x) dx > c`. -/
def AvgGt (H : Set ℝ) (a b c : ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  ENNReal.ofReal (c * (b - a)) <
    ∫⁻ x in Ioo a b, (μ : Measure ℝ) ((fun y => y + x) '' H) ∂volume

lemma lintegral_translate_Ioo {H : Set ℝ} (hH : MeasurableSet H) (a b : ℝ)
    (μ : ProbabilityMeasure ℝ) :
    ∫⁻ x in Ioo a b, (μ : Measure ℝ) ((fun y => y + x) '' H) ∂volume =
      ∫⁻ y : ℝ, volume (Ioo (y - b) (y - a) ∩ H) ∂(μ : Measure ℝ) := by
  let E : Set (ℝ × ℝ) := {p | p.1 - p.2 ∈ H}
  have hE : MeasurableSet E := hH.preimage (measurable_fst.sub measurable_snd)
  have h1 : ∀ x : ℝ, (μ : Measure ℝ) ((fun y => y + x) '' H) =
      ∫⁻ y : ℝ, Set.indicator E 1 (y, x) ∂(μ : Measure ℝ) := by
    intro x
    rw [translate_eq_preimage]
    have hind : (fun y : ℝ => Set.indicator E (1 : ℝ × ℝ → ℝ≥0∞) (y, x)) =
        Set.indicator ((fun y : ℝ => y - x) ⁻¹' H) (1 : ℝ → ℝ≥0∞) := by
      ext y; simp only [Set.indicator]; rfl
    rw [hind, lintegral_indicator_one (hH.preimage (measurable_sub_const x))]
  simp_rw [h1]
  have haem : AEMeasurable
      (Function.uncurry fun (x y : ℝ) =>
        Set.indicator E (1 : ℝ × ℝ → ℝ≥0∞) (y, x))
      ((volume.restrict (Ioo a b)).prod (μ : Measure ℝ)) :=
    ((measurable_one.indicator hE).comp measurable_swap).aemeasurable
  rw [lintegral_lintegral_swap haem]
  have hind : ∀ y : ℝ,
      (fun x : ℝ => Set.indicator E (1 : ℝ × ℝ → ℝ≥0∞) (y, x)) =
        Set.indicator ((fun x : ℝ => y - x) ⁻¹' H) (1 : ℝ → ℝ≥0∞) := by
    intro y; ext x; simp only [Set.indicator]; rfl
  refine lintegral_congr fun y => ?_
  rw [hind y, lintegral_indicator_one (hH.preimage (measurable_const_sub y)),
    Measure.restrict_apply (hH.preimage (measurable_const_sub y))]
  have hpre : ((fun x : ℝ => y - x) ⁻¹' H) ∩ Ioo a b =
      {x : ℝ | y - x ∈ Ioo (y - b) (y - a) ∩ H} := by
    ext x
    constructor
    · rintro ⟨hxH, hax, hxb⟩
      exact ⟨⟨by linarith, by linarith⟩, hxH⟩
    · rintro ⟨⟨h1, h2⟩, hxH⟩
      exact ⟨hxH, by linarith, by linarith⟩
  rw [hpre, volume_sub_left_preimage]

/-- Initial cell inside any nonempty open set `O ⊆ ProbabilityMeasure ℝ`. -/
lemma exists_init_cell (φ : (ℕ → ℕ) → ℝ) (R : ℕ) {s₀ : List ℕ}
    (hs₀ : (nodeSet φ R s₀).Nonempty) {O : Set (ProbabilityMeasure ℝ)}
    (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ (U : Set (ProbabilityMeasure ℝ)) (a b c₀ : ℝ),
      IsOpen U ∧ U.Nonempty ∧ U ⊆ O ∧ a < b ∧ 0 < c₀ ∧
      ∀ μ ∈ U, AvgGt (sliceCompact φ R {s₀}) a b (c₀ * (1 + (1 / 2 : ℝ) ^ (0 : ℕ))) μ := by
  rcases hOne with ⟨μ₀, hμ₀⟩
  rcases exists_nat_measure_Ioo_gt μ₀ (show (1 / 2 : ℝ≥0∞) < 1 by norm_num) with ⟨M, hM1, hM⟩
  let U : Set (ProbabilityMeasure ℝ) :=
    O ∩ {μ | (1 / 2 : ℝ≥0∞) < (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ))}
  have hUopen : IsOpen U := hO.inter (isOpen_measure_open_gt isOpen_Ioo _)
  have hUne : U.Nonempty := ⟨μ₀, hμ₀, hM⟩
  let L : ℝ := (M : ℝ) + (R : ℝ) + 1
  have hLpos : 0 < L := by positivity
  let a : ℝ := -L
  let b : ℝ := L
  have hab : a < b := by dsimp [a, b]; linarith
  let H₀ : Set ℝ := sliceCompact φ R {s₀}
  have hH₀_eq : H₀ = nodeCompact φ R s₀ := by simp [H₀, sliceCompact]
  have hvol_pos : 0 < volume H₀ := hH₀_eq ▸ volume_nodeCompact_pos φ R hs₀
  have hH₀_sub : H₀ ⊆ Icc (-(R : ℝ)) (R : ℝ) := hH₀_eq ▸ nodeCompact_subset_Icc φ R s₀
  have hvol_fin : volume H₀ ≠ ⊤ :=
    ne_of_lt ((measure_mono hH₀_sub).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  let v : ℝ := (volume H₀).toReal
  have hvpos : 0 < v := ENNReal.toReal_pos (ne_of_gt hvol_pos) hvol_fin
  let c₀ : ℝ := v / (4 * (b - a))
  have hba_pos : 0 < b - a := sub_pos.2 hab
  have hc₀pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨U, a, b, c₀, hUopen, hUne, inter_subset_left, hab, hc₀pos, fun μ hμ => ?_⟩
  rw [AvgGt, lintegral_translate_Ioo (isCompact_sliceCompact φ R {s₀}).isClosed.measurableSet]
  have hcontain : ∀ y ∈ Ioo (-(M : ℝ)) (M : ℝ), H₀ ⊆ Ioo (y - b) (y - a) := by
    intro y hy h hh
    have hhR := hH₀_sub hh
    refine ⟨?_, ?_⟩ <;> dsimp [a, b, L] <;> linarith [hy.1, hy.2, hhR.1, hhR.2]
  have hge : (∫⁻ y : ℝ, volume (Ioo (y - b) (y - a) ∩ H₀) ∂(μ : Measure ℝ)) ≥
      volume H₀ * (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ)) := by
    calc volume H₀ * (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ))
        = ∫⁻ _ in Ioo (-(M : ℝ)) (M : ℝ), volume H₀ ∂(μ : Measure ℝ) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in Ioo (-(M : ℝ)) (M : ℝ), volume (Ioo (y - b) (y - a) ∩ H₀) ∂(μ : Measure ℝ) := by
          refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
          rw [inter_eq_right.2 (hcontain y hy)]
      _ ≤ ∫⁻ y : ℝ, volume (Ioo (y - b) (y - a) ∩ H₀) ∂(μ : Measure ℝ) :=
          setLIntegral_le_lintegral _ _
  have hhalf_enn : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    simp [one_div]
  have hstrict : volume H₀ * (1 / 2 : ℝ≥0∞) <
      volume H₀ * (μ : Measure ℝ) (Ioo (-(M : ℝ)) (M : ℝ)) :=
    (ENNReal.mul_lt_mul_iff_right (ne_of_gt hvol_pos) hvol_fin).2 hμ.2
  have hlhs : ENNReal.ofReal (c₀ * (1 + (1 / 2 : ℝ) ^ (0 : ℕ)) * (b - a)) =
      volume H₀ * (1 / 2 : ℝ≥0∞) := by
    have hcalc : c₀ * (1 + (1 / 2 : ℝ) ^ (0 : ℕ)) * (b - a) = v * (1 / 2) := by
      dsimp [c₀]
      field_simp [ne_of_gt hba_pos]
      ring
    rw [hcalc, ENNReal.ofReal_mul hvpos.le, ENNReal.ofReal_toReal hvol_fin, hhalf_enn]
  rw [hlhs]
  exact lt_of_lt_of_le hstrict hge

/-- Inductive one-step refinement of a cell along the pruned Suslin tree using density of finite
atomic measures, Lebesgue's density theorem, Portmanteau openness, and Tonelli's theorem. -/
lemma exists_next_cell {φ : (ℕ → ℕ) → ℝ} (hφ : Continuous φ) (R : ℕ)
    (k : ℕ) {c₀ a b : ℝ} (hc₀ : 0 < c₀) (_hab : a < b)
    {T : Finset (List ℕ)} (_hTnodes : ∀ s ∈ T, (nodeSet φ R s).Nonempty)
    {V : Set (ProbabilityMeasure ℝ)} (hV : IsOpen V) (hVne : V.Nonempty)
    (havg : ∀ μ ∈ V, AvgGt (sliceCompact φ R T) a b (c₀ * (1 + (1 / 2 : ℝ) ^ k)) μ) :
    ∃ (U' : Set (ProbabilityMeasure ℝ)) (a' b' : ℝ) (T' : Finset (List ℕ)),
      IsOpen U' ∧ U'.Nonempty ∧ U' ⊆ V ∧
      a' < b' ∧ Icc a' b' ⊆ Icc a b ∧
      (∀ t ∈ T', (nodeSet φ R t).Nonempty) ∧
      StrictExtSlice T T' ∧
      (∀ t ∈ T', Metric.diam (nodeCompact φ R t) ≤ (1 / 2 : ℝ) ^ (k + 1)) ∧
      (∀ μ ∈ U', ∀ x ∈ Icc a' b', ENNReal.ofReal c₀ ≤
        (μ : Measure ℝ) ((fun y => y + x) ''
          Metric.thickening ((1 / 2 : ℝ) ^ (k + 1)) (sliceCompact φ R T'))) ∧
      (∀ μ ∈ U', AvgGt (sliceCompact φ R T') a' b' (c₀ * (1 + (1 / 2 : ℝ) ^ (k + 1))) μ) := by
  classical
  let ck : ℝ := c₀ * (1 + (1 / 2 : ℝ) ^ k)
  let ck1 : ℝ := c₀ * (1 + (1 / 2 : ℝ) ^ (k + 1))
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have hpowk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hpow_lt : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k := by
    rw [pow_succ]; linarith [hpowk_pos]
  have hck1_pos : 0 < ck1 := mul_pos hc₀ (by linarith)
  have hck1_lt : ck1 < ck := mul_lt_mul_of_pos_left (by linarith) hc₀
  have hck_pos : 0 < ck := lt_trans hck1_pos hck1_lt
  have hc₀_lt_ck1 : c₀ < ck1 := by
    dsimp [ck1]; nlinarith
  let θ : ℝ := Real.sqrt (ck1 / ck)
  have hratio_pos : 0 < ck1 / ck := div_pos hck1_pos hck_pos
  have hratio_lt : ck1 / ck < 1 := (div_lt_one hck_pos).2 hck1_lt
  have hθ_pos : 0 < θ := Real.sqrt_pos.2 hratio_pos
  have hθ_lt : θ < 1 := by
    calc θ = Real.sqrt (ck1 / ck) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hratio_pos.le hratio_lt
      _ = 1 := Real.sqrt_one
  have hθ_sq : θ * (θ * ck) = ck1 := by
    have hmul : θ * θ = ck1 / ck := Real.mul_self_sqrt hratio_pos.le
    calc θ * (θ * ck) = (θ * θ) * ck := (mul_assoc θ θ ck).symm
      _ = (ck1 / ck) * ck := by rw [hmul]
      _ = ck1 := div_mul_cancel₀ ck1 (ne_of_gt hck_pos)
  have hck1_lt_θck : ck1 < θ * ck := by
    have : θ * (θ * ck) < 1 * (θ * ck) :=
      mul_lt_mul_of_pos_right hθ_lt (mul_pos hθ_pos hck_pos)
    linarith [hθ_sq]
  rcases exists_atomicProb_mem_of_isOpen hV hVne with ⟨r, w, hw, y, hνV⟩
  let ν : ProbabilityMeasure ℝ := atomicProb w hw y
  have hcont : ContinuousAt (atomicProb w hw) y := (continuous_atomicProb w hw).continuousAt
  rcases Metric.mem_nhds_iff.1 (hcont (hV.mem_nhds hνV)) with ⟨ε, hεpos, hε⟩
  let Hk : Set ℝ := sliceCompact φ R T
  have hHk_meas : MeasurableSet Hk := (isCompact_sliceCompact φ R T).isClosed.measurableSet
  have hx_exists : ∃ x₁ ∈ Ioo a b,
      ENNReal.ofReal ck < (ν : Measure ℝ) ((fun z => z + x₁) '' Hk) := by
    by_contra hall
    have hle : (∫⁻ x in Ioo a b, (ν : Measure ℝ) ((fun z => z + x) '' Hk) ∂volume) ≤
        ENNReal.ofReal (ck * (b - a)) := by
      calc (∫⁻ x in Ioo a b, (ν : Measure ℝ) ((fun z => z + x) '' Hk) ∂volume)
          ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal ck ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
            by_contra hgt
            exact hall ⟨x, hx, lt_of_not_ge hgt⟩
        _ = ENNReal.ofReal ck * ENNReal.ofReal (b - a) := by
            rw [setLIntegral_const, Real.volume_Ioo]
        _ = ENNReal.ofReal (ck * (b - a)) := (ENNReal.ofReal_mul hck_pos.le).symm
    exact (not_le_of_gt (havg ν hνV)) hle
  rcases hx_exists with ⟨x₁, hx₁, hνgt⟩
  have htr_meas : MeasurableSet ((fun z => z + x₁) '' Hk) := by
    rw [translate_eq_preimage]
    exact hHk_meas.preimage (measurable_sub_const x₁)
  let S : Finset (Fin r) := Finset.univ.filter fun i => y i ∈ (fun z => z + x₁) '' Hk
  have hSsum : ENNReal.ofReal ck < ∑ i ∈ S, (w i : ℝ≥0∞) := by
    rwa [← atomicProb_apply w hw y htr_meas]
  have hchild : ∀ i : {i // i ∈ S},
      ∃ (t : List ℕ) (z' : ℝ),
        (∃ s ∈ T, s <+: t ∧ s.length < t.length) ∧
        (nodeSet φ R t).Nonempty ∧
        Metric.diam (nodeCompact φ R t) ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
        z' ∈ nodeCompact φ R t ∧ |z' - (y i.1 - x₁)| < ε ∧
        Tendsto (fun ρ => volume (nodeCompact φ R t ∩ Metric.closedBall z' ρ) /
          volume (Metric.closedBall z' ρ)) (𝓝[>] 0) (𝓝 1) := by
    intro i
    have hyi : y i.1 - x₁ ∈ Hk := by
      rcases (Finset.mem_filter.1 i.2).2 with ⟨z, hz, hzx⟩
      have : z = y i.1 - x₁ := by linarith
      exact this ▸ hz
    rcases mem_iUnion₂.1 hyi with ⟨s, hsT, hys⟩
    rcases exists_child_density_point hφ R (y i.1 - x₁) hys hεpos hpow_pos with
      ⟨t, z', hst, hlen, htne, hdiam, hz't, hz'd, hdens⟩
    exact ⟨t, z', ⟨s, hsT, hst, hlen⟩, htne, hdiam, hz't, hz'd, hdens⟩
  choose tChild zChild hspec using hchild
  let T' : Finset (List ℕ) := S.attach.image tChild
  let H' : Set ℝ := sliceCompact φ R T'
  have hH'meas : MeasurableSet H' := (isCompact_sliceCompact φ R T').isClosed.measurableSet
  let y' : Fin r → ℝ := fun i => if hi : i ∈ S then zChild ⟨i, hi⟩ + x₁ else y i
  have hy'dist : dist y' y < ε := by
    refine (dist_pi_lt_iff hεpos).2 fun i => ?_
    dsimp only [y']
    split_ifs with hi
    · rw [Real.dist_eq]
      have hd := (hspec ⟨i, hi⟩).2.2.2.2.1
      have heq : zChild ⟨i, hi⟩ + x₁ - y i = zChild ⟨i, hi⟩ - (y i - x₁) := by ring
      rwa [heq]
    · simp [hεpos]
  let ν' : ProbabilityMeasure ℝ := atomicProb w hw y'
  have hν'V : ν' ∈ V := hε hy'dist
  have hdens_eta : ∀ i : {i // i ∈ S},
      ∃ ηᵢ : ℝ, 0 < ηᵢ ∧ ∀ η : ℝ, 0 < η → η ≤ ηᵢ →
        ENNReal.ofReal (θ * (2 * η)) ≤
          volume (H' ∩ Metric.closedBall (zChild i) ((5 / 4 : ℝ) * η)) -
            ENNReal.ofReal ((1 / 2 : ℝ) * η) := by
    intro i
    let τ : ℝ := 1 - (4 / 5 : ℝ) * (1 - θ)
    have hτ_lt : τ < 1 := by dsimp [τ]; linarith [hθ_lt]
    have hτ_pos : 0 < τ := by dsimp [τ]; linarith [hθ_pos, hθ_lt]
    have hτ_enn : ENNReal.ofReal τ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 hτ_lt
    have hlim := (hspec i).2.2.2.2.2
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal τ <
          volume (nodeCompact φ R (tChild i) ∩ Metric.closedBall (zChild i) ρ) /
            volume (Metric.closedBall (zChild i) ρ) :=
      hlim.eventually (lt_mem_nhds hτ_enn)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨γ, hγpos, hγ⟩
    refine ⟨(2 / 5 : ℝ) * γ, by positivity, fun η hη hηle => ?_⟩
    let ρ : ℝ := (5 / 4 : ℝ) * η
    have hρpos : 0 < ρ := by dsimp [ρ]; positivity
    have hρlt : dist ρ 0 < γ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hρpos]
      dsimp [ρ]; linarith
    have hgt := hγ hρlt hρpos
    have hball : volume (Metric.closedBall (zChild i) ρ) = ENNReal.ofReal (2 * ρ) :=
      Real.volume_closedBall (zChild i) ρ
    have hne0 : volume (Metric.closedBall (zChild i) ρ) ≠ 0 := by
      rw [hball]; exact ne_of_gt (ENNReal.ofReal_pos.2 (by linarith))
    have hnet : volume (Metric.closedBall (zChild i) ρ) ≠ ⊤ := by
      rw [hball]; exact ENNReal.ofReal_ne_top
    have hmul : ENNReal.ofReal (τ * (2 * ρ)) ≤
        volume (nodeCompact φ R (tChild i) ∩ Metric.closedBall (zChild i) ρ) := by
      rw [ENNReal.ofReal_mul hτ_pos.le, ← hball]
      exact ((ENNReal.lt_div_iff_mul_lt (Or.inl hne0) (Or.inl hnet)).1 hgt).le
    have hsubH : nodeCompact φ R (tChild i) ⊆ H' :=
      subset_biUnion_of_mem (Finset.mem_image_of_mem tChild (Finset.mem_attach S i))
    have hmul' : ENNReal.ofReal (τ * (2 * ρ)) ≤
        volume (H' ∩ Metric.closedBall (zChild i) ρ) :=
      hmul.trans (measure_mono (inter_subset_inter_left _ hsubH))
    have hident : τ * (2 * ρ) = θ * (2 * η) + (1 / 2 : ℝ) * η := by
      dsimp [τ, ρ]; ring
    have hadd_le : ENNReal.ofReal (θ * (2 * η)) + ENNReal.ofReal ((1 / 2 : ℝ) * η) ≤
        volume (H' ∩ Metric.closedBall (zChild i) ρ) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← hident]
      exact hmul'
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hadd_le
  choose ηi hηipos hηi using hdens_eta
  let ηbase : ℝ := min (min ((x₁ - a) / 2) ((b - x₁) / 2)) ((1 / 2 : ℝ) ^ (k + 2))
  have hηbase_pos : 0 < ηbase := by
    refine lt_min (lt_min ?_ ?_) (by positivity)
    · linarith [hx₁.1]
    · linarith [hx₁.2]
  have hex_eta : ∃ η : ℝ, 0 < η ∧ η ≤ ηbase ∧ ∀ i : {i // i ∈ S}, η ≤ ηi i := by
    have hfin : (range fun i : {i // i ∈ S} => ηi i).Finite := Set.toFinite _
    let allBounds : Finset ℝ := insert ηbase (S.attach.image ηi)
    have hall_pos : ∀ q ∈ allBounds, 0 < q := by
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq'
      · exact hηbase_pos
      · rcases Finset.mem_image.1 hq' with ⟨i, _, rfl⟩
        exact hηipos i
    have hall_ne : allBounds.Nonempty := ⟨ηbase, Finset.mem_insert_self _ _⟩
    refine ⟨allBounds.min' hall_ne, hall_pos _ (Finset.min'_mem _ hall_ne),
      Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun i =>
        Finset.min'_le _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem ηi (Finset.mem_attach S i)))⟩
  rcases hex_eta with ⟨η, hηpos, hηbase, hηall⟩
  let a' : ℝ := x₁ - η
  let b' : ℝ := x₁ + η
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hIcc_sub : Icc a' b' ⊆ Icc a b := by
    have h1 : η ≤ (x₁ - a) / 2 := le_trans hηbase (le_trans (min_le_left _ _) (min_le_left _ _))
    have h2 : η ≤ (b - x₁) / 2 := le_trans hηbase (le_trans (min_le_left _ _) (min_le_right _ _))
    intro x hx
    exact ⟨by dsimp [a'] at hx; linarith [hx.1, hx₁.1],
      by dsimp [b'] at hx; linarith [hx.2, hx₁.2]⟩
  have hη_scale : η ≤ (1 / 2 : ℝ) ^ (k + 2) := le_trans hηbase (min_le_right _ _)
  let Ω : Set ℝ := ⋃ i ∈ S, Ioo (y' i - η / 4) (y' i + η / 4)
  have hΩopen : IsOpen Ω := isOpen_biUnion fun _ _ => isOpen_Ioo
  have hΩ_thick : ∀ x ∈ Icc a' b',
      Ω ⊆ (fun z => z + x) '' Metric.thickening ((1 / 2 : ℝ) ^ (k + 1)) H' := by
    intro x hx u hu
    rcases mem_iUnion₂.1 hu with ⟨i, hiS, hui⟩
    have hy'i : y' i = zChild ⟨i, hiS⟩ + x₁ := dif_pos hiS
    have hzH : zChild ⟨i, hiS⟩ ∈ H' :=
      subset_biUnion_of_mem
        (Finset.mem_image_of_mem tChild (Finset.mem_attach S ⟨i, hiS⟩))
        (hspec ⟨i, hiS⟩).2.2.2.1
    refine ⟨u - x, Metric.mem_thickening_iff.2 ⟨zChild ⟨i, hiS⟩, hzH, ?_⟩, sub_add_cancel u x⟩
    rw [Real.dist_eq]
    have hux : |u - x - zChild ⟨i, hiS⟩| < (5 / 4 : ℝ) * η := by
      rw [abs_lt]
      dsimp [a', b'] at hx
      exact ⟨by linarith [hui.1, hx.2, hy'i], by linarith [hui.2, hx.1, hy'i]⟩
    have h54 : (5 / 4 : ℝ) * η < (1 / 2 : ℝ) ^ (k + 1) := by
      have hpow2 : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith [hη_scale, hpow2, hpow_pos]
    exact lt_trans hux h54
  have hΩ_dens : ∀ u ∈ Ω,
      ENNReal.ofReal (θ * (b' - a')) ≤ volume (Ioo (u - b') (u - a') ∩ H') := by
    intro u hu
    rcases mem_iUnion₂.1 hu with ⟨i, hiS, hui⟩
    have hy'i : y' i = zChild ⟨i, hiS⟩ + x₁ := dif_pos hiS
    let B54 : Set ℝ := Metric.closedBall (zChild ⟨i, hiS⟩) ((5 / 4 : ℝ) * η)
    let J : Set ℝ := Ioo (u - b') (u - a')
    have hJB : J ⊆ B54 := by
      intro z hz
      dsimp only [B54]
      rw [Real.closedBall_eq_Icc]
      dsimp [J, a', b'] at hz
      exact ⟨by linarith [hz.1, hui.1, hy'i], by linarith [hz.2, hui.2, hy'i]⟩
    have hdiff_vol : volume (B54 \ J) ≤ ENNReal.ofReal ((1 / 2 : ℝ) * η) := by
      have hvolB : volume B54 = ENNReal.ofReal ((5 / 2 : ℝ) * η) := by
        rw [Real.volume_closedBall]; congr 1; ring
      have hvolJ : volume J = ENNReal.ofReal (2 * η) := by
        rw [Real.volume_Ioo]; congr 1; dsimp [a', b']; ring
      rw [measure_sdiff hJB isOpen_Ioo.nullMeasurableSet
        (by rw [hvolJ]; exact ENNReal.ofReal_ne_top), hvolB, hvolJ,
        ← ENNReal.ofReal_sub _ (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hdecomp : H' ∩ B54 ⊆ (J ∩ H') ∪ (B54 \ J) := by
      intro z ⟨hzH, hzB⟩
      by_cases hzJ : z ∈ J
      · exact Or.inl ⟨hzJ, hzH⟩
      · exact Or.inr ⟨hzB, hzJ⟩
    have h1 : volume (H' ∩ B54) ≤ volume (J ∩ H') + ENNReal.ofReal ((1 / 2 : ℝ) * η) :=
      (measure_mono hdecomp).trans ((measure_union_le _ _).trans
        (add_le_add_right hdiff_vol _))
    have h2 : volume (H' ∩ B54) - ENNReal.ofReal ((1 / 2 : ℝ) * η) ≤ volume (J ∩ H') :=
      tsub_le_iff_right.2 h1
    have hba' : b' - a' = 2 * η := by dsimp [a', b']; ring
    rw [hba']
    exact (hηi ⟨i, hiS⟩ η hηpos (hηall ⟨i, hiS⟩)).trans h2
  let U' : Set (ProbabilityMeasure ℝ) :=
    V ∩ {μ | ENNReal.ofReal (θ * ck) < (μ : Measure ℝ) Ω}
  have hU'open : IsOpen U' := hV.inter (isOpen_measure_open_gt hΩopen _)
  have hν'Ω : ENNReal.ofReal (θ * ck) < (ν' : Measure ℝ) Ω := by
    have hlt1 : ENNReal.ofReal (θ * ck) < ENNReal.ofReal ck :=
      (ENNReal.ofReal_lt_ofReal_iff hck_pos).2 (by nlinarith [hθ_lt, hck_pos])
    have hleS : (∑ i ∈ S, (w i : ℝ≥0∞)) ≤ (ν' : Measure ℝ) Ω := by
      rw [atomicProb_apply w hw y' hΩopen.measurableSet]
      refine Finset.sum_le_sum_of_subset fun i hi => ?_
      refine Finset.mem_filter.2 ⟨Finset.mem_univ i, mem_iUnion₂.2 ⟨i, hi, ?_⟩⟩
      exact ⟨by linarith, by linarith⟩
    exact lt_trans hlt1 (lt_of_lt_of_le hSsum hleS)
  have hU'ne : U'.Nonempty := ⟨ν', hν'V, hν'Ω⟩
  refine ⟨U', a', b', T', hU'open, hU'ne, inter_subset_left, ha'b', hIcc_sub, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.1 ht with ⟨i, _, rfl⟩
    exact (hspec i).2.1
  · intro t ht
    rcases Finset.mem_image.1 ht with ⟨i, _, rfl⟩
    exact (hspec i).1
  · intro t ht
    rcases Finset.mem_image.1 ht with ⟨i, _, rfl⟩
    exact (hspec i).2.2.1
  · intro μ hμ x hx
    have hlt : ENNReal.ofReal c₀ ≤ ENNReal.ofReal (θ * ck) :=
      ENNReal.ofReal_le_ofReal (le_of_lt (lt_trans hc₀_lt_ck1 hck1_lt_θck))
    exact hlt.trans (hμ.2.le.trans (measure_mono (hΩ_thick x hx)))
  · intro μ hμ
    rw [AvgGt, lintegral_translate_Ioo hH'meas]
    have hba'_pos : 0 < b' - a' := sub_pos.2 ha'b'
    have hge : ENNReal.ofReal (θ * (b' - a')) * (μ : Measure ℝ) Ω ≤
        ∫⁻ u : ℝ, volume (Ioo (u - b') (u - a') ∩ H') ∂(μ : Measure ℝ) := by
      calc ENNReal.ofReal (θ * (b' - a')) * (μ : Measure ℝ) Ω
          = ∫⁻ _ in Ω, ENNReal.ofReal (θ * (b' - a')) ∂(μ : Measure ℝ) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u in Ω, volume (Ioo (u - b') (u - a') ∩ H') ∂(μ : Measure ℝ) :=
            setLIntegral_mono' hΩopen.measurableSet hΩ_dens
        _ ≤ ∫⁻ u : ℝ, volume (Ioo (u - b') (u - a') ∩ H') ∂(μ : Measure ℝ) :=
            setLIntegral_le_lintegral _ _
    have hθba_pos : 0 < θ * (b' - a') := mul_pos hθ_pos hba'_pos
    have hstrict : ENNReal.ofReal (θ * (b' - a')) * ENNReal.ofReal (θ * ck) <
        ENNReal.ofReal (θ * (b' - a')) * (μ : Measure ℝ) Ω :=
      (ENNReal.mul_lt_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.2 hθba_pos))
        ENNReal.ofReal_ne_top).2 hμ.2
    have hlhs : ENNReal.ofReal (ck1 * (b' - a')) =
        ENNReal.ofReal (θ * (b' - a')) * ENNReal.ofReal (θ * ck) := by
      rw [← ENNReal.ofReal_mul hθba_pos.le]
      congr 1
      calc ck1 * (b' - a') = (θ * (θ * ck)) * (b' - a') := by rw [hθ_sq]
        _ = θ * (b' - a') * (θ * ck) := by ring
    rw [hlhs]
    exact lt_of_lt_of_le hstrict hge

/-- A cell in a level-`k` pairwise-disjoint open family for the global category argument. -/
structure Cell (φ : (ℕ → ℕ) → ℝ) (R k : ℕ) where
  openSet : Set (ProbabilityMeasure ℝ)
  a : ℝ
  b : ℝ
  c₀ : ℝ
  slice : Finset (List ℕ)
  isOpen_set : IsOpen openSet
  nonempty_set : openSet.Nonempty
  a_lt_b : a < b
  c₀_pos : 0 < c₀
  nodes_nonempty : ∀ s ∈ slice, (nodeSet φ R s).Nonempty
  avg_inv : ∀ μ ∈ openSet, AvgGt (sliceCompact φ R slice) a b (c₀ * (1 + (1 / 2 : ℝ) ^ k)) μ

/-- A cell is a valid level-`(k+1)` child of a level-`k` cell `C`. -/
def IsChildCell (φ : (ℕ → ℕ) → ℝ) (R k : ℕ) (C : Cell φ R k) (C' : Cell φ R (k + 1)) : Prop :=
  C'.openSet ⊆ C.openSet ∧
  C'.c₀ = C.c₀ ∧
  Icc C'.a C'.b ⊆ Icc C.a C.b ∧
  StrictExtSlice C.slice C'.slice ∧
  (∀ t ∈ C'.slice, Metric.diam (nodeCompact φ R t) ≤ (1 / 2 : ℝ) ^ (k + 1)) ∧
  (∀ μ ∈ C'.openSet, ∀ x ∈ Icc C'.a C'.b, ENNReal.ofReal C.c₀ ≤
    (μ : Measure ℝ) ((fun y => y + x) ''
      Metric.thickening ((1 / 2 : ℝ) ^ (k + 1)) (sliceCompact φ R C'.slice)))

/-- Zorn extraction of a pairwise-disjoint subfamily of nonempty open cells with dense union inside
a given open target `W`. -/
lemma exists_disjoint_cells {φ : (ℕ → ℕ) → ℝ} {R k : ℕ}
    (P : Cell φ R k → Prop) (W : Set (ProbabilityMeasure ℝ))
    (hdense : ∀ O : Set (ProbabilityMeasure ℝ), IsOpen O → O.Nonempty → O ⊆ W →
      ∃ C : Cell φ R k, P C ∧ C.openSet ⊆ O) :
    ∃ M : Set (Cell φ R k),
      (∀ C ∈ M, P C) ∧
      M.PairwiseDisjoint Cell.openSet ∧
      (∀ O : Set (ProbabilityMeasure ℝ), IsOpen O → O.Nonempty → O ⊆ W →
        (O ∩ ⋃ C ∈ M, C.openSet).Nonempty) := by
  let good : Set (Set (Cell φ R k)) :=
    {M | (∀ C ∈ M, P C) ∧ M.PairwiseDisjoint Cell.openSet}
  have hzorn : ∃ M ∈ good, ∀ M' ∈ good, M ⊆ M' → M' = M := by
    have hchain : ∀ c ⊆ good, IsChain (· ⊆ ·) c → ∃ ub ∈ good, ∀ s ∈ c, s ⊆ ub := by
      intro c hc hch
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
      · rintro C ⟨s, hsc, hCs⟩
        exact (hc hsc).1 C hCs
      · rintro C₁ ⟨s₁, hs₁, hC₁⟩ C₂ ⟨s₂, hs₂, hC₂⟩ hne
        rcases hch.total hs₁ hs₂ with h12 | h21
        · exact (hc hs₂).2 (h12 hC₁) hC₂ hne
        · exact (hc hs₁).2 hC₁ (h21 hC₂) hne
    rcases zorn_subset good hchain with ⟨M, hMmax⟩
    exact ⟨M, hMmax.prop, fun M' hM' hsub => Subset.antisymm (hMmax.le_of_ge hM' hsub) hsub⟩
  rcases hzorn with ⟨M, ⟨hMP, hMdisj⟩, hMmax⟩
  refine ⟨M, hMP, hMdisj, fun O hO hOne hOW => ?_⟩
  by_contra hempty
  have hdisj_all : ∀ D ∈ M, Disjoint O D.openSet := by
    intro D hD
    rw [Set.disjoint_left]
    intro μ hμO hμD
    exact hempty ⟨μ, hμO, mem_iUnion₂.2 ⟨D, hD, hμD⟩⟩
  rcases hdense O hO hOne hOW with ⟨C, hCP, hCO⟩
  have hCnot : C ∉ M := by
    intro hCM
    rcases C.nonempty_set with ⟨μ, hμ⟩
    exact Set.disjoint_left.1 (hdisj_all C hCM) (hCO hμ) hμ
  have hins_good : insert C M ∈ good := by
    refine ⟨?_, ?_⟩
    · intro D hD
      rcases mem_insert_iff.1 hD with rfl | hDM
      · exact hCP
      · exact hMP D hDM
    · intro D₁ hD₁ D₂ hD₂ hne
      rcases mem_insert_iff.1 hD₁ with rfl | h1 <;>
        rcases mem_insert_iff.1 hD₂ with rfl | h2
      · exact (hne rfl).elim
      · exact (hdisj_all D₂ h2).mono_left hCO
      · exact ((hdisj_all D₁ h1).mono_left hCO).symm
      · exact hMdisj h1 h2 hne
  have heq : insert C M = M := hMmax (insert C M) hins_good (subset_insert C M)
  have : C ∈ M := heq ▸ mem_insert C M
  exact hCnot this

/-- Core theorem: for every analytic subset `A ⊆ ℝ` not covered by countably many compact
Lebesgue-null sets, `testMeasures A` is meager in `ProbabilityMeasure ℝ`. -/
public theorem isMeagre_testMeasures_of_analyticSet_not_covered {A : Set ℝ}
    (hA : AnalyticSet A) (hnot : ¬ CoveredByCompactNull A) :
    IsMeagre (testMeasures A) := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨φ, hφ, rfl⟩
  · exact (hnot coveredByCompactNull_empty).elim
  rcases exists_nat_not_covered_inter_Ioo hnot with ⟨R, _, hRnot⟩
  rcases exists_root_node hφ R hRnot with ⟨s₀, hs₀⟩
  rcases exists_disjoint_cells (φ := φ) (R := R) (k := 0)
      (fun C => C.slice = {s₀}) univ
      (fun O hO hOne _ => by
        rcases exists_init_cell φ R hs₀ hO hOne with
          ⟨U, a, b, c₀, hUo, hUne, hUO, hab, hc₀, havg⟩
        exact ⟨⟨U, a, b, c₀, {s₀}, hUo, hUne, hab, hc₀,
          by intro s hs; simpa [Finset.mem_singleton.1 hs] using hs₀, havg⟩, rfl, hUO⟩) with
    ⟨M₀, _, hM₀disj, hM₀dense⟩
  have hchild_fam : ∀ (k : ℕ) (C : Cell φ R k),
      ∃ Mc : Set (Cell φ R (k + 1)),
        (∀ C' ∈ Mc, IsChildCell φ R k C C') ∧
        Mc.PairwiseDisjoint Cell.openSet ∧
        (∀ O : Set (ProbabilityMeasure ℝ), IsOpen O → O.Nonempty → O ⊆ C.openSet →
          (O ∩ ⋃ C' ∈ Mc, C'.openSet).Nonempty) := by
    intro k C
    refine exists_disjoint_cells (IsChildCell φ R k C) C.openSet fun O hO hOne hOC => ?_
    rcases exists_next_cell hφ R k C.c₀_pos C.a_lt_b C.nodes_nonempty hO hOne
        (fun μ hμ => C.avg_inv μ (hOC hμ)) with
      ⟨U', a', b', T', hU'o, hU'ne, hU'O, ha'b', hIcc, hT'n, hext, hdiam, hthick, havg'⟩
    let C' : Cell φ R (k + 1) :=
      ⟨U', a', b', C.c₀, T', hU'o, hU'ne, ha'b', C.c₀_pos, hT'n, havg'⟩
    exact ⟨C', ⟨hU'O.trans hOC, rfl, hIcc, hext, hdiam, hthick⟩, hU'O⟩
  choose childFam hchild_spec using hchild_fam
  let layer : (k : ℕ) → Set (Cell φ R k) :=
    Nat.rec M₀ fun k prev => ⋃ C ∈ prev, childFam k C
  have hlayer_disj : ∀ k : ℕ, (layer k).PairwiseDisjoint Cell.openSet := by
    intro k
    induction k with
    | zero => exact hM₀disj
    | succ k ih =>
      intro C₁ hC₁ C₂ hC₂ hne
      rcases mem_iUnion₂.1 hC₁ with ⟨P₁, hP₁, h1⟩
      rcases mem_iUnion₂.1 hC₂ with ⟨P₂, hP₂, h2⟩
      by_cases hP : P₁ = P₂
      · subst hP
        exact (hchild_spec k P₁).2.1 h1 h2 hne
      · exact (ih hP₁ hP₂ hP).mono ((hchild_spec k P₁).1 C₁ h1).1
          ((hchild_spec k P₂).1 C₂ h2).1
  let G : ℕ → Set (ProbabilityMeasure ℝ) := fun k => ⋃ C ∈ layer k, C.openSet
  have hGopen : ∀ k : ℕ, IsOpen (G k) := fun _ => isOpen_biUnion fun C _ => C.isOpen_set
  have hGdense : ∀ k : ℕ, Dense (G k) := by
    intro k
    induction k with
    | zero =>
      rw [dense_iff_inter_open]
      intro O hO hOne
      exact hM₀dense O hO hOne (subset_univ O)
    | succ k ih =>
      rw [dense_iff_inter_open]
      intro O hO hOne
      rcases ih.inter_open_nonempty O hO hOne with ⟨μ, hμO, hμG⟩
      rcases mem_iUnion₂.1 hμG with ⟨P, hP, hμP⟩
      rcases (hchild_spec k P).2.2 (O ∩ P.openSet) (hO.inter P.isOpen_set)
          ⟨μ, hμO, hμP⟩ inter_subset_right with ⟨ν, ⟨hνO, _⟩, hνc⟩
      rcases mem_iUnion₂.1 hνc with ⟨C', hC', hνC'⟩
      exact ⟨ν, hνO, mem_iUnion₂.2 ⟨C', mem_iUnion₂.2 ⟨P, hP, hC'⟩, hνC'⟩⟩
  rw [IsMeagre]
  refine Filter.mem_of_superset
    (countable_iInter_mem.2 fun k => residual_of_dense_open (hGopen k) (hGdense k)) ?_
  intro μ hμ htest
  have hexC : ∀ k : ℕ, ∃ C ∈ layer k, μ ∈ C.openSet := by
    intro k
    rcases mem_iUnion₂.1 (mem_iInter.1 hμ k) with ⟨C, hC, hμC⟩
    exact ⟨C, hC, hμC⟩
  choose Cseq hCmem hμC using hexC
  have hchain : ∀ k : ℕ, IsChildCell φ R k (Cseq k) (Cseq (k + 1)) := by
    intro k
    rcases mem_iUnion₂.1 (hCmem (k + 1)) with ⟨P, hP, hC'P⟩
    have hchildP : IsChildCell φ R k P (Cseq (k + 1)) := (hchild_spec k P).1 _ hC'P
    have hμP : μ ∈ P.openSet := hchildP.1 (hμC (k + 1))
    have hPeq : P = Cseq k := by
      by_contra hne
      exact Set.disjoint_left.1 (hlayer_disj k hP (hCmem k) hne) hμP (hμC k)
    exact hPeq ▸ hchildP
  have hc₀_eq : ∀ k : ℕ, (Cseq k).c₀ = (Cseq 0).c₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (hchain k).2.1.trans ih
  have hIcc_anti : Antitone fun k : ℕ => Icc (Cseq k).a (Cseq k).b :=
    antitone_nat_of_succ_le fun k => (hchain k).2.2.1
  have hIcc_ne : (⋂ k : ℕ, Icc (Cseq k).a (Cseq k).b).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => Icc (Cseq k).a (Cseq k).b) (fun k => hIcc_anti (Nat.le_succ k))
      (fun k => nonempty_Icc.2 (Cseq k).a_lt_b.le) isCompact_Icc (fun _ => isClosed_Icc)
  rcases hIcc_ne with ⟨x₀, hx₀⟩
  let H : ℕ → Set ℝ := fun k => sliceCompact φ R (Cseq k).slice
  have hH_anti : Antitone H := by
    refine antitone_nat_of_succ_le fun k z hz => ?_
    rcases mem_iUnion₂.1 hz with ⟨t, ht, hzt⟩
    rcases (hchain k).2.2.2.1 t ht with ⟨s, hs, hst, _⟩
    exact mem_iUnion₂.2 ⟨s, hs, nodeCompact_anti φ R hst hzt⟩
  let E : ℕ → Set ℝ := fun k =>
    (fun y => y + x₀) '' Metric.thickening ((1 / 2 : ℝ) ^ (k + 1)) (H (k + 1))
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := by
    intro k
    dsimp only [E]
    rw [translate_eq_preimage]
    exact Metric.isOpen_thickening.measurableSet.preimage (measurable_sub_const x₀)
  have hE_ge : ∀ k : ℕ, ENNReal.ofReal (Cseq 0).c₀ ≤ (μ : Measure ℝ) (E k) := by
    intro k
    rw [← hc₀_eq k]
    exact (hchain k).2.2.2.2.2 μ (hμC (k + 1)) x₀ (mem_iInter.1 hx₀ (k + 1))
  let tail : ℕ → Set ℝ := fun n => ⋃ k ≥ n, E k
  have htail_meas : ∀ n : ℕ, MeasurableSet (tail n) := fun n =>
    MeasurableSet.biUnion (to_countable _) fun k _ => hE_meas k
  have htail_anti : Antitone tail := by
    intro i j hij z hz
    rcases mem_iUnion₂.1 hz with ⟨k, hjk, hzk⟩
    exact mem_iUnion₂.2 ⟨k, le_trans hij hjk, hzk⟩
  have htail_ge : ∀ n : ℕ, ENNReal.ofReal (Cseq 0).c₀ ≤ (μ : Measure ℝ) (tail n) := fun n =>
    (hE_ge n).trans (measure_mono (subset_biUnion_of_mem (le_refl n)))
  have hinter_ge : ENNReal.ofReal (Cseq 0).c₀ ≤ (μ : Measure ℝ) (⋂ n : ℕ, tail n) := by
    rw [htail_anti.measure_iInter (fun n => (htail_meas n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf htail_ge
  have hinter_sub : (⋂ n : ℕ, tail n) ⊆ (fun y => y + x₀) '' range φ := by
    intro z hz
    have hshift : z - x₀ ∈
        ⋂ n : ℕ, ⋃ k ≥ n, Metric.thickening ((1 / 2 : ℝ) ^ (k + 1)) (H (k + 1)) := by
      refine mem_iInter.2 fun n => ?_
      rcases mem_iUnion₂.1 (mem_iInter.1 hz n) with ⟨k, hnk, y, hy, rfl⟩
      exact mem_iUnion₂.2 ⟨k, hnk, by simpa using hy⟩
    have hinH : z - x₀ ∈ ⋂ m : ℕ, H m :=
      limsup_thickening_subset_iInter H
        (fun m => (isCompact_sliceCompact φ R (Cseq m).slice).isClosed) hH_anti hshift
    have hinR : z - x₀ ∈ range φ :=
      iInter_sliceCompact_subset_range hφ R (fun m => (Cseq m).slice)
        (fun m => (Cseq m).nodes_nonempty) (fun m => (hchain m).2.2.2.1)
        (fun m => (hchain m).2.2.2.2.1) hinH
    exact ⟨z - x₀, hinR, sub_add_cancel z x₀⟩
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Cseq 0).c₀ :=
    ENNReal.ofReal_pos.2 (Cseq 0).c₀_pos
  have hmeas_pos : (0 : ℝ≥0∞) < (μ : Measure ℝ) ((fun y => y + x₀) '' range φ) :=
    lt_of_lt_of_le hpos (hinter_ge.trans (measure_mono hinter_sub))
  exact (ne_of_gt hmeas_pos) (htest x₀)

/-- If `A ⊆ ℝ` is analytic and generically Haar-null, then `A` is covered by countably many
compact Lebesgue-null sets. -/
public theorem coveredByCompactNull_of_analyticSet_genHaarNull {A : Set ℝ}
    (hA : AnalyticSet A) (hgen : GenHaarNull A) : CoveredByCompactNull A := by
  let _ : BaireSpace (ProbabilityMeasure ℝ) := baireSpace_probabilityMeasure_real
  by_contra hnot
  exact not_isMeagre_of_mem_residual hgen
    (isMeagre_testMeasures_of_analyticSet_not_covered hA hnot)

/-! ## Section 5: Explicit Fat-Cantor `G_delta` Witness for Banakh's Conjecture 2 -/

lemma tsum_geometric_shift (c : ℝ) (hc : 0 ≤ c) :
    (∑' k : ℕ, ENNReal.ofReal (c * (1 / 2 : ℝ) ^ k)) = ENNReal.ofReal (2 * c) := by
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (c * (1 / 2 : ℝ) ^ k) =
      ENNReal.ofReal c * ((2 : ℝ≥0∞)⁻¹ ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow (by norm_num), hhalf]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  rw [mul_comm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- Construction of a meager, Lebesgue-null `G_delta` (hence Borel) subset of `[0, 1]` that cannot
be covered by countably many compact Lebesgue-null sets. -/
lemma exists_borel_meagre_null_not_covered :
    ∃ A : Set ℝ, MeasurableSet A ∧ IsMeagre A ∧ volume A = 0 ∧ ¬ CoveredByCompactNull A := by
  rcases exists_surjective_nat ℚ with ⟨q, hq⟩
  let O : Set ℝ := ⋃ k : ℕ,
    Ioo ((q k : ℝ) - (1 / 2 : ℝ) ^ (k + 3)) ((q k : ℝ) + (1 / 2 : ℝ) ^ (k + 3))
  have hOopen : IsOpen O := isOpen_iUnion fun _ => isOpen_Ioo
  have hOvol : volume O ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    refine (measure_iUnion_le _).trans ?_
    have hterm : ∀ k : ℕ,
        volume (Ioo ((q k : ℝ) - (1 / 2 : ℝ) ^ (k + 3)) ((q k : ℝ) + (1 / 2 : ℝ) ^ (k + 3))) =
          ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := by
      intro k
      rw [Real.volume_Ioo]
      congr 1
      rw [pow_add]
      ring
    simp_rw [hterm]
    rw [tsum_geometric_shift (1 / 4 : ℝ) (by norm_num)]
    norm_num
  let K : Set ℝ := Icc (0 : ℝ) 1 \ O
  have hKcomp : IsCompact K := isCompact_Icc.diff hOopen
  have hKnwd : IsNowhereDense K := by
    rw [IsNowhereDense, hKcomp.isClosed.closure_eq, interior_eq_empty_iff_dense_compl]
    rw [dense_iff_inter_open]
    intro U hU ⟨z, hzU⟩
    rcases Metric.isOpen_iff.1 hU z hzU with ⟨δ, hδ, hball⟩
    rcases exists_rat_btwn (show z < z + δ by linarith) with ⟨r, hr1, hr2⟩
    have hr : (r : ℝ) ∈ U := hball (Metric.mem_ball.2 (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith))
    rcases hq r with ⟨k, rfl⟩
    refine ⟨(q k : ℝ), hr, fun hmem => hmem.2 (mem_iUnion.2 ⟨k, ?_⟩)⟩
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 3) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hKvol : ENNReal.ofReal (1 / 2 : ℝ) ≤ volume K := by
    have hcov : Icc (0 : ℝ) 1 ⊆ K ∪ O := fun x hx => by
      by_cases hxO : x ∈ O
      · exact Or.inr hxO
      · exact Or.inl ⟨hx, hxO⟩
    have h1 : (1 : ℝ≥0∞) ≤ volume K + ENNReal.ofReal (1 / 2 : ℝ) := by
      calc (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ ≤ volume (K ∪ O) := measure_mono hcov
        _ ≤ volume K + volume O := measure_union_le K O
        _ ≤ volume K + ENNReal.ofReal (1 / 2 : ℝ) := add_le_add_right hOvol _
    have h1' : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) ≤
        volume K + ENNReal.ofReal (1 / 2 : ℝ) := by
      have hsum1 : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rwa [hsum1]
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h1'
  let nullOpen : Set ℝ :=
    ⋃ p ∈ {p : ℚ × ℚ | volume (K ∩ Ioo (p.1 : ℝ) (p.2 : ℝ)) = 0}, Ioo (p.1 : ℝ) (p.2 : ℝ)
  have hnull_open : IsOpen nullOpen := isOpen_biUnion fun _ _ => isOpen_Ioo
  let K₀ : Set ℝ := K \ nullOpen
  have hK₀comp : IsCompact K₀ := hKcomp.diff hnull_open
  have hK₀nwd : IsNowhereDense K₀ := hKnwd.mono sdiff_subset
  have hK_diff_null : volume (K ∩ nullOpen) = 0 := by
    have heq : K ∩ nullOpen =
        ⋃ p ∈ {p : ℚ × ℚ | volume (K ∩ Ioo (p.1 : ℝ) (p.2 : ℝ)) = 0},
          K ∩ Ioo (p.1 : ℝ) (p.2 : ℝ) := by
      ext x; simp [nullOpen]
    rw [heq]
    exact (measure_biUnion_null_iff (to_countable _)).2 fun _ hp => hp
  have hK₀vol_eq : volume K₀ = volume K := by
    have hunion : K = K₀ ∪ (K ∩ nullOpen) := (sdiff_union_inter K nullOpen).symm
    refine le_antisymm (measure_mono sdiff_subset) ?_
    calc volume K ≤ volume K₀ + volume (K ∩ nullOpen) := by
          conv_lhs => rw [hunion]
          exact measure_union_le _ _
      _ = volume K₀ := by rw [hK_diff_null, add_zero]
  have hK₀ne : K₀.Nonempty := by
    by_contra hempty
    have h0 : volume K₀ = 0 := by simp [not_nonempty_iff_eq_empty.1 hempty]
    have hle : ENNReal.ofReal (1 / 2 : ℝ) ≤ 0 := hKvol.trans (hK₀vol_eq ▸ h0).le
    exact (ne_of_gt (ENNReal.ofReal_pos.2 (by norm_num))) (nonpos_iff_eq_zero.1 hle)
  have hK₀_loc : ∀ U : Set ℝ, IsOpen U → (K₀ ∩ U).Nonempty → 0 < volume (K₀ ∩ U) := by
    intro U hU ⟨x, hxK₀, hxU⟩
    rcases Metric.isOpen_iff.1 hU x hxU with ⟨ε, hε, hball⟩
    rcases exists_rat_btwn (show x - ε < x by linarith) with ⟨a, ha1, ha2⟩
    rcases exists_rat_btwn (show x < x + ε by linarith) with ⟨b, hb1, hb2⟩
    have hsub : Ioo (a : ℝ) (b : ℝ) ⊆ U := fun z hz =>
      hball (Metric.mem_ball.2
        (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    have hposK : 0 < volume (K ∩ Ioo (a : ℝ) (b : ℝ)) := by
      rw [pos_iff_ne_zero]
      intro hz
      exact hxK₀.2 (mem_iUnion₂.2 ⟨(a, b), hz, ha2, hb1⟩)
    have heq : volume (K₀ ∩ Ioo (a : ℝ) (b : ℝ)) = volume (K ∩ Ioo (a : ℝ) (b : ℝ)) := by
      refine le_antisymm (measure_mono (inter_subset_inter_left _ sdiff_subset)) ?_
      have hcov : K ∩ Ioo (a : ℝ) (b : ℝ) ⊆
          (K₀ ∩ Ioo (a : ℝ) (b : ℝ)) ∪ (K ∩ nullOpen) := by
        intro z ⟨hzK, hzI⟩
        by_cases hzn : z ∈ nullOpen
        · exact Or.inr ⟨hzK, hzn⟩
        · exact Or.inl ⟨⟨hzK, hzn⟩, hzI⟩
      calc volume (K ∩ Ioo (a : ℝ) (b : ℝ))
          ≤ volume (K₀ ∩ Ioo (a : ℝ) (b : ℝ)) + volume (K ∩ nullOpen) :=
            (measure_mono hcov).trans (measure_union_le _ _)
        _ = volume (K₀ ∩ Ioo (a : ℝ) (b : ℝ)) := by rw [hK_diff_null, add_zero]
    exact lt_of_lt_of_le (heq ▸ hposK) (measure_mono (inter_subset_inter_right _ hsub))
  have _ : Nonempty K₀ := hK₀ne.to_subtype
  rcases TopologicalSpace.exists_dense_seq K₀ with ⟨d, hd⟩
  let G : ℕ → Set ℝ := fun m => ⋃ k : ℕ,
    Ioo ((d k : ℝ) - (1 / 2 : ℝ) ^ (m + k + 2)) ((d k : ℝ) + (1 / 2 : ℝ) ^ (m + k + 2))
  have hGopen : ∀ m : ℕ, IsOpen (G m) := fun _ => isOpen_iUnion fun _ => isOpen_Ioo
  let A : Set ℝ := K₀ ∩ ⋂ m : ℕ, G m
  have hAmeas : MeasurableSet A :=
    hK₀comp.isClosed.measurableSet.inter (MeasurableSet.iInter fun m => (hGopen m).measurableSet)
  have hAmeagre : IsMeagre A := hK₀nwd.isMeagre.mono inter_subset_left
  have hAvol : volume A = 0 := by
    have hle : ∀ m : ℕ, volume A ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
      intro m
      have hsub : A ⊆ G m := fun _ hx => mem_iInter.1 hx.2 m
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
      have hterm : ∀ k : ℕ,
          volume (Ioo ((d k : ℝ) - (1 / 2 : ℝ) ^ (m + k + 2))
              ((d k : ℝ) + (1 / 2 : ℝ) ^ (m + k + 2))) =
            ENNReal.ofReal (((1 / 2 : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ k) := by
        intro k
        rw [Real.volume_Ioo]
        congr 1
        have he : m + k + 2 = (m + 1) + k + 1 := by omega
        rw [he, pow_add, pow_add]
        ring
      simp_rw [hterm]
      rw [tsum_geometric_shift ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)]
      refine le_of_eq ?_
      congr 1
      rw [pow_succ]
      ring
    have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim hle)
  have hAnot : ¬ CoveredByCompactNull A := by
    rintro ⟨C, hC, hsub⟩
    have _ : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀comp
    let Usub : ℕ → Set K₀ := fun m => ((↑) : K₀ → ℝ) ⁻¹' G m
    let Vsub : ℕ → Set K₀ := fun n => ((↑) : K₀ → ℝ) ⁻¹' (C n)ᶜ
    have hUo : ∀ m, IsOpen (Usub m) := fun m => (hGopen m).preimage continuous_subtype_val
    have hUd : ∀ m, Dense (Usub m) := by
      intro m
      refine hd.mono ?_
      rintro _ ⟨k, rfl⟩
      refine mem_iUnion.2 ⟨k, ?_⟩
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + k + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    have hVo : ∀ n, IsOpen (Vsub n) := fun n =>
      (hC n).1.isClosed.isOpen_compl.preimage continuous_subtype_val
    have hVd : ∀ n, Dense (Vsub n) := by
      intro n
      rw [dense_iff_inter_open]
      intro W hW hWne
      rcases isOpen_induced_iff.1 hW with ⟨W', hW'open, rfl⟩
      have hne' : (K₀ ∩ W').Nonempty := by
        rcases hWne with ⟨x, hx⟩
        exact ⟨x.1, x.2, hx⟩
      have hpos : 0 < volume (K₀ ∩ W') := hK₀_loc W' hW'open hne'
      have hnot_sub : ¬ (K₀ ∩ W' ⊆ C n) := by
        intro hs
        have : volume (K₀ ∩ W') ≤ 0 := (measure_mono hs).trans_eq (hC n).2
        exact (not_le_of_gt hpos) this
      have hex : ∃ z ∈ K₀ ∩ W', z ∉ C n := by
        by_contra hall
        exact hnot_sub fun z hz => by
          by_contra hzn
          exact hall ⟨z, hz, hzn⟩
      rcases hex with ⟨z, ⟨hzK₀, hzW'⟩, hzC⟩
      exact ⟨⟨z, hzK₀⟩, hzW', hzC⟩
    have hres : (⋂ m, Usub m) ∩ (⋂ n, Vsub n) ∈ residual K₀ :=
      Filter.inter_mem
        (countable_iInter_mem.2 fun m => residual_of_dense_open (hUo m) (hUd m))
        (countable_iInter_mem.2 fun n => residual_of_dense_open (hVo n) (hVd n))
    rcases (dense_of_mem_residual hres).nonempty with ⟨x, hxU, hxV⟩
    have hxA : (x : ℝ) ∈ A := ⟨x.2, mem_iInter.2 fun m => mem_iInter.1 hxU m⟩
    rcases mem_iUnion.1 (hsub hxA) with ⟨n, hxn⟩
    exact (mem_iInter.1 hxV n) hxn
  exact ⟨A, hAmeas, hAmeagre, hAvol, hAnot⟩

/-! ## Section 6: Main Theorems Resolving MathOverflow 290315 -/

/-- **Analytic characterization of generically Haar-null sets in `ℝ`**: an analytic subset of `ℝ`
is generically Haar-null if and only if it can be covered by countably many compact Lebesgue-null
sets. -/
public theorem analytic_genHaarNull_iff {A : Set ℝ} (hA : AnalyticSet A) :
    GenHaarNull A ↔
      ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n :=
  ⟨coveredByCompactNull_of_analyticSet_genHaarNull hA, genHaarNull_of_coveredByCompactNull⟩

/-- **Borel characterization of generically Haar-null sets in `ℝ`**: a Borel subset of `ℝ` is
generically Haar-null if and only if it can be covered by countably many compact Lebesgue-null
sets. -/
public theorem borel_genHaarNull_iff {A : Set ℝ} (hA : MeasurableSet A) :
    GenHaarNull A ↔
      ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n :=
  analytic_genHaarNull_iff hA.analyticSet

/-- **Borel-hull equivalence with the sigma-ideal generated by closed Lebesgue-null sets**: an
arbitrary subset `A ⊆ ℝ` is contained in a Borel generically Haar-null set if and only if `A` is
covered by countably many closed Lebesgue-null sets. This establishes `GHN = sigma(overline(N))`
on `ℝ` in the sense of Banakh, Glab, Jablonska, and Swaczyna (*Dissertationes Math.* 564, 2021). -/
public theorem borel_hull_genHaarNull_iff_closed {A : Set ℝ} :
    (∃ B : Set ℝ, MeasurableSet B ∧ A ⊆ B ∧ GenHaarNull B) ↔
      ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n) ∧ volume (F n) = 0) ∧ A ⊆ ⋃ n, F n := by
  constructor
  · rintro ⟨B, hB, hAB, hgen⟩
    rcases (borel_genHaarNull_iff hB).1 hgen with ⟨K, hK, hBK⟩
    exact ⟨K, fun n => ⟨(hK n).1.isClosed, (hK n).2⟩, hAB.trans hBK⟩
  · rintro ⟨F, hF, hAF⟩
    refine ⟨⋃ n, F n, MeasurableSet.iUnion fun n => (hF n).1.measurableSet, hAF, ?_⟩
    refine genHaarNull_iUnion fun n => genHaarNull_of_coveredByCompactNull ?_
    refine ⟨fun m : ℕ => F n ∩ Icc (-(m : ℝ)) (m : ℝ), fun m => ?_, ?_⟩
    · exact ⟨isCompact_Icc.inter_left (hF n).1, measure_mono_null inter_subset_left (hF n).2⟩
    · intro x hx
      rcases exists_nat_ge |x| with ⟨m, hm⟩
      exact mem_iUnion.2 ⟨m, hx, (abs_le.1 hm).1, (abs_le.1 hm).2⟩

/-- **Disproof of Banakh's Conjecture 1 (MathOverflow 290315)**: there is no Borel generically
Haar-null subset of `ℝ` that cannot be covered by countably many compact Lebesgue-null sets. -/
public theorem not_conjecture_one :
    ¬ ∃ A : Set ℝ, MeasurableSet A ∧ GenHaarNull A ∧
      ¬ ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n := by
  rintro ⟨A, hA, hgen, hnot⟩
  exact hnot ((borel_genHaarNull_iff hA).1 hgen)

/-- **Proof of Banakh's Conjecture 2 (MathOverflow 290315)**: the real line contains a meager,
Lebesgue-null Borel subset which is not generically Haar-null. -/
public theorem conjecture_two :
    ∃ A : Set ℝ, MeasurableSet A ∧ IsMeagre A ∧ volume A = 0 ∧ ¬ GenHaarNull A := by
  rcases exists_borel_meagre_null_not_covered with ⟨A, hA, hmeag, hvol, hnot⟩
  exact ⟨A, hA, hmeag, hvol, fun hgen => hnot ((borel_genHaarNull_iff hA).1 hgen)⟩

/-- **Exact classification of Dodos's trichotomy for Borel sets in `ℝ`**: for any Borel subset
`A ⊆ ℝ`, `testMeasures A` is empty iff `volume A ≠ 0`, dense and meager iff `volume A = 0` and
`A` is not covered by countably many compact null sets, and comeager iff `A` is covered by
countably many compact null sets. -/
public theorem borel_testMeasures_trichotomy {A : Set ℝ} (hA : MeasurableSet A) :
    (testMeasures A = ∅ ↔ volume A ≠ 0) ∧
    (Dense (testMeasures A) ∧ IsMeagre (testMeasures A) ↔
      volume A = 0 ∧ ¬ CoveredByCompactNull A) ∧
    (GenHaarNull A ↔ CoveredByCompactNull A) := by
  refine ⟨?_, ?_, borel_genHaarNull_iff hA⟩
  · constructor
    · intro hempty hvol
      rcases (dense_testMeasures_of_volume_zero hvol).nonempty with ⟨μ, hμ⟩
      rw [hempty] at hμ
      exact hμ
    · intro hne
      by_contra hne_set
      exact hne (volume_eq_zero_of_testMeasures_nonempty hA
        (nonempty_iff_ne_empty.2 hne_set))
  · constructor
    · rintro ⟨hd, hm⟩
      let _ : BaireSpace (ProbabilityMeasure ℝ) := baireSpace_probabilityMeasure_real
      refine ⟨volume_eq_zero_of_testMeasures_nonempty hA hd.nonempty, fun hcov => ?_⟩
      exact not_isMeagre_of_mem_residual (genHaarNull_of_coveredByCompactNull hcov) hm
    · rintro ⟨hvol, hnot⟩
      exact ⟨dense_testMeasures_of_volume_zero hvol,
        isMeagre_testMeasures_of_analyticSet_not_covered hA.analyticSet hnot⟩

/-- **Canonical disproof of the conjunctive MathOverflow 290315 statement**: since Conjecture 1 is
false (while Conjecture 2 is true), the conjunction of both conjectures is false. -/
public theorem mathoverflow_290315 :
    ¬ ((∃ A : Set ℝ, MeasurableSet A ∧ GenHaarNull A ∧
        ¬ ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n) ∧
      (∃ A : Set ℝ, MeasurableSet A ∧ IsMeagre A ∧ volume A = 0 ∧ ¬ GenHaarNull A)) :=
  fun h => not_conjecture_one h.1

end Mathoverflow290315

set_option linter.hashCommand false in
/--
info: 'Mathoverflow290315.mathoverflow_290315' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow290315.mathoverflow_290315

set_option linter.hashCommand false in
/--
info: 'Mathoverflow290315.analytic_genHaarNull_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow290315.analytic_genHaarNull_iff

set_option linter.hashCommand false in
/--
info: 'Mathoverflow290315.borel_genHaarNull_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow290315.borel_genHaarNull_iff

set_option linter.hashCommand false in
/--
info: 'Mathoverflow290315.borel_hull_genHaarNull_iff_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow290315.borel_hull_genHaarNull_iff_closed

set_option linter.hashCommand false in
/--
info: 'Mathoverflow290315.not_conjecture_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow290315.not_conjecture_one

set_option linter.hashCommand false in
/--
info: 'Mathoverflow290315.conjecture_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow290315.conjecture_two

set_option linter.hashCommand false in
/--
info: 'Mathoverflow290315.borel_testMeasures_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow290315.borel_testMeasures_trichotomy
