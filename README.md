# Characterizing Generically Haar-Null Sets in the Real Line (MathOverflow 290315)

Unconditional Lean 4 resolution of both conjectures of
[MathOverflow question 290315](https://mathoverflow.net/questions/290315) (*"On generically
Haar-null sets in the real line"*, posed by Taras Banakh on January 9, 2018), as well as the
real-line case of the corresponding open problem of Banakh, Głąb, Jabłońska, and Swaczyna
(*Dissertationes Mathematicae* 564, 2021, `arXiv:1803.06712`), together with a complete
classification of Dodos's Borel trichotomy on $\mathbb{R}$ and a standalone AMS LaTeX paper.

## Main Results

Equip the Polish space $P(\mathbb{R})$ of Borel probability measures on $\mathbb{R}$ with the weak
topology. Following Dodos (2004), a subset $A \subseteq \mathbb{R}$ is *generically Haar-null* if
its set of test measures

$$T(A) = \{\mu \in P(\mathbb{R}) : \forall x \in \mathbb{R},\ \mu(A + x) = 0\}$$

is comeager in $P(\mathbb{R})$. Let $\mathcal{E}$ denote the $\sigma$-ideal of subsets of
$\mathbb{R}$ covered by countably many compact (equivalently, closed) Lebesgue-null sets. By
combining hereditary $\mathcal{E}$-pruning of a Suslin representation with a multiscale Baire
category and Lebesgue-density refinement in $P(\mathbb{R})$ and König tree extraction, we prove:

1. **`Mathoverflow290315.analytic_genHaarNull_iff`** and
   **`Mathoverflow290315.borel_genHaarNull_iff`**: An analytic (in particular, any Borel) subset
   $A \subseteq \mathbb{R}$ is generically Haar-null if and only if $A \in \mathcal{E}$; indeed,
   whenever $A$ is analytic and $A \notin \mathcal{E}$, $T(A)$ is meager in $P(\mathbb{R})$.
2. **`Mathoverflow290315.borel_hull_genHaarNull_iff_closed`**: For any $A \subseteq \mathbb{R}$,
   $A$ is contained in a Borel generically Haar-null set if and only if $A$ is covered by countably
   many closed Lebesgue-null sets, giving $\mathcal{GHN} = \sigma\overline{\mathcal{N}} =
   \mathcal{E}$ on $\mathbb{R}$.
3. **`Mathoverflow290315.not_conjecture_one`**, **`Mathoverflow290315.conjecture_two`**, and
   **`Mathoverflow290315.mathoverflow_290315`**: Banakh's Conjecture 1 is **false**, Banakh's
   Conjecture 2 is **true** (witnessed by a dense $G_\delta$ Lebesgue-null subset of the Lebesgue
   support of a fat Cantor set in $[0, 1]$), and hence the conjunction of Conjectures 1 and 2 is
   **false**, with $\sigma\overline{\mathcal{N}} = \mathcal{GHN} \subsetneq \mathcal{N} \cap
   \mathcal{M}$ on $\mathbb{R}$.
4. **`Mathoverflow290315.borel_testMeasures_trichotomy`**: For every Borel set
   $A \subseteq \mathbb{R}$, $T(A)$ is empty iff $\lambda(A) \ne 0$, dense and meager iff
   $\lambda(A) = 0$ and $A \notin \mathcal{E}$, and comeager iff $A \in \mathcal{E}$.

All theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`,
zero custom axioms, zero `decide` tactic or `native_decide`, zero `maxHeartbeats` overrides) and
eleven fine-grained Mathlib imports (four public imports for the statements and seven private
imports for the proofs).

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (74 lines).
- `Solution.lean` — re-exports `Mathoverflow290315` for mechanical verification by `lake comparator`.
- `Mathoverflow290315.lean` — complete self-contained Lean 4 formalization (2,303 lines).
- `paper/mathoverflow_290315.tex`, `paper/mathoverflow_290315.pdf` — standalone 14-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (7 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
