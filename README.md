# MindFormal — the Lean formalization of *One Mind*

*One Mind* (Anoop R. Menon; preprint, December 1, 2026, https://doi.org/10.5281/zenodo.24584333) states a theory of the
mind as five equations, for activity, links, value, attention and action, and derives from them results on
deliberation, memory, search, concepts, value, learning, logic, judgment, choice, exchange, markets and minds dealing
with one another. This package is the Lean 4 project that states and proves those results.

The theorems and definitions can be read online, each name linked to its definition: https://lean.anooprmenon.com

[One Mind](https://anooprmenon.com/one-mind) · [Its proofs](https://anooprmenon.com/one-mind/proofs) ·
[The Lean pages](https://lean.anooprmenon.com) · [Main statements](STATEMENTS.md) ·
[The Lean report](https://doi.org/10.5281/zenodo.24584351) · [The code's DOI](https://doi.org/10.5281/zenodo.24584347)

## The main results

- **The mind's run exists and is unique.** Take any mind the five equations admit: its noise comes from finitely many
  Brownian sources, with an amplitude that may depend on its state, its input and where its attention is; its activity
  is reflected at zero and its links and values are unbounded; attention and action are chosen by threshold rules on its
  own path; and its world may respond to its past actions. From any start, a run on the mind's own noise exists for all
  time, and every other such run agrees with it at every time almost surely, with the same records of focus and action
  (`result_02_12_2_L771`).
- **The stochastic calculus it needed, built here.** The Itô integral against several Brownian sources on one
  filtration; existence and uniqueness on any horizon for reflected equations whose drift and noise amplitude depend on
  the state, Lipschitz in it; Doob's Lᵖ inequality in continuous time; and invariant probabilities under minorization,
  with geometric convergence. Other Lean work can use them.
- **The normative standards in one mind.** For classical logic, probability and Bayes' rule, expected utility, and Nash
  equilibrium, a Lean theorem states an exact test of the standard, and further Lean theorems show a mind's learning
  meeting it or coming close to it. `STATEMENTS.md` prints both for each, after the run's theorem.

## What is proved

| Set | Results | Clauses that assert something |
|---|---:|---:|
| The book | 197 | 2,217 |
| Its proofs companion | 63 | 257 |
| The supporting results, whose steps the book's proofs use | 16 | 189 |

Every one of these clauses is stated by a Lean theorem tagged with its number, with the printed hypotheses as premises
and no other step, and proved. Where a clause speaks of noise, the theorem holds on the run driven by the mind's own
noise; a theorem proved only for noise of constant size is a special case and says so. Each clause's theorem was
compared with the printed claim, with every definition it reaches, by a reader that did not build it.

`INDEX.md` lists every result: the book's by chapter and printed number, then the companion's and the supporting
results, each clause with the theorem that states it and its file and line (2,778 theorems in all). `STATEMENTS.md`
gives the run's theorem, seventeen main statements, the objects the theorems are about, and where each of the five
equations is defined.

## Build

**Versions.** Lean `v4.35.0-rc3` (`lean-toolchain`) and Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`, with its
dependencies pinned in `lake-manifest.json`. Do not update either.

**Requirements.** macOS or Linux, `git`, `curl` and [elan](https://github.com/leanprover/elan); about 80 GB of free disk.

From the root of this package:

```sh
lake exe cache get    # fetch the pinned dependencies and Mathlib's prebuilt files
lake build            # build the tag library, the ported libraries and MindFormal
```

elan reads `lean-toolchain` and installs the pinned toolchain on first use. The build ends with
`Build completed successfully` and no warning.

**Measured** on an Apple M3 Max (16 cores, 128 GB, macOS 27.2.1), from a fresh copy, with `LEAN_NUM_THREADS=8` (at
most 8 parallel jobs): fetching 3 min; building 2 h 43 min. Disk: 73.5 GB in `.lake` and 0.5 GB of downloaded files;
free disk fell by 80 GB over the build. Memory: the build's processes together held up to 98 GB resident (shared
library files counted once per process), the largest single process 46 GB.

## Axioms

```sh
lake env lean PrintAxioms.lean
```

prints the axioms of every theorem `INDEX.md` lists, one line each, and ends with

```
2778 theorems; 0 rest on an axiom other than propext, Classical.choice and Quot.sound
```

It fails if any listed theorem rests on an axiom other than Lean's three standard ones, `propext`, `Classical.choice`
and `Quot.sound`. Of the 2,778, five use only `propext` and `Quot.sound` and four use none. The code contains no
`sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `extern`.

Lean's fresh re-check of the compiled proofs, which replays every declaration MindFormal rests on through the kernel,
passes: `lake env leanchecker --fresh MindFormal` exits with no error (66 min on one core, 51 GB of memory, on the
machine above).

## What is where

| Path | What it holds |
|---|---|
| `MindFormal/Tools/` | General mathematics the theory needs: reflected paths and the Skorokhod map, Itô estimates for finitely many sources, Markov kernels, rational certificates |
| `MindFormal/Equations/` | The five equations: an instance and its admission conditions, the drift, the attention and action selections |
| `MindFormal/Run/` | The probability space and the Brownian sources, the world, the start, and the run on the mind's own noise |
| `MindFormal/Example/` | Constructed minds, each with its run and the certificate the kernel checks |
| `MindFormal/Chapters/` | The tagged theorems, one per clause or group of clauses, with the lemmas beside them |
| `MindFormal.lean` | The root file, importing every module |
| `tools/MindTag.lean` | The `@[clause "13.13" 3]` attribute: the result and clause a theorem states, and any step it takes |
| `vendor/` | Seven published libraries ported to these pins, each with its license |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | The build configuration and the pins |
| `INDEX.md`, `STATEMENTS.md` | The index of results and the main statements |
| `PrintAxioms.lean` | The axioms check |
| `LICENSE`, `NOTICE`, `CITATION.cff` | The license, the notices of the ported libraries, the citation |

A module imports only its own layer or an earlier one: Tools, Equations, Run, Example, Chapters. The ported libraries
import only Mathlib and themselves.

## What it relies on

Mathlib supplies measure theory, probability, stochastic processes, analysis and linear algebra. Seven libraries are
carried in `vendor/`, ported to these pins: BrownianMotion (Degenne and colleagues) for Brownian motion and the
stochastic integral, KolmogorovExtension4 (Degenne, Pfaffelhuber) for Kolmogorov's extension theorem, MathFin (Coelho)
for the Itô integral and Itô's formula, StochasticCalculus (Esa) for exit times and localization, LevyStochCalc
(Garry) for the matrix Itô formula, TauCeti for the Bernstein representation, and FixedPointTheorems (harfe) for
Brouwer's fixed-point theorem. `NOTICE` gives each source, commit, license and the edits made to it.

## Assumptions and differences from the book

- **The Brownian sources.** The theorems take as a hypothesis a probability space carrying finitely many independent
  standard Brownian sources, adapted to one filtration, with every future increment independent of the past
  (`EquationGround`). The library builds Brownian motion from the ported libraries and constructs independent copies on
  a joint natural filtration for an auxiliary comparison. The mind's run takes its own family of sources from
  `EquationGround`. That family is a hypothesis, stated wherever it is used and never an axiom.
- **The completed ground.** Every null set is in the information at time zero (`CompletedEquationGround`).
- **The world.** The world's input is jointly measurable in time, its randomness and the strict past of the mind's
  actions, with one almost-sure bound before every history and horizon (`ConstructedWorld`). This is slightly more than
  the book's boundedness on bounded intervals, and no general equivalence with every adapted world is proved.
- **Constant noise.** `AdmittedExperiment` fixes the noise loading to a constant matrix. A theorem through it proves a
  clause stated for constant noise, or a clause asserting that some mind exists; the general amplitude runs through
  `StateExperiment`.
- **A result's own premises.** A verified reference course and its control, a chosen start and the size of the noise
  belong to the results that use them, and each such theorem states them.
- **Existence claims.** Where the book asserts that some mind or run has a property, the theorem constructs one
  admitted example; it shows that the mechanism exists, not that every mind has it.
- **Keys.** Lean names carry the key under which each result was first written (`result_13_13_clause_3` states clause 3
  of result 13.13); `INDEX.md` gives each book result's printed number beside its key.

## Names

File, module and theorem names carry internal order numbers, as in
`MindFormal.A695LearningValue.result_10_17_3_L698`. An order number labels the internal work order a piece came from.
Some modules, comments and docstrings carry the name of an AI model or a role in the working process (a builder, a
reader, a proposer); such a label says where the process recorded it, not by itself which model built a file. Neither
kind of label carries mathematical content, and both are kept as they stand.

## Limits

Lean checks the proofs: each theorem follows from its hypotheses and the definitions, with the three standard axioms.
That each theorem states what the book's clause says is a judgment, made by readers during the work, and the reader's
to make again with `INDEX.md` and the printed text. If you find a statement that falls short of the book's clause,
please [open an issue](https://github.com/anoopmenon9/mindformal/issues) on the repository or write to
anoop@anooprmenon.com. Whether the equations describe minds is a question for experiment. The code was built by AI
models under the author's direction; it is long and does not follow Mathlib's conventions on naming, length or style.

## The papers

The papers built on the book have their own Lean in `papers/`, a second library beside the book's, which is unchanged. A
file is placed there once, when a paper first needs it, under its module name; a later paper reuses it in place. Each
paper has one entry module listing its result files, and a section of `INDEX.md`.

- **Paper 2, *Five Equations, One Mind: A Unified Theory of Attention, Memory, Learning, and Choice*
  (https://doi.org/10.5281/zenodo.24584355):** entry module `papers/Paper2.lean`. After `lake exe cache get`,
  `lake build Paper2` builds paper 2's files and what they import, and nothing else, and
  `lake env lean papers/PrintAxioms.lean` prints the axioms of the theorems its section lists. Its 18 results make 176
  statements: 80 are stated directly by 78 theorems, listed in the index, and 96 follow from those. It adds 200 files
  (40,505 lines) under `papers/` and uses 872 of the book's modules.

## License and citation

The project's code is licensed under the Apache License 2.0 (`LICENSE`). The ported libraries keep their own licenses,
six Apache 2.0 and one MIT (`NOTICE`). Cite the code with `CITATION.cff`; the technical report on the formalization, *A
machine-checked theory of the mind: the Lean formalization of One Mind*, is cited separately
(https://doi.org/10.5281/zenodo.24584351).
