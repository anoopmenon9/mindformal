import MindFormal.Run.A784CutWellPosed.Unique
import MindFormal.Chapters.Ch07.A784CutWellPosed.LessonOrder
set_option linter.style.header false

/-! # The strong native run started from complete entering information, its causality across
worlds, and the causal step (ORDER L784)

**Takes.** A ground with the usual conditions (every null set known at time zero, a
right-continuous filtration) carrying finitely many independent Brownian sources; any complete
native experiment on it (`CompleteExperiment`, `FloorOnly`: activity reflected at zero only, links
and values unbounded), read for its complete entering information: every mind's state, both
remaining releases and the live pulses; any admissible exogenous program (`Admissible`:
measurable, bounded on finite horizons, nonnegative, zero off the sensed contents).

**Provides (proved).**
* Existence (`programRun`, `runOf`, `Builder.complete`): from that complete entering information,
  under the program, the canonical constructed native group continuation is a complete native
  experiment with only the activity floor, its world the program; at every finite stopping time
  its continuation is a native continuation from the cut (`actual_cutNative`).
* Causality of the construction in its world (`canonical_cross`, `programRun_cross`): runs under
  two programs that read the same before `S` have the same paths through `S`.
* Identification (`identify`, `identify_from`): a complete experiment whose world is a program,
  given the restart coupling of its own world from time zero, has the paths of the constructed
  run of its complete entering information; so two such experiments entering alike, whose
  programs read the same before `S`, agree through `S` (`experiments_cross`).
* The causal step (`constant_step`, `constant_step_of_coupling`): a program holding the input `v`
  on `[c, c + ℓ)` carries the law of the complete information from `c` to `c + ℓ` by the
  constant-input kernel of `v` over `ℓ` (`constKernel`, the Wiener law pushed through the restart
  coupling of the world emitting `v` forever), whatever it does elsewhere.
* RC4.3 (`lesson_order`).

**Proved scope.** Every admitted mind of EQUATIONS in a finite group, every entering state (no
moment), both clocks, every admissible program. The restart couplings (`WellPosed`) are the
printed hypothesis of the restart contract, kept as hypotheses. -/
