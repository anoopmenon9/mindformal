import MindFormal.Chapters.Ch07.A775KilledProbe.Contrasts
set_option linter.style.header false

/-! # G13 — complete-history killed-probe operators (ORDER L775)

**Takes.** Any complete native experiment on EQUATIONS' mind (`CompleteExperiment`: finitely many
original Brownian sources on one filtration, the run's own paths with every writer, value, trace,
pool term and native IV/V event, both clock records; activity reflected at zero only, links and
values unbounded, `FloorOnly`) whose world is an exogenous program `u` (`Exogenous`: at every
calendar time it emits `u t` whatever the acts and the sample; the episode, gap, delay and probe
inputs, piecewise constant or not). A history: segment durations from time zero
(`ExogenousHistory`, boundaries `boundary`), the delay its last segment, the probe onset its end.
For every segment and every probe, the restart's measurably pathwise well-posed coupling for the
world from that boundary on, read over the segment (L759's `WellPosed`, L764's fixed-duration
instrument), the printed hypothesis of the restart contract, kept as a hypothesis.

**Provides (proved).**
* The complete segment kernel (`segment`): fresh innovations with the standard Wiener law of the
  finite source set, then the coupling's response; explicitly the Wiener probability of the
  innovation paths whose response lands in a set (`segment_apply`). Given everything at the
  boundary it is the conditional law of the complete continuation record and of the complete
  information at the segment's end, read at the actual complete information (`segment_edge`);
  hence the law step and every bounded read on every event known at the boundary
  (`segment_step`, `segment_setIntegral`).
* The history's factors (`ExogenousHistory.factor`, each the history's own complete transition
  over its segment) carry the complete entering law to the law at every boundary
  (`history_law`).
* The probe killed at first target awareness (`killed`, `hitTransition`, `success = 1 - Q 1`); its
  record event is L760's recall read (`cut_hit`); killed plus hit is the probe's state marginal.
  The recall read given everything at the onset is `1 - Q 1` at the actual complete information
  (`recall_conditional`), one almost surely on an initially aware target (`success_aware`).
* RC1.3 (`recall_product`), RC1.5 (`second_recall`, with `test_write`), RC1.10
  (`cue_contribution`, `noCue_arm`), RC1.7 (`spacing_change`, `factor_congr`,
  `spacing_term_zero`), and the abstract product algebra (`pushUpTo`, `actUpTo`,
  `integral_actUpTo`, `telescope`).

**Proved scope.** Every admitted mind of EQUATIONS with its complete native run and an exogenous
world, every finite history of segments, every probe onset, duration, target and level, any
activity loading. Nothing is conditioned on a future success; no write, trace, value or native
event is removed; the killed transition keeps every coordinate moving on the paths with no hit.

**Instantiation.** A consumer supplies its experiment with `FloorOnly` and `Exogenous`, the
history's durations with a coupling for each segment, and a coupling for each probe; it reads
off the recall probability, its conditional form, and the contrasts.

**Not provided.** A factor here is the complete transition of the history from its boundary on.
That it equals the constant-input transition `K_u(ℓ)` of its segment alone (so that two histories
share their episode factors, the gap factors form a semigroup in the gap, and two lessons have one
operator each in either order) is the causality of the native run in its input: two native
continuations from one boundary with the same complete information and original sources, whose
inputs agree on the segment, agree on it. That is general strong uniqueness of the native run
(02.12's G01), which no installed contract supplies. -/
