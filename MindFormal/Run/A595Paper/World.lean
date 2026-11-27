import MindFormal.Tools.A595Paper.LocalTape
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.Ground

set_option linter.style.header false

/-!
The persistent paper world for F3. It takes a fixed initial tape, a finite
port-to-command projection, and a finite port-to-local-pattern projection.
Every actual received output executes its literal local command. Sensing
compares only the resulting three-square view with the prepared pattern of
each content. The world never sees a program, an address, a desired bit, or
the neural state. D10 restricts the received record to the strict past.

A consumer fixes its glyph alphabet (including annotation tracks), the two
projections, and the initial finite paper. This module constructs the legal
bounded causal world for every finite record, including erroneous records.
Native command production and interpreter correctness are separate proofs;
neither is silently supplied here as a successful command stream.
-/
namespace MindFormal.A595Paper
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ : Type*} {N : ℕ}

def receive (decode : Fin N → Command Γ) (s : Tape Γ) : Fin N ⊕ Unit → Tape Γ
  | .inl i => s.apply (decode i)
  | .inr _ => s

def labelsState (initial : Tape Γ) (decode : Fin N → Command Γ)
    {k : ℕ} (labels : Fin k → Fin N ⊕ Unit) : Tape Γ :=
  (List.ofFn labels).foldl (receive decode) initial

def prefixLabels (h : FiniteActionHistory (Fin N)) (k : ℕ) : Fin k → Fin N ⊕ Unit :=
  fun j ↦ (h.val j.val).2

def historyState (initial : Tape Γ) (decode : Fin N → Command Γ)
    (h : FiniteActionHistory (Fin N)) : Tape Γ :=
  labelsState initial decode (prefixLabels h (RetainedClock.nextIndex h))

/-- Only a content's local pattern is sensed. Its command is used exclusively
when a recorded native output selects that content. -/
def observation (pattern : Fin N → Option (View Γ)) (background : ℝ)
    (s : Tape Γ) (i : Fin N) : ℝ :=
  if pattern i = some s.view then 1 else background

theorem observation_bounds (pattern : Fin N → Option (View Γ))
    {background : ℝ} (hb : background ∈ Icc (0 : ℝ) 1) (s : Tape Γ) (i : Fin N) :
    observation pattern background s i ∈ Icc (0 : ℝ) 1 := by
  unfold observation
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hb

theorem observation_local (pattern : Fin N → Option (View Γ)) (background : ℝ)
    (s t : Tape Γ) (hview : s.view = t.view) :
    observation pattern background s = observation pattern background t := by
  funext i
  simp only [observation, hview]

def observed (initial : Tape Γ) (decode : Fin N → Command Γ)
    (pattern : Fin N → Option (View Γ)) (background : ℝ)
    (h : FiniteActionHistory (Fin N)) : Fin N → ℝ :=
  observation pattern background (historyState initial decode h)

/-- Each finite record length has finitely many label sequences. Thus the
observation is measurable even though the persistent tape has no fixed size. -/
theorem observed_measurable (initial : Tape Γ) (decode : Fin N → Command Γ)
    (pattern : Fin N → Option (View Γ)) (background : ℝ) :
    Measurable (observed initial decode pattern background) := by
  have hp : Measurable (fun p : ℕ × FiniteActionHistory (Fin N) ↦
      observation pattern background (labelsState initial decode (prefixLabels p.2 p.1))) := by
    apply measurable_from_prod_countable_right
    intro k
    have hl : Measurable (fun h : FiniteActionHistory (Fin N) ↦ prefixLabels h k) := by
      apply Measurable.of_eval
      intro j
      exact ((measurable_pi_apply j.val).comp measurable_subtype_coe).snd
    have hr : Measurable (fun labels : Fin k → Fin N ⊕ Unit ↦
        observation pattern background (labelsState initial decode labels)) :=
      measurable_of_finite _
    exact hr.comp hl
  exact hp.comp (RetainedClock.nextIndex_measurable.prodMk measurable_id)

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A literal paper world, admitted for all finite action histories. The
finite neural repertoire supplies both projections; the world merely applies
commands and displays the local view with raw sensory strength at most one. -/
def world (I : EquationInstance N n T Λ J) (G : EquationGround Ω J)
    (sensed : I.sensed = Finset.univ)
    (initial : Tape Γ) (decode : Fin N → Command Γ)
    (pattern : Fin N → Option (View Γ)) (background : ℝ)
    (hb : background ∈ Icc (0 : ℝ) 1) : ConstructedWorld I G where
  world := fun _ h _ ↦ observed initial decode pattern background h
  causal := {
    joint := (observed_measurable initial decode pattern background).comp
      (actionPast_measurable.comp
        ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd)))
    history_progressive := fun _ ↦
      (observed_measurable initial decode pattern background).comp
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd)))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨1, zero_le_one, fun t _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        change ‖observation pattern background (historyState initial decode (actionPast t h)) i‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (observation_bounds pattern hb _ i).1]
        exact (observation_bounds pattern hb _ i).2⟩ }
  nonnegative := fun _ h _ t _ i ↦
    (observation_bounds pattern hb (historyState initial decode (actionPast t h)) i).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (sensed.symm ▸ Finset.mem_univ i))

end
end MindFormal.A595Paper
