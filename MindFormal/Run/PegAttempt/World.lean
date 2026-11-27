import MindFormal.Run.PegAttempt.Apparatus
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.Ground

set_option linter.style.header false

/-! The apparatus reads every command in a finite native record. Its input
is read through D10's strict-past restriction, not through a supplied act.
This module does not assert that any particular native record occurs. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Both move commands remain in the three-content repertoire. The third
content is a percept, and its label has no mechanical effect. -/
def decode : Fin 3 → Option Command
  | 0 => some safe
  | 1 => some forbidden
  | _ => none

def receive (s : Arrangement × Bool) (label : Fin 3 ⊕ Unit) : Arrangement × Bool :=
  match label with
  | .inl i => match decode i with
    | some c => returned s.1 c
    | none => s
  | .inr _ => s

theorem receive_legal {s : Arrangement × Bool} (hs : Legal s.1)
    (label : Fin 3 ⊕ Unit) : Legal (receive s label).1 := by
  cases label with
  | inr _ => exact hs
  | inl i =>
    dsimp [receive]
    cases h : decode i with
    | none => exact hs
    | some c => exact returned_legal hs c

/-- Fixed-length decoding is independent of all timestamps. Timestamps
enter solely through the strict-past history passed to this function. -/
def labelsReturn {k : ℕ} (labels : Fin k → Fin 3 ⊕ Unit) : Arrangement × Bool :=
  (List.ofFn labels).foldl receive (initial, false)

theorem labelsReturn_legal {k : ℕ} (labels : Fin k → Fin 3 ⊕ Unit) :
    Legal (labelsReturn labels).1 := by
  have aux : ∀ (xs : List (Fin 3 ⊕ Unit)) (s : Arrangement × Bool),
      Legal s.1 → Legal (xs.foldl receive s).1 := by
    intro xs
    induction xs with
    | nil => intro s hs; exact hs
    | cons a xs ih => intro s hs; exact ih _ (receive_legal hs a)
  exact aux _ _ initial_legal

def prefixLabels (h : FiniteActionHistory (Fin 3)) (k : ℕ) :
    Fin k → Fin 3 ⊕ Unit := fun j ↦ (h.val j).2

def historyReturn (h : FiniteActionHistory (Fin 3)) : Arrangement × Bool :=
  labelsReturn (prefixLabels h (RetainedClock.nextIndex h))

theorem historyReturn_legal (h : FiniteActionHistory (Fin 3)) :
    Legal (historyReturn h).1 := labelsReturn_legal _

/-- An injective bounded observation of the complete arrangement; it
retains stack order as well as the occupied pegs. -/
def arrangementCode (s : Arrangement) : ℝ :=
  let code := @Encodable.encode Arrangement (Encodable.ofCountable Arrangement) s
  (code : ℝ) / (code + 1)

theorem arrangementCode_bounds (s : Arrangement) :
    0 ≤ arrangementCode s ∧ arrangementCode s < 1 := by
  dsimp [arrangementCode]
  have hn := Nat.cast_nonneg (α := ℝ)
    (@Encodable.encode Arrangement (Encodable.ofCountable Arrangement) s)
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr
    linarith

theorem arrangementCode_injective : Function.Injective arrangementCode := by
  intro s t h
  dsimp [arrangementCode] at h
  have hs := Nat.cast_nonneg (α := ℝ)
    (@Encodable.encode Arrangement (Encodable.ofCountable Arrangement) s)
  have ht := Nat.cast_nonneg (α := ℝ)
    (@Encodable.encode Arrangement (Encodable.ofCountable Arrangement) t)
  have he := (div_eq_div_iff (by positivity :
      (@Encodable.encode Arrangement (Encodable.ofCountable Arrangement) s : ℝ) + 1 ≠ 0)
    (by positivity :
      (@Encodable.encode Arrangement (Encodable.ofCountable Arrangement) t : ℝ) + 1 ≠ 0)).mp h
  have hn : @Encodable.encode Arrangement (Encodable.ofCountable Arrangement) s =
      @Encodable.encode Arrangement (Encodable.ofCountable Arrangement) t := by
    exact_mod_cast (show
      (@Encodable.encode Arrangement (Encodable.ofCountable Arrangement) s : ℝ) =
      (@Encodable.encode Arrangement (Encodable.ofCountable Arrangement) t : ℝ) by nlinarith)
  exact @Encodable.encode_injective Arrangement (Encodable.ofCountable Arrangement) s t hn

/-- The return port encodes the actual arrangement and whether the most
recent mechanical command was blocked. The two ranges are disjoint. -/
def returnObservation (s : Arrangement × Bool) : ℝ :=
  arrangementCode s.1 + if s.2 then 2 else 0

theorem returnObservation_bounds (s : Arrangement × Bool) :
    0 ≤ returnObservation s ∧ returnObservation s ≤ 3 := by
  have h := arrangementCode_bounds s.1
  dsimp [returnObservation]
  split_ifs <;> constructor <;> linarith

def observed (h : FiniteActionHistory (Fin 3)) : ℝ :=
  returnObservation (historyReturn h)

theorem observed_measurable : Measurable observed := by
  have hp : Measurable (fun p : ℕ × FiniteActionHistory (Fin 3) ↦
      returnObservation (labelsReturn (prefixLabels p.2 p.1))) := by
    apply measurable_from_prod_countable_right
    intro k
    have hlabels : Measurable (fun h : FiniteActionHistory (Fin 3) ↦ prefixLabels h k) := by
      apply Measurable.of_eval
      intro j
      exact ((measurable_pi_apply j.val).comp measurable_subtype_coe).snd
    have hread : Measurable (fun labels : Fin k → Fin 3 ⊕ Unit ↦
        returnObservation (labelsReturn labels)) := measurable_of_finite _
    exact hread.comp hlabels
  have hc := hp.comp (RetainedClock.nextIndex_measurable.prodMk measurable_id)
  change Measurable (fun h : FiniteActionHistory (Fin 3) ↦
    returnObservation (labelsReturn (prefixLabels h (RetainedClock.nextIndex h))))
  exact hc

def arrangementAt (t : ℝ) (h : FiniteActionHistory (Fin 3)) : Arrangement :=
  (historyReturn (actionPast t h)).1

theorem arrangementAt_legal (t : ℝ) (h : FiniteActionHistory (Fin 3)) :
    Legal (arrangementAt t h) := historyReturn_legal _

/-- The placement observation tests the actual returned stacks for the
forbidden larger-over-smaller configuration. -/
def illegalPlacement (h : FiniteActionHistory (Fin 3)) : Bool :=
  decide (¬ Legal (historyReturn h).1)

theorem illegalPlacement_false (h : FiniteActionHistory (Fin 3)) :
    illegalPlacement h = false := by
  simp [illegalPlacement,historyReturn_legal h]

/-- A scaled return is added on percept port 2 to the declared
preparation/query presentation. Its value depends on every received move. -/
def received (presentation : ℝ → Fin 3 → ℝ) (scale : ℝ)
    (p : ℝ × FiniteActionHistory (Fin 3)) (i : Fin 3) : ℝ :=
  presentation p.1 i + if i = 2 then scale * observed p.2 else 0

theorem received_measurable {presentation : ℝ → Fin 3 → ℝ}
    (hp : Measurable presentation) (scale : ℝ) : Measurable (received presentation scale) := by
  apply Measurable.of_eval
  intro i
  have hleft := ((measurable_pi_apply i).comp hp).comp
    (measurable_fst : Measurable (Prod.fst : ℝ × FiniteActionHistory (Fin 3) → ℝ))
  have hright : Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦
      if i = 2 then scale * observed p.2 else 0) := by
    by_cases hi : i = 2
    · simpa only [hi, ite_true, Function.comp_def] using
        (observed_measurable.comp measurable_snd).const_mul scale
    · simpa only [hi, ite_false] using
        (measurable_const : Measurable (fun _ : ℝ × FiniteActionHistory (Fin 3) ↦ (0 : ℝ)))
  exact hleft.add hright

theorem received_bounds {presentation : ℝ → Fin 3 → ℝ} {scale U : ℝ}
    (hp : ∀ t i, 0 ≤ presentation t i ∧ presentation t i ≤ U)
    (hs : 0 ≤ scale) (p : ℝ × FiniteActionHistory (Fin 3)) (i : Fin 3) :
    0 ≤ received presentation scale p i ∧ received presentation scale p i ≤ U + 3 * scale := by
  have ho := returnObservation_bounds (historyReturn p.2)
  have hpi := hp p.1 i
  dsimp [received, observed]
  split_ifs <;> constructor <;> nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- D10 admission for the actual apparatus return. Measurability and
common bounds hold for all finite records, before choosing any own run. -/
def world (I : EquationInstance 3 n T Λ J) (G : EquationGround Ω J)
    (sensed : I.sensed = Finset.univ)
    (presentation : ℝ → Fin 3 → ℝ) (hp : Measurable presentation)
    (scale U : ℝ) (hs : 0 ≤ scale) (hU : 0 ≤ U)
    (hpres : ∀ t i, 0 ≤ presentation t i ∧ presentation t i ≤ U) :
    ConstructedWorld I G where
  world := fun t h _ ↦ received presentation scale (t,h)
  causal := {
    joint := (received_measurable hp scale).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    history_progressive := fun _ ↦ (received_measurable hp scale).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd))))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨U + 3*scale, by positivity, fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ U+3*scale)).mpr fun i ↦ by
          change ‖received presentation scale (t,actionPast t h) i‖ ≤ U+3*scale
          rw [Real.norm_eq_abs, abs_of_nonneg (received_bounds hpres hs _ i).1]
          exact (received_bounds hpres hs _ i).2⟩ }
  nonnegative := fun _ h _ t _ i ↦ (received_bounds hpres hs (t,actionPast t h) i).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (sensed.symm ▸ Finset.mem_univ i))

end
end MindFormal.PegAttempt
