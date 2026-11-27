import MindFormal.Example.Overlap.Priming
import MindFormal.Run.PhaseInputs
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! 05.10's prescribed finite calendar as an actual causal world. Input
switches use fixed times; native IV/V and the full III writer remain live. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def elapsed (ss : List Stage) : ℝ := (ss.map Stage.duration).sum
def calendarBound (ss : List Stage) : ℝ := (ss.map (fun s ↦ ‖s.input‖)).sum

/-- A stage retains its value at the right endpoint. The next value is
received immediately afterward, so integral equations need no endpoint edit. -/
def calendarInput : List Stage → ℝ → Fin 18 → ℝ
  | [], _ => 0
  | s::ss, t => if t ≤ s.duration then s.input else calendarInput ss (t-s.duration)

theorem calendar_measurable (ss : List Stage) : Measurable (calendarInput ss) := by
  induction ss with
  | nil => exact measurable_const
  | cons s ss ih =>
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (ih.comp (measurable_id.sub_const s.duration))

theorem calendar_bound_nonnegative (ss : List Stage) : 0 ≤ calendarBound ss := by
  exact List.sum_nonneg (by intro x hx; obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)

theorem calendar_bounded (ss : List Stage) (t : ℝ) : ‖calendarInput ss t‖ ≤ calendarBound ss := by
  induction ss generalizing t with
  | nil => simp [calendarInput,calendarBound]
  | cons s ss ih =>
    simp only [calendarInput,calendarBound,List.map_cons,List.sum_cons]
    split_ifs with ht
    · have := calendar_bound_nonnegative ss
      change 0 ≤ (ss.map (fun s ↦ ‖s.input‖)).sum at this
      linarith
    · exact (ih _).trans (le_add_of_nonneg_left (norm_nonneg s.input))

theorem calendar_nonnegative (ss : List Stage)
    (hs : ∀ s ∈ ss, ∀ i, 0 ≤ s.input i) (t : ℝ) (i : Fin 18) :
    0 ≤ calendarInput ss t i := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih =>
    dsimp only [calendarInput]
    split_ifs
    · exact hs s (List.mem_cons_self) i
    · exact ih (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs')) _

theorem elapsed_nonnegative (ss : List Stage) (hs : ∀ s ∈ ss, 0 ≤ s.duration) :
    0 ≤ elapsed ss := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hx
  exact hs s hs'

/-- The exact input on any declared stage of the original calendar. -/
theorem calendar_at_stage (pre post : List Stage) (s : Stage)
    (hpre : ∀ r ∈ pre, 0 ≤ r.duration) (t : ℝ)
    (ht : t ∈ Ioc (elapsed pre) (elapsed pre+s.duration)) :
    calendarInput (pre++s::post) t = s.input := by
  induction pre generalizing t with
  | nil =>
    simp only [elapsed,List.map_nil,List.sum_nil,zero_add] at ht
    simp [calendarInput,ht.2]
  | cons r pre ih =>
    have hn := elapsed_nonnegative pre (fun r hr ↦ hpre r (List.mem_cons_of_mem _ hr))
    have he : elapsed (r::pre) = r.duration+elapsed pre := by simp [elapsed]
    rw [he] at ht
    have htr : ¬t ≤ r.duration := by linarith [ht.1]
    simp only [List.cons_append,calendarInput,ite_eq_right htr]
    apply ih (fun r hr ↦ hpre r (List.mem_cons_of_mem _ hr))
    constructor <;> linarith [ht.1,ht.2]

theorem calendar_after (ss : List Stage) (hs : ∀ s ∈ ss, 0 ≤ s.duration)
    {t : ℝ} (ht : elapsed ss < t) :
    calendarInput ss t = 0 := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih =>
    have he : elapsed (s::ss) = s.duration+elapsed ss := by simp [elapsed]
    rw [he] at ht
    dsimp only [calendarInput]
    split_ifs with hts
    · have hn := elapsed_nonnegative ss (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))
      exact False.elim (by linarith)
    · exact ih (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs')) (by linarith)

variable {Ω : Type*} [MeasurableSpace Ω]

def calendarWorld (ss : List Stage) (hs : ∀ s ∈ ss, ∀ i, 0 ≤ s.input i)
    (e : ℝ) (G : EquationGround Ω Sources) :
    ConstructedWorld (mind e) G where
  world := fun t _ _ ↦ calendarInput ss t
  causal := {
    joint := (calendar_measurable ss).comp
      (measurable_coe_nnreal_real.comp measurable_fst.fst)
    history_progressive := fun _ ↦ (calendar_measurable ss).comp
      (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst))
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨calendarBound ss,calendar_bound_nonnegative _,fun t _ ↦ calendar_bounded _ t⟩ }
  nonnegative := fun _ _ _ t _ i ↦ calendar_nonnegative ss hs t i
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (by
    simp [mind,base,RationalMind.toInstance,CoholdingExample.rationalData]))

def teachingWorld (B : Bank) (e : ℝ) (G : EquationGround Ω Sources) :
    ConstructedWorld (mind e) G :=
  calendarWorld (training B) (fun s hs ↦ (training_stage_positive B s hs).2) e G

end
end MindFormal.OverlapSource
