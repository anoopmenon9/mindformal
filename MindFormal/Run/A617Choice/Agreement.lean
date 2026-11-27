import MindFormal.Run.GroupsWorld.CompleteRecord

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω Ω' A J : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {μ' : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ}
  {ℱ' : Filtration ℝ≥0 mΩ'}

/-- The complete state continuation from the chosen cut, with both entering
native refractory clocks. Earlier histories may enter through these data,
the moving state, unfinished pulse and actual future received input. No
response, price or desired winner is part of this observation. -/
def continuationObservation (r : ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (H : ℝ≥0) (ω : Ω) :=
  (r.release a ω, processPath (r.continuous a) H ω)

theorem continuationObservation_measurable (r : ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (H : ℝ≥0) : Measurable (continuationObservation r a H) :=
  ((r.release_measurable a).mono (ℱ.le 0) le_rfl).prodMk
    ((measurable_processPath (r.adapted a) (r.continuous a) H).mono (ℱ.le H) le_rfl)

/-- Matching the complete continuation law, both clocks and actual reads
gives the complete pair of native timed record laws, including every
repeated query, tie and deferral. This consumes the original record map. -/
theorem continuation_record_law (r : ObservedContinuation μ ℱ A N n V Λ J)
    (r' : ObservedContinuation μ' ℱ' A N n V Λ J) (a : A) (H : ℝ≥0)
    (hreads : (r'.member a).reads = (r.member a).reads)
    (hpause : (r'.member a).pause = (r.member a).pause)
    (hlaw : μ.map (continuationObservation r a H) =
      μ'.map (continuationObservation r' a H)) :
    μ.map (fun ω ↦ r.records H ω a) = μ'.map (fun ω ↦ r'.records H ω a) := by
  let statistic := fun p : (Bool → ℝ≥0) ×
      C(HorizonTime (H : ℝ), MindState (Fin (N a)) (n a) (V a) (Λ a)) ↦
    carriedPathRecords (r.member a).reads (r.member a).pause (r.pause_positive a)
      p.1 H.coe_nonneg p.2
  have hm : Measurable statistic :=
    Measurable.of_eval fun c ↦
      (measurable_carriedPathRecord (r.member a).reads (r.member a).pause
        (r.pause_positive a) H.coe_nonneg Prod.fst measurable_fst measurable_snd c).subtype_mk
  have ha : statistic ∘ continuationObservation r a H = fun ω ↦ r.records H ω a := rfl
  have hb : statistic ∘ continuationObservation r' a H = fun ω ↦ r'.records H ω a := by
    funext ω
    simp only [statistic, continuationObservation, Function.comp_apply,
      ObservedContinuation.records, carriedProcRecords, hreads]
    congr 1
    exact hpause.symm
  rw [ ← ha, ← hb, ← Measure.map_map hm (continuationObservation_measurable r a H),
    ← Measure.map_map hm (continuationObservation_measurable r' a H), hlaw]

end
end MindFormal.A617Choice
