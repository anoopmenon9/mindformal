import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace
set_option linter.style.header false
set_option linter.style.whitespace false

/-! TC7's probability accounting after opposite first native records
have been proved. This does not construct those records or their common
event. It is entry-only support for 04.33 paragraph 7. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Correctness is the external label 1, applied to the first retained
native V record. It is absent from the instance and its equations. -/
def tc7Correct (E : StateExperiment Ω 6 1 Unit Unit Unit) (H : ℝ≥0) : Set Ω :=
  {ω | (E.supportRecord H false 0 ω).2 = Sum.inl 1}

theorem tc7Correct_measurable (E : StateExperiment Ω 6 1 Unit Unit Unit) (H : ℝ≥0) :
    MeasurableSet (tc7Correct E H) := by
  exact ((E.support_record_measurable H false 0).snd) (measurableSet_singleton _)

/-- E: opposite first native labels on the same measurable event, of
the displayed paid mass. P: same primitive ground. The two accuracy
bounds and their positive loss follow without independence. This is a
conditional assembly fact, not the existential TC7 reversal. -/
theorem tc7_pair_accuracy
    (stop cont : StateExperiment Ω 6 1 Unit Unit Unit)
    (hground : stop.ground = cont.ground) (H : ℝ≥0)
    (B : Set Ω) (hB : MeasurableSet B) {ε : ℝ} (hε : ε < 1/2)
    (hprice : 1-ε ≤ stop.ground.μ.real B)
    (hrecords : ∀ ω ∈ B,
      (stop.supportRecord H false 0 ω).2 = Sum.inl 1 ∧
      (cont.supportRecord H false 0 ω).2 = Sum.inl 0) :
    1-ε ≤ stop.ground.μ.real (tc7Correct stop H) ∧
    cont.ground.μ.real (tc7Correct cont H) ≤ ε ∧
    1-2*ε ≤ stop.ground.μ.real (tc7Correct stop H)-
      cont.ground.μ.real (tc7Correct cont H) ∧
    0 < stop.ground.μ.real (tc7Correct stop H)-
      cont.ground.μ.real (tc7Correct cont H) := by
  let := stop.ground.probability
  have hs : B ⊆ tc7Correct stop H := fun ω hω ↦ (hrecords ω hω).1
  have hc : tc7Correct cont H ⊆ Bᶜ := by
    intro ω hc hω
    have he := (hrecords ω hω).2
    change (cont.supportRecord H false 0 ω).2 = Sum.inl 1 at hc
    rw [he] at hc
    have hi : (0:Fin 6) = 1 := Sum.inl.inj hc
    norm_num at hi
  have hstop := hprice.trans (measureReal_mono hs)
  have hcont : stop.ground.μ.real (tc7Correct cont H) ≤ ε := by
    have hm := measureReal_mono (μ := stop.ground.μ) hc
    rw [measureReal_compl hB] at hm
    have hu : stop.ground.μ.real univ = 1 := by simp
    linarith
  rw [hground] at hcont
  refine ⟨hstop,hcont,by linarith,by linarith⟩

end
end MindFormal.OmissionTests
