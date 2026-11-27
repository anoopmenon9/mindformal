import Mathlib.Probability.Independence.ZeroOne

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- A nondegenerate initial bit cannot be measurably recovered from
independent innovations. The contradiction is independence of the bit from
itself, which would force its two-valued event to have mass zero or one. -/
theorem independent_bit_not_recoverable {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (source : Ω → X) (bit : Ω → Bool)
    (hb : Measurable bit)
    (hi : IndepFun source bit μ)
    (hp : μ {ω | bit ω = true} ≠ 0 ∧ μ {ω | bit ω = false} ≠ 0) :
    ¬ ∃ recover : X → Bool, Measurable recover ∧ bit =ᵐ[μ] recover ∘ source := by
  rintro ⟨recover,hm,he⟩
  have hr := hi.comp hm measurable_id
  have hh : IndepFun bit bit μ := hr.congr he.symm (Filter.EventuallyEq.refl ..)
  have hs : IndepSet (bit ⁻¹' {true}) (bit ⁻¹' {true}) μ :=
    (indepFun_iff_indepSet_preimage hb hb).mp hh _ _
      (measurableSet_singleton true) (measurableSet_singleton true)
  have hz := measure_eq_zero_or_one_of_indepSet_self hs
  change μ {ω | bit ω = true} = 0 ∨ μ {ω | bit ω = true} = 1 at hz
  rcases hz with hz | hz
  · exact hp.1 hz
  · have hc : {ω | bit ω = true}ᶜ = {ω | bit ω = false} := by
      ext ω
      cases bit ω <;> simp
    have hnull : μ {ω | bit ω = true}ᶜ = 0 := by
      have hmeas : MeasurableSet {ω | bit ω = true} := by
        simpa only [Set.preimage,Set.mem_singleton_iff] using
          (measurableSet_singleton true).preimage hb
      rw [measure_compl (μ := μ) hmeas (measure_ne_top _ _),
        measure_univ,hz,tsub_self]
    rw [hc] at hnull
    exact hp.2 hnull

end
end MindFormal.A876HistoryRepair
