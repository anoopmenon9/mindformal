import MindFormal.Example.CompanionExchange.Primitives

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev PairSource := Fin 2 × Source

def pairData (a : Fin 2) : RationalMind 4 2 Unit Unit PairSource :=
  { ReceiptTiming.data with
    loading := fun c j ↦ if j.1 = a then loading c j.2 else 0 }

theorem pairData_admitted (a : Fin 2) : (pairData a).Admissible := by
  refine { ReceiptTiming.data_admissible with
    activity_noise := ?_, relation_noise := ?_, value_noise := ?_, trace_noise := ?_ }
  · intro i
    exact ⟨(a, .inr (.inl i)), by simp [pairData, loading]⟩
  · intro i j
    exact ⟨(a, .inl (i,j)), by simp [pairData, loading]⟩
  · intro i t
    exact ⟨0, (a, .inr (.inr (i,0,t))), by simp [pairData, loading]⟩
  · intro i l j
    simp [pairData, loading]

/-- Each person uses its own 28 sources on the common 56-source ground. -/
def pairMind (a : Fin 2) (ε : ℝ) : EquationInstance 4 2 Unit Unit PairSource :=
  { exchangeMind ε with
    amplitude := fun _ c j ↦ ε * ((pairData a).loading c j : ℝ) }

theorem pairAdmission (a : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    InstanceAdmission (pairMind a ε) := by
  have hn := (pairData a).admission (pairData_admitted a) hε
  exact { exchangeAdmission hε with
    amplitude_lipschitz := hn.amplitude_lipschitz
    amplitude_growth := hn.amplitude_growth
    activity_amplitude_bounded := hn.activity_amplitude_bounded
    activity_noise_present := hn.activity_noise_present
    relation_noise_present := hn.relation_noise_present
    value_noise_present := hn.value_noise_present
    trace_noise_zero := hn.trace_noise_zero }

def pairNoise (a : Fin 2) (ε : ℝ) : ConstantInstanceNoise (pairMind a ε) :=
  ⟨fun c j ↦ ε * ((pairData a).loading c j : ℝ), fun _ ↦ rfl⟩

theorem pairDrift (a : Fin 2) (ε : ℝ) :
    (pairMind a ε).drift = (ReceiptTiming.mind ε).drift := rfl

theorem pair_source_count : Fintype.card PairSource = 56 := by
  simp [PairSource]

end
end MindFormal.CompanionExchange
