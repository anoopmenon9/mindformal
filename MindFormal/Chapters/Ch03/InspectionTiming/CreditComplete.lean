import MindFormal.Chapters.Ch03.InspectionTiming.CreditNative
import MindFormal.Example.InspectionTiming.CreditAspiration

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Source-compatible finite counterpairs for SF1 paragraphs 4–5.
Each search outcome has both aspiration directions, according to its actual
credit carrier. The reward example also lowers the positive activity need. -/
namespace MindFormal.InspectionTiming.Credit
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem counterpair (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (success : Bool) :
    ∀ candidate : Bool, ∃ good : Set Ω, MeasurableSet good ∧
      0<B.μ.real good ∧ 1-56*Real.exp (-5000000000)≤B.μ.real good ∧
      ∀ ω∈good,
        ((((experiment B hB success candidate).supportHistory ω).native (1/100) true).search
          0).event=
          some (0,3) ∧
        (if success then
          ((((experiment B hB success candidate).supportHistory ω).native (1/100) false).search
            0).event=
            some (0,0)
        else
          ((((experiment B hB success candidate).supportHistory ω).native (1/100) false).search
            0).event=
            none) ∧
        (if candidate then
          probeAspiration (((experiment B hB success candidate).supportHistory ω).state (1/100))<
            probeAspiration (start success candidate).val
        else
          probeAspiration (start success candidate).val<
            probeAspiration (((experiment B hB success candidate).supportHistory ω).state
              (1/100))) := by
  intro candidate
  obtain ⟨good,hgm,hp,hg⟩ := noise_event B hB success candidate
  refine ⟨good,hgm,noise_price_positive.trans_le hp,hp,?_⟩
  intro ω hω
  obtain ⟨hok,hn⟩ := hg ω hω
  refine ⟨native_focus B hB success candidate ω,?_,
    aspiration_direction B hB success candidate ω hok hn⟩
  cases success
  · exact native_failure B hB candidate ω hok hn
  · exact native_success B hB candidate ω

def activityRequirement (s : MindState (Fin 4) 2 Unit Unit) : ℝ :=
  2/5-(mindValue s 0 0 ()-mindValue s 0 1 ())

theorem rewarded_candidate (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    ∃ good : Set Ω, MeasurableSet good ∧ 0<B.μ.real good ∧
      ∀ ω∈good,
        ((((experiment B hB true true).supportHistory ω).native (1/100) false).search 0).event=
          some (0,0) ∧
        ((((experiment B hB true true).supportHistory ω).native (1/100) true).search 0).event=
          some (0,3) ∧
        (∀ t∈Ioc (0:ℝ) (1/100), ((experiment B hB true true).supportHistory ω).input t=
          returnVector (.inl 0)) ∧
        0<activityRequirement (((experiment B hB true true).supportHistory ω).state (1/100)) ∧
        activityRequirement (((experiment B hB true true).supportHistory ω).state (1/100))<
          activityRequirement (start true true).val ∧
        probeAspiration (((experiment B hB true true).supportHistory ω).state (1/100))<
          probeAspiration (start true true).val := by
  obtain ⟨good,hgm,hp,hg⟩ := noise_event B hB true true
  refine ⟨good,hgm,noise_price_positive.trans_le hp,?_⟩
  intro ω hω
  obtain ⟨hok,hn⟩ := hg ω hω
  have hv := (run_box B hB true true ω hok hn (1/100) (by norm_num)).2.1
  have h0 := hv 0 0 ()
  have h1 := hv 0 1 ()
  have hc := (credited_value B hB true true ω hok hn).2
  have ha := aspiration_direction B hB true true ω hok hn
  refine ⟨native_success B hB true ω,native_focus B hB true true ω,
    fun t ht ↦ success_return B hB true ω hok ht,?_,?_,ha⟩
  · dsimp [activityRequirement]
    norm_num [valueBudget,allowance] at h0 h1
    linarith [(abs_le.mp h0).2,(abs_le.mp h1).1]
  · dsimp [activityRequirement]
    simp only [sub_self,sub_zero]
    change 1/100000 < mindValue (((experiment B hB true true).supportHistory ω).state (1/100)) 0 0
      ()-
      mindValue (((experiment B hB true true).supportHistory ω).state (1/100)) 0 1 () at hc
    linarith

end
end MindFormal.InspectionTiming.Credit
