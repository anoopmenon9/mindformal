import MindFormal.Example.A595Carried.OmissionSignsTransfer

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N : ℕ} (F : Family N) (β : BindingInterval) (aware : Bool)

structure PracticeConclusion (X : ℝ → State 2) : Prop where
  positive : ∀ t ∈ Icc 1 (F.horizon : ℝ),∀ i j,0 < mindRelation (X t) i j
  decrease : (β : ℝ) = 1/2 → ∀ k : Fin N,
    mindRelation (X (F.calendar.enter+(k : ℝ)*(10+F.calendar.γ)+10)) 1 0 <
      mindRelation (X (F.calendar.enter+(k : ℝ)*(10+F.calendar.γ))) 1 0
  increase : (β : ℝ) = 9/10 → ∀ k : Fin N,
    mindRelation (X (F.calendar.enter+(k : ℝ)*(10+F.calendar.γ))) 1 0 <
      mindRelation (X (F.calendar.enter+(k : ℝ)*(10+F.calendar.γ)+10)) 1 0
  aware_read : aware = true → mindActivity (X F.calendar.enter) 1 < F.awareness β aware ∧
    F.awareness β aware < mindActivity (X (F.calendar.enter+10)) 1
  below_read : aware = false → ∀ t ∈ Icc (0 : ℝ) F.calendar.duration,
    mindActivity (X (F.calendar.enter+t)) 1 < F.awareness β aware

theorem Family.practice_conclusion (X : ℝ → State 2)
    (hx : ∀ t ∈ Icc (0 : ℝ) F.horizon,
      ‖X t - (reference (F.variant β aware) F.calendar.display).state t‖ ≤ F.allowance) :
    PracticeConclusion F β aware X := by
  have hx' : ∀ t ∈ Icc (0 : ℝ) F.horizon,
      ‖X t-(reference (F.parameters β) F.calendar.display).state t‖ ≤ F.allowance := by
    intro t ht
    rw [← F.variant_reference β aware ht]
    exact hx t ht
  have hr := F.read_transfer β X hx'
  have hs := F.sign_transfer β X hx'
  refine ⟨F.positive_transfer β X hx',hs.1,hs.2,?_,?_⟩
  · intro he
    simpa only [he] using ⟨hr.1,hr.2.1⟩
  · intro he
    simpa only [he] using hr.2.2

theorem Family.reference_practice :
    PracticeConclusion F β aware (reference (F.variant β aware) F.calendar.display).state := by
  apply F.practice_conclusion β aware
  intro t ht
  rw [sub_self,norm_zero]
  exact F.allowance_pos.le

theorem Family.practice_noise {Ω : Type*} [MeasurableSpace Ω] {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ε : ℝ,∃ hε : 0 < ε,
      ∀ (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B),
        ∃ good : Set Ω,MeasurableSet good ∧ 1-ζ ≤ B.μ.real good ∧
          ∀ z ∈ good,
            CertifiedPath (F.variant β aware) F.calendar.display B hB hε F.horizon F.allowance z ∧
              PracticeConclusion F β aware
                ((experiment (F.variant β aware) F.calendar.display B hB hε F.horizon).supportHistory z).state := by
  obtain ⟨ε,hε,hc⟩ := exists_corridor (Ω := Ω) (F.variant β aware) F.calendar.display
    F.horizon F.horizon_pos (fun t ht ↦ by
      rw [F.variant_reference β aware ht]
      exact F.reference_enclosure β ht) F.allowance_pos hζ
  refine ⟨ε,hε,fun B hB ↦ ?_⟩
  obtain ⟨good,hm,hp,hg⟩ := hc B hB
  exact ⟨good,hm,hp,fun z hz ↦ ⟨hg z hz,F.practice_conclusion β aware _ (hg z hz).state⟩⟩

end
end MindFormal.A595Carried.Omission
