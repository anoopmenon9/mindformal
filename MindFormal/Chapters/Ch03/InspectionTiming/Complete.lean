import MindFormal.Chapters.Ch03.InspectionTiming.Focus
import MindFormal.Chapters.Ch03.InspectionTiming.Benchmarks

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Complete paragraph 8 outcomes, over the original admitted experiments.
These exports include references and native histories for subsequent use. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem no_second_focus (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (sequential : Bool) (ω : Ω) (k : ℕ) (hk : 1≤k) :
    ((((experiment B hB sequential).supportHistory ω).native 2 true).search k).event=none := by
  let G := (experiment B hB sequential).supportHistory ω
  let S := G.native 2 true
  cases he : (S.search k).event with
  | none => rfl
  | some p =>
    have hlow := native_event_time_lower S k p.1 p.2 he
    have hhigh := (S.search k).attained p.1 p.2 he
    have hp : G.pause true=4 := by
      change mind.pause true=4
      norm_num [mind,data,RationalMind.toInstance]
    rw [hp] at hlow
    have hk' : (1:ℝ)≤k := by exact_mod_cast hk
    linarith [hhigh.2.1]

theorem complete_event (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (sequential : Bool) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-56*Real.exp (-2500)≤B.μ.real good ∧
      ∀ ω∈good,
        (∃ tf i, focusLower sequential<tf ∧ tf≤focusUpper sequential ∧
          ((((experiment B hB sequential).supportHistory ω).native 2 true).search 0).event=
            some (tf,i) ∧ (if sequential then i=0 else i.val<3)) ∧
        (∀ k : ℕ, 1≤k →
          ((((experiment B hB sequential).supportHistory ω).native 2 true).search k).event=none) ∧
        (∃ ta∈Icc (0:ℝ) 2,
          ((((experiment B hB sequential).supportHistory ω).native 2 false).search 0).event=
            some (ta,winner sequential) ∧
          3/10<ta ∧ (sequential=true → 11/10<ta) ∧
          (∀ i : Fin 4, i.val<3 → i≠2 →
            mindValue (((experiment B hB sequential).supportHistory ω).state ta) i 0 ()-
              mindValue (((experiment B hB sequential).supportHistory ω).state ta) i 1 ()<
            mindValue (((experiment B hB sequential).supportHistory ω).state ta) 2 0 ()-
              mindValue (((experiment B hB sequential).supportHistory ω).state ta) 2 1 ()) ∧
          ∀ t∈Ioc ta 2, ((experiment B hB sequential).supportHistory ω).input t=
            returnVector (.inl (winner sequential))) := by
  obtain ⟨good,hgm,hp,hg⟩ := noise_event B hB sequential
  refine ⟨good,hgm,hp,?_⟩
  intro ω hω
  obtain ⟨hok,hn⟩ := hg ω hω
  refine ⟨native_focus B hB sequential ω hok hn,
    no_second_focus B hB sequential ω,?_⟩
  obtain ⟨ta,hta,he⟩ := native_winner B hB sequential ω hok hn
  let G := (experiment B hB sequential).supportHistory ω
  have hfirst : firstActTime G 2=ta := firstActTime_of_event G 2 he
  refine ⟨ta,hta,he,?_,?_,?_,?_⟩
  · have h := first_act_after_focus_window B hB sequential ω hok hn
    rwa [hfirst] at h
  · intro hs
    subst sequential
    obtain ⟨t,ht,het⟩ := sequential_choice_time B hB ω hok hn
    rw [het] at he
    have ht' : t=ta := congrArg Prod.fst (Option.some.inj he)
    rw [ht'] at ht
    exact ht.1
  · exact current_maximizer B hB sequential ω hok hn (by rw [hfirst]; exact ⟨hta.1,le_rfl⟩)
  · intro t ht
    exact input_after_first B hB sequential ω hok 2 t ⟨hta.1.trans ht.1.le,ht.2⟩ he ht.1

/-- The preparation fixes the order, common scalar read and aspiration
before observing either stream. Its first acceptable label differs from its
unique maximum, while the two native streams realize those labels. -/
theorem two_benchmarks (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    InstanceAdmission mind ∧
      (experiment B hB true).mind=(experiment B hB false).mind ∧
      (experiment B hB true).start=(experiment B hB false).start ∧
      aspiration≤(utility 1:ℝ) ∧ (utility 0:ℝ)<aspiration ∧
      (∀ i : Fin 4, i.val<3 → i≠2 → (utility i:ℝ)<(utility 2:ℝ)) ∧
      (1:Fin 4)≠2 ∧
      ∀ sequential : Bool,
        1-56*Real.exp (-2500)≤B.μ.real
          {ω | ((experiment B hB sequential).supportRecord 2 false 0 ω).2=
            Sum.inl (winner sequential)} :=
  ⟨admission,(same_mechanism B hB).1,(same_mechanism B hB).2,
    aspiration_between.2.le,aspiration_between.1,unique_maximizer,by decide,
    native_winner_probability B hB⟩

end
end MindFormal.InspectionTiming
