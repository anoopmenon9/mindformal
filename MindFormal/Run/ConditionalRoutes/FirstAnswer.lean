import MindFormal.Run.ConditionalRoutes.Native

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ConditionalRoutes
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The first occupied original slot in the declared query window has the
stated label. Slots preceding it may contain acts outside this window. -/
def FirstWindowAnswer (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (L U : ℝ) (w : Fin N) (ω : Ω) : Prop :=
  ∃ k t, t ∈ Icc L U ∧ E.supportRecord H false k ω = (t,Sum.inl w) ∧
    ∀ m < k, ∀ s i, s ∈ Icc L U → E.supportRecord H false m ω ≠ (s,Sum.inl i)

/-- Taking the least occupied original slot does not restart the native
schedule. The two inputs are discharged by native existence and exclusion. -/
theorem first_window_answer (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (L U : ℝ) (w : Fin N) (ω : Ω)
    (hex : ∃ k t, t ∈ Icc L U ∧ E.supportRecord H false k ω = (t,Sum.inl w))
    (hlabel : ∀ k t i, t ∈ Icc L U → E.supportRecord H false k ω = (t,Sum.inl i) → i = w) :
    FirstWindowAnswer E H L U w ω := by
  classical
  let P := fun k ↦ ∃ t i, t ∈ Icc L U ∧ E.supportRecord H false k ω = (t,Sum.inl i)
  have hp : ∃ k, P k := by
    obtain ⟨k,t,ht,he⟩ := hex
    exact ⟨k,t,w,ht,he⟩
  obtain ⟨t,i,ht,he⟩ := Nat.find_spec hp
  have hi := hlabel (Nat.find hp) t i ht he
  subst i
  refine ⟨Nat.find hp,t,ht,he,?_⟩
  intro m hm s i hs hrec
  exact Nat.find_min hp hm ⟨s,i,hs,hrec⟩

end
end MindFormal.ConditionalRoutes
