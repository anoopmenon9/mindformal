import MindFormal.Run.PhysicalGlobalNative

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The refractory rule excludes simultaneous focus on distinct labels.
This uses the native event times, including the half-open endpoints. -/
theorem native_pulse_unique {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause t : ℝ} (s : NativeSchedule guard score H pause) {i j : Fin N}
    (hi : nativeFocusPulse s t i = 1) (hj : nativeFocusPulse s t j = 1) : i=j := by
  have get (k : Fin N) (hk : nativeFocusPulse s t k=1) :
      ∃ n u, (s.search n).event=some (u,k) ∧ u≤t ∧ t<u+pause := by
    by_contra hbad
    simp only [nativeFocusPulse,hbad,ite_false] at hk
    norm_num at hk
  obtain ⟨n,u,hn,hut,htu⟩ := get i hi
  obtain ⟨m,v,hm,hvt,htv⟩ := get j hj
  rcases lt_trichotomy n m with hnm | hnm | hnm
  · have hh := native_event_separated s hnm hn hm
    linarith
  · subst m
    have hh := Option.some.inj (hn.symm.trans hm)
    exact congrArg Prod.snd hh
  · have hh := native_event_separated s hnm hm hn
    linarith

theorem native_pulse_budget {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {H pause : ℝ} (s : NativeSchedule guard score H pause) (t : ℝ) :
    0 ≤ ∑ i,nativeFocusPulse s t i ∧ ∑ i,nativeFocusPulse s t i ≤ 1 := by
  have hb (i : Fin N) : nativeFocusPulse s t i=0 ∨ nativeFocusPulse s t i=1 := by
    unfold nativeFocusPulse
    split_ifs <;> simp
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ by rcases hb i with h | h <;> simp [h]
  · by_cases he : ∃ i,nativeFocusPulse s t i=1
    · obtain ⟨i,hi⟩ := he
      have hz (j : Fin N) (hji : j≠i) : nativeFocusPulse s t j=0 := by
        rcases hb j with hj | hj
        · exact hj
        · exact False.elim (hji (native_pulse_unique s hj hi))
      rw [Finset.sum_eq_single i]
      · exact hi.le
      · intro j _ hji
        exact hz j hji
      · simp
    · have hz (i : Fin N) : nativeFocusPulse s t i=0 := by
        rcases hb i with hi | hi
        · exact hi
        · exact False.elim (he ⟨i,hi⟩)
      simp only [hz,Finset.sum_const_zero]
      norm_num

theorem physical_pulse_budget {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∑ i,G.pulse t i ∧ ∑ i,G.pulse t i ≤ 1 := by
  have he (i : Fin N) := physicalGlobal_native_focus_field G t t ⟨ht,le_rfl⟩ i
  simp only [he]
  exact native_pulse_budget (G.native t true) t

end
end MindFormal.A695LearningValue
