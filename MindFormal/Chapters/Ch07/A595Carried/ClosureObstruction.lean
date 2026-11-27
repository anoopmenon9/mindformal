import MindFormal.Example.A595Carried.SlowPreparations
import MindFormal.Chapters.Ch07.A595Carried.Preparations

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 12.24.10. P: any positive requested learning scale, positive original
innovation scale, completed finite Brownian ground and episode calendar.
H: only those ground/admission data. C: a single admitted mind with gain
strictly below that scale and two native preparations at the same entering
link, with exactly the same constant (hence stationary) sensory stream.
Both entering traces are settled (D4 derivative zero). Their exact
conditional mean writers have opposite signs, with original structural
innovation increments of zero conditional mean. Consequently no one
preparation-independent closed conditional writer on links covers even
these entering experiences. Neither future activity nor trace is held;
stationarity here is input stationarity, the condition whose insufficiency
is at issue. Joint stationary conditional coefficient moments are the
separate RC6.4 hypothesis and are not inferred. Supplied steps: none. -/
@[clause "12.24" 10]
theorem result_12_24_10_L598 {Ω : Type*} [MeasurableSpace Ω]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) (C : EpisodeCalendar) :
    ∃ m : ℚ, ∃ hm : 0 < m, (m : ℝ) < δ ∧
      let Eminus := slowExperiment hm hε (by norm_num : (0 : ℝ) ≤ 1/4) G hG C
      let Eplus := slowExperiment hm hε (by norm_num : (0 : ℝ) ≤ 1/2) G hG C
      Eminus.mind = Eplus.mind ∧ InstanceAdmission Eminus.mind ∧
      (∀ z, Eminus.mind.gain z = m) ∧
      (∀ ω t, (Eminus.supportHistory ω).input t = 0 ∧ (Eplus.supportHistory ω).input t = 0) ∧
      (∀ ω, mindRelation ((Eminus.supportHistory ω).state 0) 0 0 = 1/4 ∧
        mindRelation ((Eplus.supportHistory ω).state 0) 0 0 = 1/4 ∧
        HasDerivWithinAt (fun t ↦ mindTrace ((Eminus.supportHistory ω).state t) 0 ()) 0 (Ici 0) 0 ∧
        HasDerivWithinAt (fun t ↦ mindTrace ((Eplus.supportHistory ω).state t) 0 ()) 0 (Ici 0) 0) ∧
      (G.μ[initialWriter Eminus 0 0 | G.filtration 0] =ᵐ[G.μ] fun _ ↦ -(m : ℝ)/128) ∧
      (G.μ[initialWriter Eplus 0 0 | G.filtration 0] =ᵐ[G.μ] fun _ ↦ (m : ℝ)/32) ∧
      -(m : ℝ)/128 < 0 ∧ 0 < (m : ℝ)/32 ∧
      (∀ s t : ℝ≥0, s ≤ t → t ≤ C.boundary 4 →
        (G.μ[fun ω ↦ Eminus.ownPath t ω (.inl (0,0))-Eminus.ownPath s ω (.inl (0,0)) |
          G.filtration s] =ᵐ[G.μ] 0) ∧
        (G.μ[fun ω ↦ Eplus.ownPath t ω (.inl (0,0))-Eplus.ownPath s ω (.inl (0,0)) |
          G.filtration s] =ᵐ[G.μ] 0)) := by
  obtain ⟨m,hm0,hmd⟩ := exists_rat_btwn hδ
  have hm : (0 : ℚ) < m := by exact_mod_cast hm0
  refine ⟨m,hm,hmd,rfl,(slowData m).admission (slowData_admitted hm) hε,
    slow_gain hm,fun ω t ↦ ⟨slow_input hm hε _ G hG C ω t,slow_input hm hε _ G hG C ω t⟩,
    fun ω ↦ ⟨?_,?_,slow_trace_settled hm hε _ G hG C ω,slow_trace_settled hm hε _ G hG C ω⟩,
    ?_,?_,div_neg_of_neg_of_pos (neg_neg_of_pos hm0) (by norm_num),
    div_pos hm0 (by norm_num),?_⟩
  · rw [slow_initial]
    rfl
  · rw [slow_initial]
    rfl
  · filter_upwards [slow_native_mean hm hε (by norm_num : (0 : ℝ) ≤ 1/4) G hG C
      (by norm_num)] with ω h
    exact h.trans (by ring)
  · filter_upwards [slow_native_mean hm hε (by norm_num : (0 : ℝ) ≤ 1/2) G hG C
      (by norm_num)] with ω h
    exact h.trans (by ring)
  · intro s t hst ht
    exact ⟨slow_noise_mean hm hε _ G hG C hst ht,slow_noise_mean hm hε _ G hG C hst ht⟩

end
end MindFormal.A595Carried
