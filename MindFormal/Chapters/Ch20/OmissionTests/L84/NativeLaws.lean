import MindFormal.Chapters.Ch20.OmissionTests.L84.NativePair
import MindFormal.Run.PhysicalBrownianRun

set_option linter.style.header false

/-! Measurable retained first records for the particular omission pair,
and its joint native accuracy bill. The record is obtained from the
constructed coupled history, including the native absence marker. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

def pairedOutput (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (arm : Bool) (ω : Ω) : ActionSlot (Fin 6) :=
  let S := (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
    (paired_noise_positive hν hlam) arm).data.toPhysicalBrownianData
  ((((S.globalData ω).toFinite 5).coupledHistory false).val.val 0)

theorem paired_output_measurable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (arm : Bool) : Measurable (pairedOutput hν hlam G hG arm) := by
  let S := (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
    (paired_noise_positive hν hlam) arm).data.toPhysicalBrownianData
  have hm := (physicalBrownian_adapted_stopping S).2.1 5
  have ha := (measurable_pi_apply 0).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply false).comp hm)))
  exact ha.mono (G.filtration.le 5) le_rfl

theorem paired_output_eq_native (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (arm : Bool) (ω : Ω) :
    pairedOutput hν hlam G hG arm ω =
      (((((pairedExperiment hν hlam G hG (pairedNoise hν hlam)
        (paired_noise_positive hν hlam) arm).data.toPhysicalBrownianData.globalData ω).native
          5 false).search 0).event).elim
      (emptyActionSlot (Fin 6)) (fun p ↦ (p.1,Sum.inl p.2)) := by
  let Z := (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
    (paired_noise_positive hν hlam) arm).data.toPhysicalBrownianData.globalData ω
  have hh := (physical_coupled_solution (Z.toFinite 5)).2 false
  change (((Z.toFinite 5).coupledHistory false).val.val 0) = _
  rw [hh]
  dsimp only [nativeActionHistory]
  change _ = (((Z.native 5 false).search 0).event).elim
    (emptyActionSlot (Fin 6)) (fun p ↦ (p.1,Sum.inl p.2))
  have he : ((Z.native 5 false).search 0).event = Z.finiteEvent 5 false 0 := by
    simpa using physicalGlobal_native_event Z 5 false 0
  rw [he]
  cases hf : Z.finiteEvent 5 false 0 <;> simp_all [PhysicalGlobalData.finiteEvent]

theorem paired_native_probability (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15) :
    MeasurableSet {ω | (pairedOutput hν hlam G hG false ω).2 = Sum.inl (0 : Fin 6)} ∧
    MeasurableSet {ω | (pairedOutput hν hlam G hG true ω).2 = Sum.inl (0 : Fin 6)} ∧
    1-pairedFailure ≤ G.μ.real
      {ω | (pairedOutput hν hlam G hG false ω).2 = Sum.inl (0 : Fin 6)} ∧
    G.μ.real {ω | (pairedOutput hν hlam G hG true ω).2 = Sum.inl (0 : Fin 6)} ≤ pairedFailure ∧
    1-2*pairedFailure ≤
      G.μ.real {ω | (pairedOutput hν hlam G hG false ω).2 = Sum.inl (0 : Fin 6)}-
      G.μ.real {ω | (pairedOutput hν hlam G hG true ω).2 = Sum.inl (0 : Fin 6)} ∧
    0 < 1-2*pairedFailure := by
  let := G.probability
  have hzero : MeasurableSet {x : Fin 6 ⊕ Unit | x = Sum.inl (0 : Fin 6)} := by
    rw [measurableSet_sum_iff]
    constructor
    · simp
    · simp
  have hmeas (b : Bool) : MeasurableSet
      {ω | (pairedOutput hν hlam G hG b ω).2 = Sum.inl (0 : Fin 6)} :=
    hzero.preimage (paired_output_measurable hν hlam G hG b).snd
  obtain ⟨good,hgm,hm,hp⟩ := paired_first_native_event hν hlam G hG hνlarge hLam
  have hs (ω : Ω) (hω : ω ∈ good) :
      (pairedOutput hν hlam G hG false ω).2 = Sum.inl (0 : Fin 6) := by
    obtain ⟨t,_,he⟩ := (hp ω hω).2.2.2.2.1 false
    rw [paired_output_eq_native hν hlam G hG false ω,he]
    rfl
  have hc (ω : Ω) (hω : ω ∈ good) :
      (pairedOutput hν hlam G hG true ω).2 ≠ Sum.inl (0 : Fin 6) := by
    obtain ⟨t,_,he⟩ := (hp ω hω).2.2.2.2.1 true
    rw [paired_output_eq_native hν hlam G hG true ω,he]
    norm_num
  have hsP := hm.trans (measureReal_mono (μ := G.μ) hs)
  change 1-pairedFailure ≤ G.μ.real
    {ω | (pairedOutput hν hlam G hG false ω).2 = Sum.inl (0 : Fin 6)} at hsP
  have hcP := measureReal_mono (μ := G.μ)
    (s₁ := {ω | (pairedOutput hν hlam G hG true ω).2 = Sum.inl (0 : Fin 6)})
    (s₂ := goodᶜ) (fun ω hω hg ↦ hc ω hg hω)
  rw [measureReal_compl hgm,probReal_univ] at hcP
  have hcBound : G.μ.real {ω | (pairedOutput hν hlam G hG true ω).2 =
      Sum.inl (0 : Fin 6)} ≤ pairedFailure := by linarith
  exact ⟨hmeas false,hmeas true,hsP,hcBound,by linarith only [hsP,hcBound],
    by linarith [paired_failure_small.2]⟩

end
end MindFormal.OmissionTests.L84
