import MindFormal.Run.OwnConditionalExcursion
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J D : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] [Fintype D]

/-- A conditional price for the actual own-driver excursion. The coefficient
cap is needed only on the entering event and its future physical window.
It may depend on the input mode, with no constant-loading assumption. -/
theorem excursion_event (E : StateExperiment Ω N n T Λ J)
    (rows : D → CoordinateIndex (Fin N) n T Λ) (b G : D → ℝ)
    (hb : ∀ d, 0 < b d) (hG : ∀ d, 0 < G d)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (h : ℝ≥0) (hh : 0 < h)
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω+h ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hcap : ∀ ω ∈ A, ∀ s : ℝ≥0, τ ω < s → s ≤ τ ω+h → ∀ d,
      ∑ j, (E.ownLoading ω s (rows d) j)^2 ≤ (G d)^2) :
    E.ground.μ.real (A ∩ E.ownExcursion rows b τ h) ≤
      (∑ d, 2*Real.exp (-(b d)^2/(2*((G d)^2*h))))*E.ground.μ.real A := by
  have := E.ground.probability
  let bad (d : D) : Set Ω := {ω | ω ∈ A ∧ ∃ t ≤ h,
    b d ≤ |E.ownPath (τ ω+t) ω (rows d)-E.ownPath (τ ω) ω (rows d)|}
  have hsub : A ∩ E.ownExcursion rows b τ h ⊆ ⋃ d, bad d := by
    rintro ω ⟨hω,d,t,ht,hb⟩
    exact mem_iUnion.mpr ⟨d,hω,t,ht,hb⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d _
  have htop : IsStoppingTime E.ground.filtration (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) :=
    fun _ ↦ by simp
  have hhr : (0 : ℝ) < h := hh
  have hgd := hG d
  have hp := E.ownDuration_exp_bound (rows d) hτ
    htop h hA (hb d)
    (by positivity : 0 < (G d)^2*(h : ℝ))
  refine le_trans ?_ hp
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hH] with ω hω hbad
  obtain ⟨hωA,t,ht,hbt⟩ := hbad
  refine ⟨hωA,⟨τ ω+t,(add_le_add le_rfl ht).trans hω,?_⟩,?_⟩
  · have hte : ((τ ω+t : ℝ≥0) : WithTop ℝ≥0) ≤ (τ ω : WithTop ℝ≥0)+h := by
      simpa only [← WithTop.coe_add] using WithTop.coe_le_coe.mpr (add_le_add le_rfl ht)
    have hτt : (τ ω : WithTop ℝ≥0) ≤ (τ ω+t : ℝ≥0) :=
      WithTop.coe_le_coe.mpr (le_add_right le_rfl)
    have hcoe (s : ℝ≥0) : (s : WithTop ℝ≥0).untopA=s := rfl
    have hmt (s : WithTop ℝ≥0) : min s ⊤=s := min_eq_left le_top
    simpa only [stoppedProcess,min_eq_left hte,min_eq_right hτt,hmt,hcoe] using hbt
  · exact Filter.Eventually.of_forall fun s hs ↦
      hcap ω hωA s (WithTop.coe_lt_coe.mp hs.1)
        (WithTop.coe_le_coe.mp (by simpa only [← WithTop.coe_add] using hs.2.1)) d

end
end MindFormal.A695LogicPaper.PrivatePaper
