import MindFormal.Tools.A617Judgment.EpisodeCornerError
import MindFormal.Tools.A617Judgment.EpisodeFixedInputIdentity
set_option linter.style.header false

/-! The population bill at fixed input has a small positive limiting
value. Input size is chosen before the table, then the activity rate is
made fast; these are separate finite choices. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Filter Set
open scoped Topology

def fixedInputPopulationBound (N : ℕ) (A U dose X dx t : ℝ) : ℝ :=
  Real.exp (dose*((N : ℝ)*t^2*X^2+(1-t^2)*X))*dose*
    ((t^2*U+(1-t^2)*(X+A))+2*((N : ℝ)*t^2*(X+A)+(1-t^2)))*dx

theorem fixedInputPopulationBound_continuous (N : ℕ) (A U dose X dx : ℝ) :
    Continuous (fixedInputPopulationBound N A U dose X dx) := by
  unfold fixedInputPopulationBound
  fun_prop

@[simp] theorem fixedInputPopulationBound_zero (N : ℕ) (A U dose X dx : ℝ) :
    fixedInputPopulationBound N A U dose X dx 0 =
      Real.exp (dose*X)*dose*(X+A+2)*dx := by
  simp [fixedInputPopulationBound]

theorem finite_common_input (N : ℕ) (σ g dose Kw X : ℝ)
    {δ rmax : ℝ} (hδ : 0 < δ) (hrmax : 0 < rmax) (hg : g < 1) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ v < rmax ∧
      (1-g)/2 < cornerAmplitude σ g v ∧
      Real.exp (dose*X)*dose*(X+3)*cornerActivityError N σ Kw X v < δ := by
  have hA : ∀ᶠ v in 𝓝[>] (0 : ℝ), (1-g)/2 < cornerAmplitude σ g v :=
    ((cornerAmplitude_continuousAt σ g).eventually
      (Ioi_mem_nhds (by simp only [cornerAmplitude_zero]; linarith))).filter_mono nhdsWithin_le_nhds
  have hc : Tendsto
      (fun v ↦ Real.exp (dose*X)*dose*(X+3)*cornerActivityError N σ Kw X v)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [cornerActivityError,zero_mul,zero_div,add_zero,mul_zero] using
      (cornerActivityError_continuousAt N σ Kw X).tendsto.const_mul
        (Real.exp (dose*X)*dose*(X+3))
  have he : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      Real.exp (dose*X)*dose*(X+3)*cornerActivityError N σ Kw X v < δ :=
    (hc.eventually (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
  have hsmall0 : ∀ᶠ v in 𝓝 (0 : ℝ), v < min 1 rmax :=
    Iio_mem_nhds (show (0 : ℝ) < min 1 rmax by positivity)
  have hsmall := hsmall0.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  obtain ⟨v,hv,hs,hA,he⟩ :=
    (hpos.and (hsmall.and (hA.and he))).exists
  exact ⟨v,hv,(lt_min_iff.mp hs).1,(lt_min_iff.mp hs).2,hA,he⟩

end
end MindFormal.A617Judgment.Episodes
