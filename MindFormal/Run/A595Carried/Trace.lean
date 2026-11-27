import MindFormal.Run.WritingVariation
import MindFormal.Run.SupportHistory
set_option linter.style.header false
namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
theorem actual_trace_convolution (G : PhysicalGlobalData N n T Λ) (j : Fin N) (l : Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state t) j l = Real.exp (-G.data.rate l*t)*mindTrace (G.state 0) j l +
      G.data.rate l * ∫ s in (0:ℝ)..t,
        Real.exp (-G.data.rate l*(t-s))*mindActivity (G.state s) j := by
  set lr := G.data.rate l
  have ha : Continuous (fun s ↦ mindActivity (G.state s) j) :=
    (continuous_apply _).comp G.state.continuous
  have hr : Continuous (fun s ↦ mindTrace (G.state s) j l) :=
    (continuous_apply _).comp G.state.continuous
  have hw : ∀ s ∈ Icc 0 t, mindTrace (G.state s) j l = mindTrace (G.state 0) j l +
      (∫ u in (0:ℝ)..s, lr*mindActivity (G.state u) j-lr*mindTrace (G.state u) j l) +
        (fun _ ↦ (0:ℝ)) s := by
    intro s hs
    have h := physicalGlobal_increment G (.inr (.inr (.inr (j,l)))) rfl le_rfl hs.1
    change mindTrace (G.state s) j l-mindTrace (G.state 0) j l =
      (∫ u in (0:ℝ)..s, lr*(mindActivity (G.state u) j-mindTrace (G.state u) j l)) +
        (mindTrace (G.driver s.toNNReal) j l-mindTrace (G.driver (0:ℝ).toNNReal) j l) at h
    rw [G.driver_trace,G.driver_trace] at h
    have he : (∫ u in (0:ℝ)..s, lr*(mindActivity (G.state u) j-mindTrace (G.state u) j l)) =
        ∫ u in (0:ℝ)..s, lr*mindActivity (G.state u) j-lr*mindTrace (G.state u) j l := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    rw [he] at h
    linarith
  have h := linear_variation ht (fun s ↦ mindTrace (G.state s) j l) (fun _ ↦ 0)
    (fun _ ↦ lr) (fun s ↦ lr*mindActivity (G.state s) j) intervalIntegrable_const
    ((continuous_const.mul ha).intervalIntegrable _ _) hr continuous_const hw
  simp only [mul_zero,sub_zero,intervalIntegral.integral_zero,add_zero,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
  rw [h,mul_add,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  congr 1
  · congr 2
    ring
  · apply intervalIntegral.integral_congr
    intro s _
    change Real.exp (-(t*lr))*(Real.exp (s*lr)*(lr*mindActivity (G.state s) j)) = _
    dsimp only
    rw [show -lr*(t-s) = -(t*lr)+s*lr by ring,Real.exp_add]
    ring

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

theorem actual_gain_integrable (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (g : ℝ → ℝ) (hg : Continuous g) {t : ℝ} (ht0 : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ actualGain (experiment.data.toPhysicalNoiseData.globalData z) s *
      g s) volume 0 t := by
  set G := experiment.data.toPhysicalNoiseData.globalData z with hGdef
  have hreg : PhysicalCoefficientRegularity G.data := experiment.data.toPhysicalNoiseData.regular
  have hxc : Continuous G.state := G.state.continuous
  have hfields := physicalGlobal_coordinate_fields G
  let Ht : ℝ≥0 := ⟨t, ht0⟩
  let D := G.toFinite Ht
  set u : ℝ → Fin N → ℝ := D.world.input (D.coupledHistory false).val with hu
  have humeas : Measurable u := D.world.measurable _ (D.coupledHistory false).property
  have hueq (s : ℝ) (hs : s ∈ Icc 0 t) : G.input s = u s := physicalGlobal_input_eq G Ht s hs
  have hun : ∀ s ∈ Icc 0 t, 0 ≤ u s := by
    intro s hs
    have := D.world.nonnegative _ (D.coupledHistory false).property s hs
    simpa [hu, PhysicalWorld.input, max_eq_left hs.1] using this
  set y : ℝ → MindState (Fin N) n T Λ := fun s ↦ G.state (max s 0) with hy
  have hyc : Continuous y := hxc.comp (continuous_id.max continuous_const)
  have hyr (s : ℝ) (k : Fin N) : 0 ≤ mindTrace (y s) k :=
    fun l ↦ (hfields.2 (max s 0) (le_max_right _ _)).2 k l
  have hyeq (s : ℝ) (hs : 0 ≤ s) : y s = G.state s := by simp [hy, max_eq_left hs]
  have hbase := gain_path_integrable G.data hreg ht0 u humeas hun y hyc (fun s _ ↦ hyr s) g hg
  refine hbase.congr (fun s hs ↦ ?_)
  rw [uIoc_of_le ht0] at hs
  have hs0 : 0 ≤ s := hs.1.le
  simp only [actualGain, hyeq s hs0, hueq s ⟨hs0, hs.2⟩]

end
end MindFormal.A595Carried
