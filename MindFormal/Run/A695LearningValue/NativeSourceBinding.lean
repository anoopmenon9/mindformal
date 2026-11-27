import MindFormal.Run.A695LearningValue.FinitePathBinding
import MindFormal.Run.A695LearningValue.NativeCompactPath

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
  {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- A primitive finite-source realization is the same complete native
path functional. Only the original driver on this horizon is required. -/
theorem native_source_binding (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration S.μ S.filtration B)
    (F : FinitePathSystem N n T Λ J) (H : ℝ≥0)
    (hd : S.data = F.data) (hs : ∀ ω, S.start ω = F.start)
    (hp : S.pause = F.pause) (hr : S.reads = F.reads)
    (hu : ∀ᵐ ω ∂S.μ, ∀ t h, (S.globalData ω).read t h = F.program.read (t, h))
    (hb : ∀ᵐ ω ∂S.μ, ∀ t ≤ H, ∀ c,
      (S.globalData ω).driver t c = ∑ j, F.matrix c j * B j t ω) :
    ∀ᵐ ω ∂S.μ, nativeCompactPath (S.globalData ω) H =
      physicalPathValue (F.path H (sourcePaths hB H ω)) := by
  have hm : ∀ᵐ ω ∂S.μ, ∀ j t, continuousSource hB j t ω = B j t ω :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).mk_ae_forall_eq
  have hz : ∀ᵐ ω ∂S.μ, ∀ j, B j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero
  filter_upwards [hu,hb,hm,hz] with ω hw hb hm hz
  have hdr : ((S.globalData ω).toFinite H).driver = F.driver H (sourcePaths hB H ω) := by
    ext t c
    change (S.globalData ω).driver ⟨t,t.property.1⟩ c =
      ∑ j, F.matrix c j*(continuousSource hB j ⟨t,t.property.1⟩ ω-
        continuousSource hB j 0 ω)
    simp only [hm,hz,sub_zero]
    exact hb _ t.property.2 c
  have he := F.global_binding (S.globalData ω) H (sourcePaths hB H ω)
    hd (hs ω) hp hr hdr hw
  ext t c
  rw [nativeCompactPath_eval]
  exact congrArg (fun x : PhysicalState N n T Λ ↦ x.val c) (he.2 t)

end
end MindFormal.A695LearningValue
