import MindFormal.Run.A595Carried.SignedVariation

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ReflectedLikelihoodPath
open scoped NNReal Topology

variable {Ω J V Λ : Type*} [MeasurableSpace Ω] [Fintype J]
  [Fintype V] [Fintype Λ] {N n : ℕ}

def nativeActivity (E : StateExperiment Ω N n V Λ J) (i : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ := (E.supportHistory ω).state t (.inr (.inl i))

/-- The physical activity has the original innovation's quadratic variation.
The full drift and the minimal floor push have finite variation; reflection
is included in that assertion and is not discarded as a smooth drift. -/
theorem native_activity_variation (E : StateExperiment Ω N n V Λ J)
    (A : ConstantInstanceNoise E.mind) (i : Fin N)
    (ha : 0 < loadNormSq (A.matrix (.inr (.inl i))))
    (u H : ℝ≥0) (hUH : u + H ≤ E.horizon) :
    TendstoInMeasure E.ground.μ
      (BrownianFiltration.quadraticSum (fun t ω ↦ nativeActivity E i (u + t) ω) H)
      atTop (fun _ ↦ loadNormSq (A.matrix (.inr (.inl i))) * H) := by
  let := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    ⟨E.ground.isBrownian, E.ground.adapted,
      E.ground.joint_independent, E.ground.future_independent⟩
  have hr : ∀ᵐ ω ∂E.ground.μ,
      ContinuousOn (fun t ↦ nativeActivity E i t ω -
        loadedSum (A.matrix (.inr (.inl i))) E.ground.brownian t ω) (Icc 0 (u + H)) ∧
      BoundedVariationOn (fun t ↦ nativeActivity E i t ω -
        loadedSum (A.matrix (.inr (.inl i))) E.ground.brownian t ω) (Icc 0 (u + H)) := by
    filter_upwards [E.ownPath_constant A,
      physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hn hg
    have he : EqOn (fun t ↦ nativeActivity E i t ω -
        loadedSum (A.matrix (.inr (.inl i))) E.ground.brownian t ω)
        (nativeRemainder (E.supportHistory ω) i) (Icc 0 (u + H)) := by
      intro t ht
      dsimp only [nativeActivity, nativeRemainder]
      rw [E.own_driver_eq hg, hn t (ht.2.trans hUH)]
    have h := nativeRemainder_regular (E.supportHistory ω) i (u + H)
    refine ⟨h.1.congr (fun t ht ↦ he ht), ?_⟩
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact h.2
  exact shifted_variation hB (A.matrix (.inr (.inl i))) ha (nativeActivity E i) u H
    (A595Carried.signed_coordinate_measurable E (.inr (.inl i)))
    (hr.mono fun _ h ↦ h.1) (hr.mono fun _ h ↦ h.2)

/-- In particular zero target is insufficient for an identically zero
realized activity. This is an almost-sure statement on the native run. -/
theorem native_activity_not_constant (E : StateExperiment Ω N n V Λ J)
    (A : ConstantInstanceNoise E.mind) (i : Fin N)
    (ha : 0 < loadNormSq (A.matrix (.inr (.inl i))))
    (u H : ℝ≥0) (hH : 0 < H) (hUH : u + H ≤ E.horizon) :
    ∀ᵐ ω ∂E.ground.μ, ∀ c : ℝ, ¬ ∀ t ∈ Icc (0 : ℝ≥0) H,
      nativeActivity E i (u + t) ω = c :=
  not_constant_of_positive_qv _ H (mul_pos ha (by exact_mod_cast hH))
    (native_activity_variation E A i ha u H hUH)

end
end MindFormal.A617Choice
