/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.FlowTransport
import MindFormal.Run.A1067NativeFlowKernel.Subst

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
  A914PrimitiveLaw A1067NativeFlowKernel
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

variable {N n p q m k : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
  {B : Fin m → ℝ≥0 → Ω → ℝ}
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (H ρ U R : ℝ≥0) (w : Fin k → Fin N)

private theorem measurable_inputParameter :
    Measurable (Function.uncurry inp.u) := by
  apply measurable_uncurry_of_continuous_of_measurable _ inp.meas
  intro t
  refine (LipschitzWith.of_dist_le_mul fun z z' ↦ ?_ : LipschitzWith inp.lip
    (fun z ↦ inp.u z t)).continuous
  simpa only [dist_eq_norm, Real.norm_eq_abs] using inp.lipschitz z z' t

private theorem measurable_modeParameter :
    Measurable (fun v : (Fin k → ℝ) × ℝ≥0 ↦ schedMode H ρ w v.1 v.2) := by
  classical
  apply measurable_pi_iff.mpr
  intro i
  unfold schedMode
  apply Measurable.ite _ measurable_const measurable_const
  have h (j : Fin k) : Measurable (fun v : (Fin k → ℝ) × ℝ≥0 ↦ pulseStart H (v.1 j)) :=
    measurable_const.min (((measurable_pi_apply j).comp measurable_fst).real_toNNReal)
  convert MeasurableSet.iUnion (fun j : Fin k ↦
    ((MeasurableSet.const (w j = i)).inter (measurableSet_lt (h j) measurable_snd)).inter
      (measurableSet_le measurable_snd ((h j).add_const ρ))) using 1
  ext v
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, pulse, Set.mem_Ioc]
  tauto

/-- Schedule times, physical start and command may be chosen from the complete time-zero past. -/
def initParameter (θ : Ω → Par N n p q k) (v : ℝ≥0 × Ω) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  flowPar inp H ρ w (θ v.2) v

variable {θ θ' : Ω → Par N n p q k}

theorem measurable_initParameter (hθ : Measurable[F 0] θ) :
    Measurable[F.predictable] (initParameter inp H ρ w θ) := by
  have hθp : StronglyMeasurable[F.predictable] (fun v : ℝ≥0 × Ω ↦ θ v.2) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (fun t ↦ hθ.stronglyMeasurable.mono (F.mono (zero_le (a := t))))
      (fun ω _ ↦ continuous_const.continuousWithinAt)
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hc (i : ParIdx N n p q k) :
      Measurable (fun v : ℝ≥0 × Ω ↦ θ v.2 i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hθp.measurable)
  have hz : Measurable (fun v : ℝ≥0 × Ω ↦ parZ (θ v.2)) := hc _
  have ht : Measurable (fun v : ℝ≥0 × Ω ↦ parT (θ v.2)) :=
    measurable_pi_iff.mpr fun _ ↦ hc _
  exact ((measurable_inputParameter inp).comp (hz.prodMk predictable_fst)).prodMk
    ((measurable_modeParameter H ρ w).comp (ht.prodMk predictable_fst))

def initCoeff (hθ : Measurable[F 0] θ) : LipschitzCoeff F (Idx N n p q) (Fin m) :=
  locCoeff I hI U R (initParameter inp H ρ w θ) (measurable_initParameter inp H ρ w hθ)

def initStart (R : ℝ≥0) (θ : Ω → Par N n p q k) (ω : Ω) : St N n p q :=
  clampBox R (parS (θ ω))

theorem initStart_measurable (hθ : Measurable[F 0] θ) :
    StronglyMeasurable[F 0] (initStart R θ) := by
  have hs : Measurable (parS (N := N) (n := n) (p := p) (q := q) (k := k)) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (Sum.inl i)).comp (WithLp.measurable_ofLp 2 _)
  exact (clampBox_lipschitz R).continuous.comp_stronglyMeasurable
    (hs.comp hθ).stronglyMeasurable

omit mΩ in
theorem initStart_bound (ω : Ω) : ‖initStart R θ ω‖ ≤ R :=
  mem_closedBall_zero_iff.mp (clampBox_mem R _)

variable (hB : BrownianFiltration μ F B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (hθ : Measurable[F 0] θ) (hθ' : Measurable[F 0] θ')

include hB hnull in
theorem exists_initSolution :
    ∃ W : ℝ≥0 → Ω → St N n p q,
      (initCoeff I hI inp H ρ U R w hθ).IsSolution (μ := μ) (T := H) B
        (.floor mindFloor) (initStart R θ) W :=
  ((initCoeff I hI inp H ρ U R w hθ).exists_unique_solution hB _ hnull
    (initStart_measurable R hθ)
    (MemLp.of_bound (((initStart_measurable R hθ).mono (F.le 0)).aestronglyMeasurable)
      R (.of_forall (initStart_bound R)))).imp fun _ h ↦ h.1

include hB hnull in
/-- On a band with a fixed entering parameter, compare on the same original bank. -/
theorem initSolution_on_parameter
    {W : ℝ≥0 → Ω → St N n p q}
    (hW : (initCoeff I hI inp H ρ U R w hθ).IsSolution (μ := μ) (T := H) B
      (.floor mindFloor) (initStart R θ) W)
    (a : Par N n p q k) :
    ∀ᵐ ω ∂μ, θ ω = a → ∀ t, W t ω = flowSol I hI inp H ρ U R hB hnull w a t ω := by
  classical
  let C := flowCoeff (ℱ := F) I hI inp H ρ U R w a
  let Fₐ := flowSol I hI inp H ρ U R hB hnull w a
  let S : Set Ω := {ω | θ ω = a}
  have hS : MeasurableSet[F 0] S := hθ (measurableSet_singleton a)
  have hτ : IsStoppingTime F (A914PrimitiveLaw.bandTime S (fun _ ↦ ⊤)) :=
    isStoppingTime_bandTime hS (fun _ ↦ by simp)
  let hinit := initStart_measurable R hθ
  obtain ⟨V, hV, -⟩ := C.exists_unique_solution (T := H) hB (.floor mindFloor) hnull hinit
    (MemLp.of_bound (hinit.mono (F.le 0)).aestronglyMeasurable R
      (.of_forall (initStart_bound R)))
  let P : ℝ≥0 → Ω → St N n p q := fun t ω ↦
    @ite _ (ω ∈ S) (Classical.propDecidable _) (Fₐ t ω) (V t ω)
  have hs : (fun ω ↦ @ite _ (ω ∈ S) (Classical.propDecidable _)
      (flowStart (Ω := Ω) R a ω) (initStart R θ ω)) = initStart R θ := by
    funext ω
    by_cases h : ω ∈ S
    · have he : θ ω = a := h
      simp [h, initStart, flowStart, he]
    · simp [h]
  have hP : C.IsSolution (μ := μ) (T := H) B (.floor mindFloor) (initStart R θ) P := by
    rw [← hs]
    exact isSolution_glue hB C (.floor mindFloor) hS
      (flowSol_spec I hI inp H ρ U R hB hnull w a) hV
  have hagree : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, 0 < s →
      (s : WithTop ℝ≥0) ≤ A914PrimitiveLaw.bandTime S (fun _ ↦ ⊤) ω →
      (initCoeff I hI inp H ρ U R w hθ).drift (s, ω) (W s ω) = C.drift (s, ω) (W s ω) ∧
      (initCoeff I hI inp H ρ U R w hθ).amp (s, ω) (W s ω) = C.amp (s, ω) (W s ω) := by
    refine .of_forall fun ω s hs ht ↦ ?_
    have he : ω ∈ S := by
      by_contra hn
      have h0 : (s : WithTop ℝ≥0) ≤ 0 := by
        simpa only [A914PrimitiveLaw.bandTime, hn, ite_false] using ht
      change (s : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) at h0
      exact hs.not_ge (WithTop.coe_le_coe.mp h0)
    have ha : θ ω = a := he
    simp only [initCoeff, initParameter, locCoeff, C, flowCoeff, ha]
    exact ⟨trivial, trivial⟩
  filter_upwards [LipschitzCoeff.eq_of_agree_until hB hτ hnull (.floor mindFloor)
    (initCoeff I hI inp H ρ U R w hθ) C hW hP hagree] with ω h
  intro he t
  have he' : ω ∈ S := he
  simpa only [P, ite_eq_left he'] using h t
    (by simpa only [A914PrimitiveLaw.bandTime, he', ite_true] using le_top)

end
end MindFormal.A1553NativeStopping
