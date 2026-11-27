/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.InitialParameter

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
  A914PrimitiveLaw A1067NativeFlowKernel
open scoped NNReal ENNReal Topology

variable {N n p q m k : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
  {B : Fin m → ℝ≥0 → Ω → ℝ}
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (H ρ U R : ℝ≥0) (w : Fin k → Fin N)
  {θ θ' : Ω → Par N n p q k}
  (hB : BrownianFiltration μ F B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (hθ : Measurable[F 0] θ) (hθ' : Measurable[F 0] θ')

include hB hnull

set_option maxHeartbeats 1000000 in
-- The estimate specializes simultaneous integrand and solution-path stability.
theorem initSolution_moment (m' : ℕ) {W W' : ℝ≥0 → Ω → St N n p q}
    (hW : (initCoeff I hI inp H ρ U R w hθ).IsSolution (μ := μ) (T := H) B
      (.floor mindFloor) (initStart R θ) W)
    (hW' : (initCoeff I hI inp H ρ U R w hθ').IsSolution (μ := μ) (T := H) B
      (.floor mindFloor) (initStart R θ') W') :
    ∫⁻ ω, edist (pathOn H W hW.1 ω) (pathOn H W' hW'.1 ω) ^
        ((2 * m' + 2 : ℕ) : ℝ) ∂μ ≤
      flowDataConst (k := k) I hI inp H U R m' * flowExp I hI H U R m' *
        ∫⁻ ω, ENNReal.ofReal ‖θ ω - θ' ω‖ ^ (m' + 1) ∂μ := by
  simp only [edist_pathOn]
  obtain ⟨hc, ha, hZ2, heq⟩ := hW
  obtain ⟨hc', ha', hZ2', heq'⟩ := hW'
  set c := initCoeff I hI inp H ρ U R w hθ
  set c' := initCoeff I hI inp H ρ U R w hθ'
  set X := hZ2.toLp (fun x : ℝ≥0 × Ω ↦ W x.1 x.2)
  set X' := hZ2'.toLp (fun x : ℝ≥0 × Ω ↦ W' x.1 x.2)
  set refl := PathReflection.floor (mindFloor (C := Fin N) (n := n) (T := Fin p) (Λ := Fin q))
  set x₀ : Ω → St N n p q := initStart R θ
  set x₀' : Ω → St N n p q := initStart R θ'
  have hx₀ : StronglyMeasurable[F 0] x₀ := initStart_measurable R hθ
  have hx₀' : StronglyMeasurable[F 0] x₀' := initStart_measurable R hθ'
  have hZp : StronglyMeasurable[F.predictable] fun x : ℝ≥0 × Ω ↦ W x.1 x.2 :=
    ha.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hc ω).continuousWithinAt
  have hZp' : StronglyMeasurable[F.predictable] fun x : ℝ≥0 × Ω ↦ W' x.1 x.2 :=
    ha'.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hc' ω).continuousWithinAt
  have hX : X =ᵐ[predMeasure F μ H] fun x ↦ c.solPath B refl x₀ X x.1 x.2 :=
    hZ2.coeFn_toLp.trans (ae_predMeasure_of_ae hZp
      (c.stronglyMeasurable_solPath hB refl hnull hx₀ X) heq)
  have hX' : X' =ᵐ[predMeasure F μ H] fun x ↦ c'.solPath B refl x₀' X' x.1 x.2 :=
    hZ2'.coeFn_toLp.trans (ae_predMeasure_of_ae hZp'
      (c'.stronglyMeasurable_solPath hB refl hnull hx₀' X') heq')
  have hcongr : ∫⁻ ω, (⨆ r ≤ H, ‖W r ω - W' r ω‖ₑ) ^ ((2 * m' + 2 : ℕ) : ℝ) ∂μ =
      ∫⁻ ω, (⨆ r ≤ H, ‖c.solPath B refl x₀ X r ω -
        c'.solPath B refl x₀' X' r ω‖ₑ) ^ ((2 * m' + 2 : ℕ) : ℝ) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [heq, heq'] with ω h1 h2
    congr 1
    refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    exact congrArg (fun v ↦ ‖v‖ₑ) (congrArg₂ (· - ·) (h1 r) (h2 r))
  have hR₀ (a : Ω → Par N n p q k) (ω : Ω) : ‖initStart R a ω‖ₑ ≤ R := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (initStart_bound R ω)
  have hfin := lintegral_iSup_solPath_sub_lt_top (c := c) (c' := c') hB refl hnull
    (K := mapBound I hI U R) (fun z x ↦ locCoeff_drift_le I hI z x)
    (fun z x i j ↦ locCoeff_amp_le I hI z x i j) (fun z x ↦ locCoeff_drift_le I hI z x)
    (fun z x i j ↦ locCoeff_amp_le I hI z x i j) hx₀ (hR₀ θ) (hR₀ θ') X X' m'
  have hp := measurable_initParameter inp H ρ w hθ
  have hp' := measurable_initParameter inp H ρ w hθ'
  have hgap : CoeffGap c c' (mapLip I hI U R)
      (fun x ↦ flowGap I hI inp H ρ U R w (θ x.2) (θ' x.2) x)
      (fun x ↦ flowGap I hI inp H ρ U R w (θ x.2) (θ' x.2) x) :=
    locCoeff_gap I hI (hpar := hp) (hpar' := hp')
  have hmδ : Measurable fun x : ℝ≥0 × Ω ↦ flowGap I hI inp H ρ U R w (θ x.2) (θ' x.2) x :=
    measurable_const.min (measurable_const.mul
      (((hp.mono F.predictable_le_prod le_rfl).sub
        (hp'.mono F.predictable_le_prod le_rfl))).enorm)
  have hst := stab_bound hB refl hnull hgap hmδ hx₀ hx₀' X X' hX hX' m' hfin
  rw [hcongr]
  refine hst.trans ?_
  have hd := stabData_rflow_le (μ := μ) I hI inp H ρ U R m' (fun _ ↦ w) θ θ'
  calc stabData refl.lip H m' (Idx N n p q) (Fin m) μ x₀ x₀'
        (fun x ↦ flowGap I hI inp H ρ U R w (θ x.2) (θ' x.2) x)
        (fun x ↦ flowGap I hI inp H ρ U R w (θ x.2) (θ' x.2) x) *
        ENNReal.ofReal (Real.exp ((stabRate refl.lip (mapLip I hI U R) H m'
          (Idx N n p q) (Fin m)).toNNReal * H))
      ≤ (flowDataConst (k := k) I hI inp H U R m' *
          ∫⁻ ω, ENNReal.ofReal ‖θ ω - θ' ω‖ ^ (m' + 1) ∂μ) *
          flowExp I hI H U R m' := mul_le_mul' hd le_rfl
    _ = _ := by ring

end
end MindFormal.A1553NativeStopping
