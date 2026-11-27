import MindFormal.Example.RetellingSeparation.Instance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! C1 for the S2 primitives, including the derivative at every plateau
edge. All estimates concern functions, not an assumed corridor of a run. -/
namespace MindFormal.RetellingSeparation
noncomputable section
open Set
open scoped NNReal

private theorem balls_of_extension {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [he hx.1, he hy.1]
  exact hK.dist_le_mul x hx y hy

theorem drive_locallyLipschitz : LocallyLipschitz
    (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      Saturation.magnitude (z.2.2 0 ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval (0 : Fin 1)).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact localLipschitz_real_mul (hu.add hq)
    ((LocallyLipschitz.const 1).add
      (localLipschitz_real_mul hv (LocallyLipschitz.const ((10 : ℝ)⁻¹))))

theorem drive_branch_regular (q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive z.1 q z.2) {z | 0 ≤ z.1} := by
  have hp : LocallyLipschitz (fun z : ℝ × Values ↦ (z.1,q,z.2)) := by
    exact (LipschitzWith.prod_fst.locallyLipschitz).prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz)
  exact lipschitzOnBalls_of_locallyLipschitz (drive_locallyLipschitz.comp hp) _

theorem gain_regular : LocallyLipschitz gain := by
  exact (LocallyLipschitz.const 1).add
    (Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval (0 : Fin 1)).comp (LipschitzWith.eval ())).locallyLipschitz)

theorem presence_regular : LocallyLipschitz presence := by
  have he : LocallyLipschitz (fun r : Unit → ℝ ↦ r ()) :=
    (LipschitzWith.eval ()).locallyLipschitz
  have h1 := step_lipschitz.locallyLipschitz.comp
    ((localLipschitz_real_mul (LocallyLipschitz.const 4) he).sub (LocallyLipschitz.const 1))
  have h2 := step_lipschitz.locallyLipschitz.comp
    ((localLipschitz_real_mul (LocallyLipschitz.const 2) he).sub (LocallyLipschitz.const 3))
  exact (localLipschitz_real_mul (LocallyLipschitz.const epsilon) h1).add
    (localLipschitz_real_mul (LocallyLipschitz.const (1-epsilon)) h2)

def presenceSlope (r : Unit → ℝ) : ℝ :=
  epsilon*(stepSlope (4*r ()-1)*4)+(1-epsilon)*(stepSlope (2*r ()-3)*2)

theorem presence_deriv (r : Unit → ℝ) :
    HasFDerivAt presence
      (presenceSlope r • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r := by
  have h1 := (step_deriv (4*r ()-1)).comp (r ())
    (((hasDerivAt_id (r ())).const_mul 4).sub_const 1)
  have h2 := (step_deriv (2*r ()-3)).comp (r ())
    (((hasDerivAt_id (r ())).const_mul 2).sub_const 3)
  have h := (h1.const_mul epsilon).add (h2.const_mul (1-epsilon))
  convert h.comp_hasFDerivAt r
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt using 1
  · ext x
    rfl
  · simp only [presenceSlope, mul_one]

theorem presence_fderiv (r : Unit → ℝ) (hr : 0 ≤ r) :
    fderivWithin ℝ presence {r | 0 ≤ r} r =
      presenceSlope r • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ) :=
  (presence_deriv r).hasFDerivWithinAt.fderivWithin (orthant_uniqueDiffOn Unit r hr)

theorem presenceSlope_regular : LocallyLipschitz presenceSlope := by
  have he : LocallyLipschitz (fun r : Unit → ℝ ↦ r ()) :=
    (LipschitzWith.eval ()).locallyLipschitz
  have h1 := stepSlope_lipschitz.locallyLipschitz.comp
    ((localLipschitz_real_mul (LocallyLipschitz.const 4) he).sub (LocallyLipschitz.const 1))
  have h2 := stepSlope_lipschitz.locallyLipschitz.comp
    ((localLipschitz_real_mul (LocallyLipschitz.const 2) he).sub (LocallyLipschitz.const 3))
  exact (localLipschitz_real_mul (LocallyLipschitz.const epsilon)
    (localLipschitz_real_mul h1 (LocallyLipschitz.const 4))).add
    (localLipschitz_real_mul (LocallyLipschitz.const (1-epsilon))
      (localLipschitz_real_mul h2 (LocallyLipschitz.const 2)))

theorem presence_derivative_regular :
    LipschitzOnBalls (fderivWithin ℝ presence {r | 0 ≤ r}) {r | 0 ≤ r} := by
  let L : ℝ →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj ())
  exact balls_of_extension (L.lipschitzWith.locallyLipschitz.comp presenceSlope_regular)
    (fun r hr ↦ presence_fderiv r hr)

theorem gain_mono : MonotoneOn gain {z | 0 ≤ z} := by
  intro z hz w hw hzw
  unfold gain Saturation.magnitude
  rw [abs_of_nonneg (hz () 0), abs_of_nonneg (hw () 0)]
  exact add_le_add le_rfl
    (Saturation.ratio_strictMono.monotoneOn (hz () 0) (hw () 0) (hzw () 0))

theorem drive_input_mono (q : ℝ) (v : Values) : Monotone (fun u ↦ drive u q v) := by
  intro u w huw
  exact mul_le_mul_of_nonneg_right (add_le_add huw le_rfl)
    (by have h := (Saturation.ratio_bounds (abs_nonneg (v 0 ()))).1
        change 0 ≤ Saturation.magnitude (v 0 ()) at h
        positivity)

theorem drive_attended (u : ℝ) (v : Values) : drive u 0 v < drive u 1 v := by
  have h := (Saturation.ratio_bounds (abs_nonneg (v 0 ()))).1
  change 0 ≤ Saturation.magnitude (v 0 ()) at h
  unfold drive
  nlinarith

theorem drive_magnitude_mono {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q)
    (v w : Values) (hvw : ∀ b t, |v b t| ≤ |w b t|) : drive u q v ≤ drive u q w := by
  have h := Saturation.ratio_strictMono.monotoneOn
    (abs_nonneg (v 0 ())) (abs_nonneg (w 0 ())) (hvw 0 ())
  change Saturation.magnitude (v 0 ()) ≤ Saturation.magnitude (w 0 ()) at h
  unfold drive
  nlinarith

theorem primitive_regular (s : ℝ) : PresenceIndependentRegularity (mind s).drift := by
  have h := (data.admission data_admissible (show (0 : ℝ) < 1 by norm_num)).regular
  refine { h with
    drive := fun q _ ↦ drive_branch_regular q
    residue := lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const (-1)) _
    presence := lipschitzOnBalls_of_locallyLipschitz presence_regular _
    gain := lipschitzOnBalls_of_locallyLipschitz gain_regular _
    drive_growth := ?_
    gain_bound := ?_ }
  · refine ⟨2, by norm_num, fun u hu q hq v ↦ ?_⟩
    have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
    have hb := drive_bounds hu hq'.1 v
    change |drive u q v| ≤ _
    rw [abs_of_nonneg (by linarith [hb.1])]
    nlinarith [norm_nonneg v]
  · refine ⟨2, by norm_num, fun z _ ↦ ?_⟩
    have hb := gain_bounds z
    change |gain z| ≤ 2
    rw [abs_of_nonneg (by linarith)]
    exact hb.2.le

end
end MindFormal.RetellingSeparation
