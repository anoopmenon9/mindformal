import MindFormal.Example.Coholding.CH1.ControlCorridor
import MindFormal.Example.Coholding.CH1.IndependentGround
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Positive original-ground probability of CH1.14's second full-state
corridor. The Cameron--Martin price covers all thirty-six original scalar
sources. Own-driver identification and a measurable subset are derived. -/
namespace MindFormal.CoholdingCH1.Controls
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

def constant_noise (joint : Bool) (e : ℝ) :
    ConstantInstanceNoise (mind joint epsilon epsilon_positive epsilon_admissible e) where
  matrix := fun c j ↦ e*(rationalLoading c j:ℝ)
  constant := fun _ ↦ rfl

theorem matrix_loading (joint : Bool) (e : ℝ) (he : 0 < e) (v : Sources → ℝ) (c : Coord) :
    loadedSum ((constant_noise joint e).matrix c) (fun j _ _ ↦ v j) 0 () =
      AccessibleOutcome.fullLoading (Λ := Unit) (loading e he) v c := by
  rcases c with ij | (i | (iba | il)) <;>
    simp [loadedSum,constant_noise,rationalLoading,AccessibleOutcome.fullLoading,
      AccessibleOutcome.noisyInclusion,loading_apply,apply_ite]

theorem own_drivers (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ joint,
      (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ≤ finiteHorizon, ((pairedRun e he G hG joint).supportHistory ω).driver t =
        AccessibleOutcome.fullLoading (loading e he) (fun j ↦ G.brownian (joint,j) t ω) := by
  apply ae_all_iff.mpr
  intro joint
  let E := pairedRun e he G hG joint
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    E.ownPath_constant (constant_noise joint e)] with ω ho hc
  refine ⟨ho,fun t ht ↦ ?_⟩
  funext c
  rw [E.own_driver_eq ho,hc t ht c]
  exact matrix_loading joint e he (fun j ↦ G.brownian (joint,j) t ω) c

def pairControl (e : ℝ) (he : 0 < e) (p : PairSources) := control p.1 e he p.2
def radius (e : ℝ) : ℝ := noiseAllowance/(e+1)

theorem radius_positive (e : ℝ) (he : 0 < e) : 0 < radius e :=
  div_pos allowance_positive (by linarith)

def tube (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources) : Set Ω :=
  {ω | ∀ p, ∀ t ≤ finiteHorizon,
    |G.brownian p t ω-primitive finiteHorizon (pairControl e he) p t| < radius e}

def price (e : ℝ) (he : 0 < e) : ℝ :=
  BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (finiteHorizon:ℝ) (radius e)) ^
    (2*Fintype.card PairSources)*Real.exp (-(energy finiteHorizon (pairControl e he):ℝ))

theorem tube_price (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources) :
    0 < price e he ∧ price e he ≤ G.μ.real (tube e he G) := by
  have : IsProbabilityMeasure G.μ := G.probability
  exact translated_tube_lower_bound
    ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩
    (by exact_mod_cast horizon_positive) (pairControl e he) (radius_positive e he)

theorem tube_nullMeasurable (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources) :
    NullMeasurableSet (tube e he G) G.μ := by
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩
  have hm : MeasurableSet {ω | ∀ j,
      ‖correctedPaths hB finiteHorizon (pairControl e he) ω j‖ < radius e} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt
      ((measurable_pi_apply j).comp
        (correctedPaths_measurable hB finiteHorizon (pairControl e he))).norm measurable_const
  exact hm.nullMeasurableSet.congr
    (corrected_ball_version hB finiteHorizon (pairControl e he) (radius_positive e he))

theorem tube_driver (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω) (hω : ω ∈ tube e he G)
    (hd : ∀ joint, (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ≤ finiteHorizon, ((pairedRun e he G hG joint).supportHistory ω).driver t =
        AccessibleOutcome.fullLoading (loading e he) (fun j ↦ G.brownian (joint,j) t ω))
    (joint : Bool) (t : ℝ≥0) (ht : t ≤ finiteHorizon) :
    ‖((pairedRun e he G hG joint).supportHistory ω).driver t-
      innovation joint ⟨t,t.coe_nonneg,by exact_mod_cast ht⟩‖ ≤ noiseAllowance := by
  rw [(hd joint).2 t ht,←loaded_control joint e he t ht,←map_sub]
  have hv : ‖(fun j ↦ G.brownian (joint,j) t ω)-
      (fun j ↦ primitive finiteHorizon (control joint e he) j t)‖ ≤ radius e := by
    apply (pi_norm_le_iff_of_nonneg (radius_positive e he).le).mpr
    intro j
    exact (hω (joint,j) t ht).le
  have hl : ‖AccessibleOutcome.fullLoading (Λ := Unit) (loading e he)
      ((fun j ↦ G.brownian (joint,j) t ω)-
        (fun j ↦ primitive finiteHorizon (control joint e he) j t))‖ ≤ e*radius e := by
    apply (AccessibleOutcome.inclusion_norm_le _).trans
    change ‖e • ((fun j ↦ G.brownian (joint,j) t ω)-
      (fun j ↦ primitive finiteHorizon (control joint e he) j t))‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg he.le]
    exact mul_le_mul_of_nonneg_left hv he.le
  apply hl.trans
  dsimp only [radius]
  rw [←mul_div_assoc]
  exact (div_le_iff₀ (by linarith : 0 < e+1)).mpr (by nlinarith [allowance_positive])

/-- Neither the measurable successful event nor its state corridor is
supplied. The full independent Brownian ground and positive amplitude
construct both, with the explicit positive all-source control price. -/
theorem positive_control_event (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < G.μ.real good ∧ price e he ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ joint,
        (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t : HorizonTime (finiteHorizon:ℝ),
          ‖((pairedRun e he G hG joint).supportHistory ω).state t-path joint t‖ ≤ errorCap := by
  have : IsProbabilityMeasure G.μ := G.probability
  let P := fun ω ↦ ∀ joint,
    (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω ∧
      ∀ t ≤ finiteHorizon, ((pairedRun e he G hG joint).supportHistory ω).driver t =
        AccessibleOutcome.fullLoading (loading e he) (fun j ↦ G.brownian (joint,j) t ω)
  have ha : ∀ᵐ ω ∂G.μ, P ω := own_drivers e he G hG
  let F := (toMeasurable G.μ {ω | ¬P ω})ᶜ
  have hF : MeasurableSet F := (measurableSet_toMeasurable _ _).compl
  have hf : ∀ᵐ ω ∂G.μ, ω ∈ F := by
    apply compl_mem_ae_iff.mpr
    rw [measure_toMeasurable]
    exact ae_iff.mp ha
  have hsub (ω : Ω) (hω : ω ∈ F) : P ω := by
    by_contra hn
    exact hω (subset_toMeasurable G.μ _ hn)
  obtain ⟨B,hBsub,hBm,hBeq⟩ := (tube_nullMeasurable e he G).exists_measurable_subset_ae_eq
  have hm : G.μ.real (B∩F) = G.μ.real (tube e he G) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hBeq,hf] with ω hb hω
    simp only [mem_inter_iff,hω,and_true,hb]
  have hp := tube_price e he G
  refine ⟨B∩F,hBm.inter hF,by rw [hm]; exact hp.1.trans_le hp.2,by rw [hm]; exact hp.2,?_⟩
  intro ω hω joint
  have hd := hsub ω hω.2
  refine ⟨(hd joint).1,?_⟩
  exact corridor joint e he (arm G joint) (completed G hG joint) ω (hd joint).1
    (fun t ht ↦ tube_driver e he G hG ω (hBsub hω.1) hd joint t ht)

end
end MindFormal.CoholdingCH1.Controls
