import MindFormal.Example.ReceptionExtension.Prefix
import MindFormal.Tools.ContinuousSourceMean

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory ProbabilityTheory BrownianFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Ω : Type*} [MeasurableSpace Ω]

def active (c : Coord) : Bool := match c with
  | .inr (.inr (.inr _)) => false
  | _ => true

theorem active_count : Fintype.card {c : Coord // active c}=10 := by decide +kernel

/-- The ten original scalar innovations, as a measurable finite-horizon
event on their common completed ground. Trace rows have no innovation. -/
def noiseEvent (G : EquationGround Ω Coord) (ε e : ℝ) (H : ℝ≥0) : Set Ω :=
  {ω | ∀ c : {c : Coord // active c},
    ‖ε • sourceWindow H (continuousSources G.brownian ω c.val)‖≤ e}

theorem noiseEvent_measurable (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ε e : ℝ) (H : ℝ≥0) : MeasurableSet (noiseEvent G ε e H) := by
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩
  unfold noiseEvent
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro c
  exact measurableSet_le
    (((sourceWindow_measurable H).comp
      ((measurable_pi_apply c.val).comp (hB.continuousSources_measurable hG))).const_smul ε).norm
    measurable_const

theorem noiseEvent_bound (G : EquationGround Ω Coord) {ε e : ℝ} {H : ℝ≥0} {ω : Ω}
    (he : 0≤ e) (hω : ω∈noiseEvent G ε e H) (c : Coord) (hc : active c)
    (t : ℝ≥0) (ht : t≤ H) : |ε*continuousSources G.brownian ω c t|≤ e := by
  have hh := ((ContinuousMap.norm_le _ he).mp (hω ⟨c,hc⟩)) ⟨t,bot_le,ht⟩
  exact hh

/-- The exact weak maximal charge of a single original source. Its
second moment is computed from the Brownian covariance, and scaling retains
the positive amplitude used by the source family. -/
theorem source_stray (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (c : Coord) (ε e : ℝ) (he : 0< e) (H : ℝ≥0) :
    G.μ.real {ω | ∃ t≤ H, e < |ε*continuousSources G.brownian ω c t|}≤ H*ε^2/e^2 := by
  let := G.probability
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian,G.adapted,G.joint_independent,G.future_independent⟩
  have hL : MemLp (G.brownian c H) 2 G.μ :=
    ((G.isBrownian c).isGaussianProcess.hasGaussianLaw_eval H).memLp_two
  have hLc : MemLp (fun ω ↦ continuousSources G.brownian ω c H) 2 G.μ :=
    hL.ae_eq (hB.continuousSources_eq.mono fun _ h ↦ (h c H).symm)
  have hm : (∫ ω, (continuousSources G.brownian ω c H)^2 ∂G.μ)=(H:ℝ) := by
    rw [integral_congr_ae (hB.continuousSources_eq.mono fun _ h ↦ congrArg (·^2) (h c H))]
    have hv := (G.isBrownian c).covariance_eval H H
    simp only [covariance,(G.isBrownian c).integral_eval,sub_zero,min_self] at hv
    simpa only [pow_two] using hv
  have hscaled : (∫ ω, (ε*continuousSources G.brownian ω c H)^2 ∂G.μ)=H*ε^2 := by
    simp only [mul_pow,integral_const_mul,hm]
    ring
  have hs := martingale_stray
    (Martingale.smul ε (hB.continuousSources_martingale hG c))
    (Filter.Eventually.of_forall fun ω ↦ continuous_const.mul
      (continuousSources G.brownian ω c).continuous) H (hLc.const_mul ε) he
  simpa only [Pi.smul_apply,smul_eq_mul,hscaled] using hs

/-- RV1.8's exact union bill: ten rows for horizon 2h, clipped at one.
The pair shares these sources, so the probability charge is paid once. -/
theorem noiseEvent_probability (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ε e h : ℝ) (he : 0< e) (hh : 0< h) :
    1-min 1 (20*ε^2*h/e^2)≤ G.μ.real (noiseEvent G ε e ⟨2*h,by positivity⟩) := by
  let := G.probability
  let H : ℝ≥0 := ⟨2*h,by positivity⟩
  let bad := fun c : {c : Coord // active c} ↦
    {ω | ∃ t≤ H, e < |ε*continuousSources G.brownian ω c.val t|}
  have hsub : (noiseEvent G ε e H)ᶜ ⊆ ⋃ c, bad c := by
    intro ω hω
    change ¬∀ c : {c : Coord // active c},
      ‖ε • sourceWindow H (continuousSources G.brownian ω c.val)‖≤ e at hω
    push Not at hω
    obtain ⟨c,hc⟩ := hω
    have hp : ¬∀ t : Icc (0:ℝ≥0) H,
        ‖(ε • sourceWindow H (continuousSources G.brownian ω c.val)) t‖≤ e :=
      fun ht ↦ (not_le_of_gt hc) ((ContinuousMap.norm_le _ he.le).mpr ht)
    push Not at hp
    obtain ⟨t,ht⟩ := hp
    exact mem_iUnion.mpr ⟨c,t.val,t.property.2,ht⟩
  have hb : G.μ.real (noiseEvent G ε e H)ᶜ ≤ 20*ε^2*h/e^2 := by
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
    calc
      _ ≤ ∑ _c : {c : Coord // active c}, H*ε^2/e^2 :=
        Finset.sum_le_sum fun c _ ↦ source_stray G hG c.val ε e he H
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,active_count,nsmul_eq_mul];
                  change (10:ℝ)*((2*h)*ε^2/e^2)=_; ring
  have hclip : G.μ.real (noiseEvent G ε e H)ᶜ ≤ min 1 (20*ε^2*h/e^2) :=
    le_min (measureReal_le_one) hb
  rw [measureReal_compl (noiseEvent_measurable G hG ε e H)] at hclip
  simp only [probReal_univ] at hclip
  change 1-min 1 (20*ε^2*h/e^2)≤G.μ.real (noiseEvent G ε e H)
  linarith

end
end MindFormal.ReceptionExtension
