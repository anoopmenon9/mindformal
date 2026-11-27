import MindFormal.Tools.ScalarExit.ContinuousGround
import MindFormal.Tools.ScalarExit.Horizon
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

def blockBill (ν d υ L : ℝ) (H h : ℝ≥0) : ℝ :=
  ((gaussianReal 0 h).real {z | |(2*υ)*z| ≤ 2*L+ν*(|d|+L)*h})^⌊H/h⌋₊

/-- The joint OC1.15 reference bill: both scale probabilities and a single
outer-exit failure charge on the same completed Brownian ground. -/
theorem reference_bill {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (complete : ∀ s : Set Ω, μ s=0 → MeasurableSet[ℱ 0] s) (j : J)
    {ν υ d L e : ℝ} (hν : 0 ≤ ν) (hυ : υ ≠ 0) (he : 0 ≤ e) (hL : 2*e<L)
    (H h : ℝ≥0) (hh : 0<h)
    (good : Set Ω) (hg : MeasurableSet good) {ε : ℝ} (mass : 1-ε ≤ μ.real good) :
    let Z := ouPath ν d 0 (2*υ) (fun t ω ↦ BrownianFiltration.continuousSources B ω j t)
    let outer := levelHit (fun t ω ↦ |Z t ω|) (L+2*e)
    let G := good ∩ {ω | outer ω ≤ H}
    MeasurableSet G ∧ 1-(ε+blockBill ν d υ (L+2*e) H h) ≤ μ.real G ∧
      μ.real {ω | stoppedValue Z (levelHit (fun t ω ↦ |Z t ω-2*e|) L) ω=L+2*e}=
        probability (ν/(4*υ^2)) d (-L+2*e) (L+2*e) 0 ∧
      μ.real {ω | stoppedValue Z (levelHit (fun t ω ↦ |Z t ω+2*e|) L) ω=L-2*e}=
        probability (ν/(4*υ^2)) d (-L-2*e) (L-2*e) 0 := by
  let C := fun j t ω ↦ BrownianFiltration.continuousSources B ω j t
  let Z := ouPath ν d 0 (2*υ) (C j)
  have hC := continuous_ground hB complete
  have hc : ∀ ω, Continuous fun t ↦ C j t ω :=
    fun ω ↦ (BrownianFiltration.continuousSources B ω j).continuous
  have hza : StronglyAdapted ℱ Z := ouPath_adapted _ _ _ _ _ (hC.adapted j) hc
  have hzc : ∀ ω, Continuous fun t ↦ Z t ω := ouPath_continuous _ _ _ _ _ hc
  have hm := (isStoppingTime_levelHit
    (fun t ↦ continuous_abs.comp_stronglyMeasurable (hza t)) (fun ω ↦ (hzc ω).abs) (L+2*e)).measurableSet_le H
  have hm' : MeasurableSet {ω | levelHit (fun t ω ↦ |Z t ω|) (L+2*e) ω ≤ H} := ℱ.le H _ hm
  have tail := horizon_exit_bound (L := L+2*e) hC j Z hza hzc hν H h hh
    (fun ω s t _ ↦ ou_increments C j Z hzc ν d 0 (2*υ) (ouPath_equation _ _ _ _ _ hc) ω s t)
  refine ⟨hg.inter hm',?_,?_,?_⟩
  · have hs : good ⊆ (good ∩ {ω | levelHit (fun t ω ↦ |Z t ω|) (L+2*e) ω ≤ H}) ∪
        {ω | (H:WithTop ℝ≥0)<levelHit (fun t ω ↦ |Z t ω|) (L+2*e) ω} := by
      intro ω hω
      by_cases hx : levelHit (fun t ω ↦ |Z t ω|) (L+2*e) ω ≤ H
      · exact Or.inl ⟨hω,hx⟩
      · exact Or.inr (lt_of_not_ge hx)
    have hu := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
    change 1-(ε+blockBill ν d υ (L+2*e) H h) ≤
      μ.real (good ∩ {ω | levelHit (fun t ω ↦ |Z t ω|) (L+2*e) ω ≤ H})
    dsimp only [blockBill]
    linarith
  · have hp := completed_ground_exit (d := d) hB complete j hν hυ
      (by linarith : -L+2*e<L+2*e) (by constructor <;> linarith : (0:ℝ) ∈ Icc (-L+2*e) (L+2*e))
    have hc' : (-L+2*e+(L+2*e))/2=2*e := by ring
    have hw : ((L+2*e)-(-L+2*e))/2=L := by ring
    simpa only [hc',hw] using hp
  · have hp := completed_ground_exit (d := d) hB complete j hν hυ
      (by linarith : -L-2*e<L-2*e) (by constructor <;> linarith : (0:ℝ) ∈ Icc (-L-2*e) (L-2*e))
    have hc' : (-L-2*e+(L-2*e))/2= -(2*e) := by ring
    have hw : ((L-2*e)-(-L-2*e))/2=L := by ring
    simpa only [hc',hw,sub_neg_eq_add] using hp

end
end MindFormal.ScalarExit
