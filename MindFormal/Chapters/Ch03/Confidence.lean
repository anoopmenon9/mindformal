import MindFormal.Chapters.Ch03.Sheet
import Mathlib.MeasureTheory.Integral.Prod
import MindFormal.Run.FrozenRun
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 03.18 FR4--FR10: a positive actual reported confidence group and its
own conditional preparation/future failure budget. The prompt is its actual
reconsideration onset. ratingGroupIdentification ties the group to an actual
global rating label. groupLeadRetentionCalibration names the missing step
from the initial-lead categories, preserved supports, attained starts,
FR6--FR9 target bounds and FR10 races to these reference score windows at
that prompt; it supplies no final label or probability order. -/
structure LiveConfidenceGroup (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (winner : Fin N) where
  group : Set Ω
  measurable : MeasurableSet group
  positive : 0 < C.data.μ.real group
  ratingSlot : ℕ
  ratingLabel : Fin N
  ratingGroupIdentification : group = {z |
    ((C.data.toPhysicalNoiseData.globalData z).event false ratingSlot).map Prod.snd =
      some ratingLabel}
  prompt : Ω → ℝ
  promptBeforeFinalAct : ∀ z, prompt z ≤ C.latency k z
  lower : ℝ
  upper : ℝ
  releaseMinus : ℝ
  releasePlus : ℝ
  crossingMinus : ℝ
  crossingPlus : ℝ
  rivalCrossingMinus : ℝ
  lower_eq : lower = max releaseMinus crossingMinus
  upper_eq : upper = max releasePlus crossingPlus
  sourceRaceMargin : upper < rivalCrossingMinus
  lower_nonneg : 0 ≤ lower
  failure : ℝ
  groupFailureBudget : C.data.μ.real (group ∩ C.goodᶜ) ≤ failure*C.data.μ.real group
  groupLeadRetentionCalibration : ∀ z ∈ C.good,
    LiveWindowCalibration C k winner (prompt z+lower) (prompt z+upper)

/-- 03.18 FR11: the group's actual elapsed reconsideration time, measured
from its actual prompt to the uncensored global final-answer act. -/
def LiveConfidenceGroup.time {C : LiveData Ω N n T Λ J 𝒩} {k : ℕ} {i : Fin N}
    (G : LiveConfidenceGroup C k i) (z : Ω) : ℝ := C.latency k z-G.prompt z

/-- 03.18 FR8: the actual reported group's normalized probability law.
Its positive mass is a source premise, not assumed equal between groups. -/
def LiveConfidenceGroup.law {C : LiveData Ω N n T Λ J 𝒩} {k : ℕ} {i : Fin N}
    (G : LiveConfidenceGroup C k i) : Measure Ω := cond C.data.μ G.group

instance {C : LiveData Ω N n T Λ J 𝒩} {k : ℕ} {i : Fin N}
    (G : LiveConfidenceGroup C k i) : IsProbabilityMeasure G.law := by
  apply cond_isProbabilityMeasure
  intro h
  have hz : C.data.μ.real G.group = 0 := by simp [Measure.real,h]
  linarith [G.positive]

/-- 03.18 FR8--FR10: normalize the SOURCE joint preparation failure by
the actual group mass, then derive the final label and prompt-relative
window on the good event. groupLeadRetentionCalibration is supplied and
unproved; the actual label and time follow through the constructed native
schedule, and the conditional failure estimate is proved, not reused raw. -/
theorem live_confidence_group (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    (G : LiveConfidenceGroup C k i) :
    G.law.real C.goodᶜ ≤ G.failure ∧
      ∀ z ∈ C.good, G.time z ∈ Icc G.lower G.upper ∧
        ((C.data.toPhysicalNoiseData.globalData z).event false k).map Prod.snd = some i := by
  constructor
  · rw [LiveConfidenceGroup.law,live_cond_real C.data.μ G.group C.goodᶜ G.measurable]
    exact (div_le_iff₀ G.positive).mpr G.groupFailureBudget
  · intro z hz
    let m := G.groupLeadRetentionCalibration z hz
    have hw := live_window_on_good C k i m.margins m.release hz
    have ht := (live_act_latency C k i _ _ hw).1
    exact ⟨⟨by dsimp [LiveConfidenceGroup.time]; linarith [ht.1],
      by dsimp [LiveConfidenceGroup.time]; linarith [ht.2]⟩,live_act_global_label C k i hw⟩

/-- 03.18 FR10 finite-horizon clause: on a product draw from the actual
positive reported groups, low changes to B and high repeats A; each finite
response window has its own conditional failure budget. The displayed
change-probability difference is >=1-pL-pH. A and B differ; their reference
race, lead/retention and actual-rating identifications are explicit in lowGroup,highGroup.
This statement makes no inference about means. -/
theorem live_03_18_finite (CL CH : LiveData Ω N n T Λ J 𝒩) (kL kH : ℕ)
    (A B : Fin N) (hne : B ≠ A)
    (lowGroup : LiveConfidenceGroup CL kL B) (highGroup : LiveConfidenceGroup CH kH A) :
    1-lowGroup.failure ≤ lowGroup.law.real {z |
      lowGroup.time z ∈ Icc lowGroup.lower lowGroup.upper ∧
      ((CL.data.toPhysicalNoiseData.globalData z).event false kL).map Prod.snd = some B} ∧
    1-highGroup.failure ≤ highGroup.law.real {z |
      highGroup.time z ∈ Icc highGroup.lower highGroup.upper ∧
      ((CH.data.toPhysicalNoiseData.globalData z).event false kH).map Prod.snd = some A} ∧
    1-lowGroup.failure-highGroup.failure ≤
      lowGroup.law.real {z | ∃ j, j ≠ A ∧
        ((CL.data.toPhysicalNoiseData.globalData z).event false kL).map Prod.snd = some j}-
      highGroup.law.real {z | ∃ j, j ≠ A ∧
        ((CH.data.toPhysicalNoiseData.globalData z).event false kH).map Prod.snd = some j} := by
  have hl := live_confidence_group CL kL B lowGroup
  have hh := live_confidence_group CH kH A highGroup
  have hml := probReal_add_probReal_compl (μ := lowGroup.law) (live_good_spec CL).1
  have hmh := probReal_add_probReal_compl (μ := highGroup.law) (live_good_spec CH).1
  have hwl := measureReal_mono (μ := lowGroup.law) (show CL.good ⊆ {z |
    lowGroup.time z ∈ Icc lowGroup.lower lowGroup.upper ∧ _} from hl.2)
  have hwh := measureReal_mono (μ := highGroup.law) (show CH.good ⊆ {z |
    highGroup.time z ∈ Icc highGroup.lower highGroup.upper ∧ _} from hh.2)
  refine ⟨by linarith [hl.1],by linarith [hh.1],?_⟩
  have hpl := measureReal_mono (μ := lowGroup.law) (show CL.good ⊆ {z | ∃ j, j ≠ A ∧
    ((CL.data.toPhysicalNoiseData.globalData z).event false kL).map Prod.snd = some j}
      from fun z hz ↦ ⟨B,hne,(hl.2 z hz).2⟩)
  have hsub : {z | ∃ j, j ≠ A ∧
    ((CH.data.toPhysicalNoiseData.globalData z).event false kH).map Prod.snd = some j} ⊆
      CH.goodᶜ := by
    rintro z ⟨j,hj,he⟩ hz
    exact hj (Option.some.inj (he.symm.trans (hh.2 z hz).2))
  have hph := measureReal_mono (μ := highGroup.law) hsub
  linarith [hl.1,hh.1]

/-- 03.18 FR11--FR12: product coupling of the two actual conditional
groups proves the unrestricted mean order. Completion of the final acts,
integrability in the low group, L2 and second moment <=M^2 in the high
group, Delta=LL-UH>0 and (1-p)Delta>M sqrt(p), p=pL+pH, are explicit.
The proof constructs the product measure and charges its bad mass by the
two CONDITIONED budgets; no independence of preparation and rating is used. -/
theorem live_03_18_mean (CL CH : LiveData Ω N n T Λ J 𝒩) (kL kH : ℕ)
    (A B : Fin N) (lowGroup : LiveConfidenceGroup CL kL B) (highGroup : LiveConfidenceGroup CH kH A)
    (_completionL : ∀ᵐ z ∂lowGroup.law,
      (CL.data.toPhysicalNoiseData.globalData z).event false kL ≠ none)
    (_completionH : ∀ᵐ z ∂highGroup.law,
      (CH.data.toPhysicalNoiseData.globalData z).event false kH ≠ none)
    (lowIntegrable : Integrable lowGroup.time lowGroup.law)
    (highL2 : MemLp highGroup.time 2 highGroup.law)
    {M : ℝ} (hM : 0 ≤ M) (secondMoment : (∫ z, highGroup.time z^2 ∂highGroup.law) ≤ M^2)
    (sourceGap : 0 < lowGroup.lower-highGroup.upper)
    (tailMargin : M*Real.sqrt (lowGroup.failure+highGroup.failure) <
      (1-(lowGroup.failure+highGroup.failure))*(lowGroup.lower-highGroup.upper)) :
    (∫ z, highGroup.time z ∂highGroup.law) < ∫ z, lowGroup.time z ∂lowGroup.law := by
  let μ := lowGroup.law.prod highGroup.law
  have hgl := (live_good_spec CL).1
  have hgh := (live_good_spec CH).1
  have hl := live_confidence_group CL kL B lowGroup
  have hh := live_confidence_group CH kH A highGroup
  have hbad : μ.real (CL.good ×ˢ CH.good)ᶜ ≤ lowGroup.failure+highGroup.failure := by
    have hp := probReal_add_probReal_compl (μ := μ) (hgl.prod hgh)
    have hpl := probReal_add_probReal_compl (μ := lowGroup.law) hgl
    have hph := probReal_add_probReal_compl (μ := highGroup.law) hgh
    change (lowGroup.law.prod highGroup.law).real _+_ = 1 at hp
    rw [measureReal_prod_prod] at hp
    have hn : 0 ≤ lowGroup.law.real CL.goodᶜ*highGroup.law.real CH.goodᶜ :=
      mul_nonneg measureReal_nonneg measureReal_nonneg
    have el : lowGroup.law.real CL.good = 1-lowGroup.law.real CL.goodᶜ := by linarith
    have eh : highGroup.law.real CH.good = 1-highGroup.law.real CH.goodᶜ := by linarith
    rw [el,eh] at hp
    nlinarith [hl.1,hh.1]
  have hli : Integrable (fun z : Ω × Ω ↦ lowGroup.time z.1) μ :=
    lowIntegrable.comp_fst highGroup.law
  have hhi : MemLp (fun z : Ω × Ω ↦ highGroup.time z.2) 2 μ :=
    highL2.comp_measurePreserving measurePreserving_snd
  have hhis : Integrable (fun z : Ω × Ω ↦ highGroup.time z.2) μ := hhi.integrable (by norm_num)
  have hs : (∫ z : Ω × Ω, (highGroup.time z.2)^2 ∂μ) ≤ M^2 := by
    rw [integral_prod _ hhi.integrable_sq]
    simpa using secondMoment
  have hgap := live_mean_gap μ (CL.good ×ˢ CH.good) (hgl.prod hgh)
    (fun z : Ω × Ω ↦ lowGroup.time z.1) (fun z : Ω × Ω ↦ highGroup.time z.2)
    (fun z ↦ sub_nonneg.mpr (lowGroup.promptBeforeFinalAct z.1))
    (fun z ↦ sub_nonneg.mpr (highGroup.promptBeforeFinalAct z.2)) hli hhi sourceGap.le hM hs hbad
    (fun z hz ↦ by
      have hlo := (hl.2 z.1 hz.1).1.1
      have hhu := (hh.2 z.2 hz.2).1.2
      linarith)
  rw [integral_prod _ hli,integral_prod _ hhis] at hgap
  simp only [integral_const,probReal_univ,one_smul] at hgap
  linarith

end
end MindFormal
