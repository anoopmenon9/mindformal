import MindFormal.Tools.Moments
import MindFormal.Equations.ReportIllustrations
import MindFormal.Equations.AssembledDrift
import MindFormal.Equations.NativeCore
import MindFormal.Equations.NativeReads
import MindFormal.Run.CompleteRunConstantAmplitude
import MindFormal.Run.FrozenBrownianEvent
import MindFormal.Run.FrozenRun
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
attribute [local instance] Classical.propDecidable
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.15 step 3: the actual next recorded label, with no deadline-time
condition added to the reported conditional response probability. -/
def LiveData.label (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) : Set Ω := {z | (C.record k z).2 = Sum.inl i}

/-- 02.15 step 3: an opportunity event with reference margins from (15.3)
forces the actual forward label on its good part. Its opportunity mass a and
joint failure <=a epsilon give a(1-epsilon) as the response lower bound.
recallScoreCalibration is the explicit missing identification of the learned
route/remaining pause with these reference scores, supplied separately for
each eligible opportunity, not proved here. L,U are its logarithmic window. -/
theorem live_02_15_opportunity (C : LiveData Ω N n T Λ J 𝒩)
    (k : ℕ) (forward backward : Fin N) (hne : forward ≠ backward)
    (eligible : Set Ω) (he : MeasurableSet eligible) {a ε L U : ℝ}
    (hmass : C.data.μ.real eligible = a)
    (hfailure : C.data.μ.real (eligible ∩ C.goodᶜ) ≤ a*ε)
    (recallScoreCalibration : ∀ z ∈ eligible,
      LiveWindowCalibration C k forward L U) :
    a*(1-ε) ≤ C.data.μ.real (C.label k forward) ∧
      C.data.μ.real (C.label k backward) ≤ 1-a*(1-ε) := by
  have hgood := (live_good_spec C).1
  have hg : eligible ∩ C.good ⊆ C.label k forward := by
    intro z hz
    let m := recallScoreCalibration z hz.1
    exact (live_window_on_good C k forward m.margins m.release hz.2).1
  have hd : C.label k backward ⊆ (eligible ∩ C.good)ᶜ := by
    intro z hz hze
    have h := hg hze
    have heq : Sum.inl forward = (Sum.inl backward : Fin N ⊕ Unit) := h.symm.trans hz
    exact hne (Sum.inl.inj heq)
  have hsplit : C.data.μ.real (eligible ∩ C.good) +
      C.data.μ.real (eligible ∩ C.goodᶜ) = a := by
    have hdj : Disjoint (eligible ∩ C.good) (eligible ∩ C.goodᶜ) := by
      exact Set.disjoint_left.mpr (fun _ hx hy ↦ hy.2 hx.2)
    rw [← hmass,← measureReal_union hdj (he.inter hgood.compl)]
    congr 1
    ext z; simp only [mem_union,mem_inter_iff,mem_compl_iff]; tauto
  have hl := measureReal_mono (μ := C.data.μ) hg
  have hu := measureReal_mono (μ := C.data.μ) hd
  have hc := probReal_add_probReal_compl (μ := C.data.μ) (he.inter hgood)
  constructor <;> nlinarith

/-- 02.15 (15.3) and the reported opportunity-adjusted order: two actual
opportunity populations CF,CB, eligible fractions aF,aB, joint failure rates
aF epsilon,aB epsilon and source strict margin (aF+aB)(1-epsilon)>1 give
CRP(+1)>CRP(-1). The named recallScoreCalibration hypotheses supply the
unproved learning/recall-score identification in each population, including
the actual native pause bounds; no Tube or observed winner is a premise. -/
theorem live_02_15 (CF CB : LiveData Ω N n T Λ J 𝒩)
    (kF kB : ℕ) (forward backward : Fin N) (hne : forward ≠ backward)
    (EF EB : Set Ω) (hEF : MeasurableSet EF) (hEB : MeasurableSet EB)
    {aF aB ε LF UF LB UB : ℝ}
    (hF : CF.data.μ.real EF = aF) (hB : CB.data.μ.real EB = aB)
    (hbadF : CF.data.μ.real (EF ∩ CF.goodᶜ) ≤ aF*ε)
    (hbadB : CB.data.μ.real (EB ∩ CB.goodᶜ) ≤ aB*ε)
    (recallScoreCalibrationF : ∀ z ∈ EF, LiveWindowCalibration CF kF forward LF UF)
    (recallScoreCalibrationB : ∀ z ∈ EB, LiveWindowCalibration CB kB forward LB UB)
    (opportunityMargin : 1 < (aF+aB)*(1-ε)) :
    CB.data.μ.real (CB.label kB backward) < CF.data.μ.real (CF.label kF forward) := by
  have hf := (live_02_15_opportunity CF kF forward backward hne EF hEF
    hF hbadF recallScoreCalibrationF).1
  have hb := (live_02_15_opportunity CB kB forward backward hne EB hEB
    hB hbadB recallScoreCalibrationB).2
  nlinarith

/-- 02.16 (16.5): actual native press counts in a finite test window,
obtained by filtering the finite native index cap for the observed label. -/
def LiveData.count (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N) (z : Ω) : ℕ :=
  ((Finset.range (1+⌊(C.horizon : ℝ)/C.data.pause false⌋₊)).filter
    (fun k ↦ (C.record k z).2 = Sum.inl i)).card

/-- 02.16 (16.5): the observed ratio, used only after conditioning on a
positive total press count. The algebraic zero denominator has no reported
statistical meaning and is not included in the defined-trial conditional mean. -/
def LiveData.pressRatio (C B : LiveData Ω N n T Λ J 𝒩)
    (i : Fin N) (z : Ω) : ℝ :=
  (C.count i z : ℝ)/((C.count i z : ℝ)+(B.count i z : ℝ))

/-- 02.16 (16.5): any actual finite press-count ratio lies in [0,1].
Counts come from constructed records, with all nonnegative denominators
handled, including the algebraic value at a zero denominator. -/
theorem live_pressRatio_bounds (C B : LiveData Ω N n T Λ J 𝒩) (i : Fin N) (z : Ω) :
    C.pressRatio B i z ∈ Icc 0 1 := by
  unfold LiveData.pressRatio
  have hn : 0 ≤ (C.count i z : ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ (B.count i z : ℝ) := Nat.cast_nonneg _
  constructor
  · exact div_nonneg hn (add_nonneg hn hb)
  · exact div_le_one_of_le₀ (by linarith) (add_nonneg hn hb)

/-- 02.16 (16.5): on a supplied actual defined-trial probability measure,
a [0,1] read equal to r on a measurable good set has mean within its bad
mass of r. Integrability, 0<=r<=1 and the bad mass p are explicit; this
is only the bounded-read integration step, independent of press dynamics. -/
theorem live_bounded_mean {Ψ : Type*} [MeasurableSpace Ψ]
    (μ : Measure Ψ) [IsProbabilityMeasure μ] (good : Set Ψ) (hg : MeasurableSet good)
    (X : Ψ → ℝ) (hi : Integrable X μ) (hb : ∀ z, X z ∈ Icc 0 1)
    {r p : ℝ} (hr : r ∈ Icc 0 1) (hp : μ.real goodᶜ ≤ p)
    (heq : ∀ z ∈ good, X z = r) :
    r-p ≤ ∫ z, X z ∂μ ∧ (∫ z, X z ∂μ) ≤ r+p := by
  have hlo := bounded_read_gap μ good hg (fun z ↦ X z-r) (hi.sub (integrable_const _))
    (gap := 0) (bound := 1) (ε := p) le_rfl zero_le_one hp
    (fun z hz ↦ by rw [heq z hz]; simp) (fun z _ ↦ by linarith [(hb z).1,hr.2])
  have hup := bounded_read_gap μ good hg (fun z ↦ r-X z) ((integrable_const _).sub hi)
    (gap := 0) (bound := 1) (ε := p) le_rfl zero_le_one hp
    (fun z hz ↦ by rw [heq z hz]; simp) (fun z _ ↦ by linarith [(hb z).2,hr.1])
  rw [integral_sub hi (integrable_const _)] at hlo
  rw [integral_sub (integrable_const _) hi] at hup
  simp only [integral_const,probReal_univ,one_smul,zero_mul,one_mul,zero_sub] at hlo hup
  constructor <;> linarith

/-- 02.16 (16.5): for constructed test/baseline runs, the conditional mean
press ratio differs from n/(n+B0) by at most p. definedTrials is exactly the
positive actual total count, measurable and of positive mass; the ratio is
integrable for its normalized measure. nativePressFloorIdentification names
the still-unproved step from (16.4), the x-a_v v press-score bounds,
endpoint/count-boundary clearance and persistent eligibility after release
to the two actual counts n,B0 on the common corridor. It is supplied, not
proved; it is a count identity, not a mean or probability-order assumption. -/
theorem live_02_16 (C B : LiveData Ω N n T Λ J 𝒩) (i : Fin N)
    (definedTrials : Set Ω)
    (hdefined : definedTrials = {z | 0 < C.count i z+B.count i z})
    (hd : MeasurableSet definedTrials) (hpos : 0 < C.data.μ.real definedTrials)
    (npress baseline : ℕ) (hb : 0 < baseline)
    (nativePressFloorIdentification : ∀ z ∈ C.good,
      C.count i z = npress ∧ B.count i z = baseline)
    (hi : Integrable (C.pressRatio B i) (cond C.data.μ definedTrials)) :
    let r := (npress : ℝ)/((npress : ℝ)+(baseline : ℝ))
    r-C.control.failure ≤ ∫ z, C.pressRatio B i z ∂(cond C.data.μ definedTrials) ∧
    (∫ z, C.pressRatio B i z ∂(cond C.data.μ definedTrials)) ≤ r+C.control.failure := by
  have hne : C.data.μ definedTrials ≠ 0 := by
    intro h; have : C.data.μ.real definedTrials = 0 := by simp [Measure.real,h]
    linarith
  let := cond_isProbabilityMeasure (μ := C.data.μ) hne
  have hsub : C.good ⊆ definedTrials := by
    intro z hz
    rw [hdefined]; change 0 < C.count i z+B.count i z
    rw [(nativePressFloorIdentification z hz).1,(nativePressFloorIdentification z hz).2]
    omega
  have hbad := live_cond_failure_of_good_subset C.data.μ definedTrials C.good hd
    (live_good_spec C).1 hpos hsub (live_good_spec C).2.2
  refine live_bounded_mean (cond C.data.μ definedTrials) C.good (live_good_spec C).1
    (C.pressRatio B i) hi (live_pressRatio_bounds C B i) ?_ hbad ?_
  · constructor
    · positivity
    · exact div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro z hz
    simp only [LiveData.pressRatio,(nativePressFloorIdentification z hz).1,
      (nativePressFloorIdentification z hz).2]

/-- 02.17 (17.1): actual R2 latency, measured from onset s, is in
[max(r2minus,r1minus+theta-s), max(r2plus,r1plus+theta-s)] with probability
at least 1-failure. postTargetScoreCalibration explicitly supplies the
unproved translation of the source's post-completion target swap, persistent
R2 and rival margins to reference windows. Its second window starts at its
own phase and uses the constructed first event plus theta, not a forced act. -/
theorem live_02_17 (C : LiveData Ω N n T Λ J 𝒩) (i j : Fin N)
    (s r₁minus r₁plus r₂minus r₂plus : ℝ)
    (first : LiveWindowMargins C i r₁minus r₁plus) (hfirst : first.phase = 0)
    (postTargetScoreCalibration : LiveWindowMargins C j (s+r₂minus)
      (max (s+r₂plus) (r₁plus+C.data.pause false)))
    (hphase : postTargetScoreCalibration.phase ≤ r₁minus+C.data.pause false) :
    1-C.control.failure ≤ C.data.μ.real {z |
      (C.record 1 z).2 = Sum.inl j ∧
      (C.record 1 z).1-s ∈ Icc (max r₂minus (r₁minus+C.data.pause false-s))
        (max r₂plus (r₁plus+C.data.pause false-s))} := by
  have hh := live_two_windows C i j first postTargetScoreCalibration hfirst hphase
    (le_max_right _ _)
  refine (live_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hw := (hh hz).2
  refine ⟨hw.1,?_,?_⟩
  · have hlo := max_le_iff.mp hw.2.1
    exact max_le (by linarith [hlo.1]) (by linarith [hlo.2])
  · have heq : max (s+r₂plus) (r₁plus+C.data.pause false)-s =
        max r₂plus (r₁plus+C.data.pause false-s) := by
      rw [← max_sub_sub_right]; congr 1; ring
    rw [← heq]
    exact sub_le_sub_right hw.2.2 s

/-- 02.18 (18.6): simultaneous correct native orientation action and no
sensory awareness have probability >=1-failure. The sensory reference stays
below its actual awareness bar by the computed state error; the action margin is the source's
deadline/persistent winner/rival score window on the same corridor.
orientationScoreCalibration supplies, and does not prove, the learned raw
load/full-pool bounds' identification with that reference window. -/
theorem live_02_18 (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ)
    (correct sensory : Fin N) {L U : ℝ}
    (orientationScoreCalibration : LiveWindowCalibration C k correct L U)
    (sensoryMargin : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      C.reference.path.IccExtend C.horizon.coe_nonneg t (.inr (.inl sensory))+
        C.control.error < C.data.reads.awarenessBar) :
    1-C.control.failure ≤ C.data.μ.real {z | z ∈ C.act k correct L U ∧
      ∀ t ∈ Icc 0 (C.horizon : ℝ),
        (C.data.toPhysicalNoiseData.globalData z).state t (.inr (.inl sensory)) <
          C.data.reads.awarenessBar} := by
  refine (live_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  refine ⟨live_window_on_good C k correct orientationScoreCalibration.margins
    orientationScoreCalibration.release hz,?_⟩
  intro t ht
  have he := (abs_le.mp (C.control.stateTube.distance z hz (.inr (.inl sensory)) t ht)).2
  have hm := sensoryMargin t ht
  linarith

/-- 02.19 F7--F8: the source's shifted inverse-read thresholds and native
remaining pause determine the fan latency endpoints. fanScoreCalibration
names the missing identification of the learned full-pool target and local
inverse read with the deterministic score margins; it supplies no actual
event. Its window lower is the crossing alone, so a release-limited lower
bound does not incorrectly require subthreshold scores until release. -/
structure LiveFanWindow (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N) where
  d : ℝ
  ν : ℝ
  target : ℝ
  start : ℝ
  bminus : ℝ
  bplus : ℝ
  rminus : ℝ
  rplus : ℝ
  onset_nonneg : 0 ≤ d
  rate_pos : 0 < ν
  release_nonneg : 0 ≤ rminus
  release_order : rminus ≤ rplus
  start_lower : start < bminus
  thresholds : bminus ≤ bplus
  headroom : bplus < target
  fanScoreCalibration : LiveWindowCalibration C k i
    (d+passageTime ν target start bminus)
    (d+max rplus (passageTime ν target start bplus))
  actual_release_lower : ∀ z ∈ C.good, d+rminus ≤ (C.schedule z).release k

/-- 02.19 F8: the source fan lower endpoint, including preparation and pause. -/
def LiveFanWindow.lower {C : LiveData Ω N n T Λ J 𝒩} {k : ℕ} {i : Fin N}
    (F : LiveFanWindow C k i) : ℝ :=
  F.d+max F.rminus (passageTime F.ν F.target F.start F.bminus)

/-- 02.19 F8: the source fan upper endpoint, including preparation and pause. -/
def LiveFanWindow.upper {C : LiveData Ω N n T Λ J 𝒩} {k : ℕ} {i : Fin N}
    (F : LiveFanWindow C k i) : ℝ :=
  F.d+max F.rplus (passageTime F.ν F.target F.start F.bplus)

/-- 02.19 F8: under the source F7 headroom and inverse-read calibration
in F, the actual correct native action lies in [L_n,U_n] with probability
>=1-failure. The full run, corridor and native schedule are constructed.
The named fanScoreCalibration remains supplied; this is finite-horizon
correctness and latency, with no assertion about unrestricted means. -/
theorem live_02_19_finite (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    (F : LiveFanWindow C k i) :
    C.good ⊆ C.act k i F.lower F.upper ∧
      1-C.control.failure ≤ C.data.μ.real (C.act k i F.lower F.upper) := by
  have hh := live_release_window C k i F.fanScoreCalibration F.actual_release_lower
  have he : max (F.d+passageTime F.ν F.target F.start F.bminus) (F.d+F.rminus) =
      F.lower := by simp only [LiveFanWindow.lower,← max_add_add_left,max_comm]
  rw [he] at hh
  exact ⟨hh,(live_good_spec C).2.1.trans (measureReal_mono hh)⟩

/-- 02.19 F9: the unrestricted correct-trial mean is bounded by
L_n(1-epsilon) and U_n+M sqrt(epsilon). F supplies exactly the finite F8
certificate. correctTrials is a measurable positive actual scoring group
containing the certified correct window. Almost-sure global completion,
MemLp 2 for the UNCENSORED actual native latency and its conditional second
moment <=M squared are explicit tail hypotheses, supplied and not derived
from the corridor. The same epsilon survives conditioning on correctness. -/
theorem live_02_19_mean (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    (F : LiveFanWindow C k i) (correctTrials : Set Ω)
    (hc : MeasurableSet correctTrials) (hp : 0 < C.data.μ.real correctTrials)
    (scoredCorrectWindow : C.act k i F.lower F.upper ⊆ correctTrials)
    (_completion : ∀ᵐ z ∂(cond C.data.μ correctTrials),
      (C.data.toPhysicalNoiseData.globalData z).event false k ≠ none)
    (tailL2 : MemLp (C.latency k) 2 (cond C.data.μ correctTrials))
    {M : ℝ} (hM : 0 ≤ M)
    (conditionalSecondMoment : (∫ z, C.latency k z^2 ∂(cond C.data.μ correctTrials)) ≤ M^2) :
    F.lower*(1-C.control.failure) ≤ ∫ z, C.latency k z ∂(cond C.data.μ correctTrials) ∧
      (∫ z, C.latency k z ∂(cond C.data.μ correctTrials)) ≤
        F.upper+M*Real.sqrt C.control.failure := by
  have hne : C.data.μ correctTrials ≠ 0 := by
    intro h; have : C.data.μ.real correctTrials = 0 := by simp [Measure.real,h]
    linarith
  let := cond_isProbabilityMeasure (μ := C.data.μ) hne
  have hf := (live_02_19_finite C k i F).1
  have hg := live_good_spec C
  have hbad := live_cond_failure_of_good_subset C.data.μ correctTrials C.good hc hg.1 hp
    (hf.trans scoredCorrectWindow) hg.2.2
  have hl : 0 ≤ F.lower := add_nonneg F.onset_nonneg
    (F.release_nonneg.trans (le_max_left _ _))
  have hu : 0 ≤ F.upper := add_nonneg F.onset_nonneg
    ((F.release_nonneg.trans F.release_order).trans (le_max_left _ _))
  exact live_window_mean (cond C.data.μ correctTrials) C.good hg.1 (C.latency k)
    (live_latency_nonneg C k) tailL2 hl hu hM conditionalSecondMoment hbad
    (fun z hz ↦ (live_act_latency C k i F.lower F.upper (hf hz)).1)

end
end MindFormal
