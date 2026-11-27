import MindFormal.Chapters.Ch02.Responses
import MindFormal.Run.ConstantScalarPassage
import Mathlib.Probability.Kernel.Composition.MeasureComp
import MindTag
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

/-- 03.2 Gaussian comparison: the scalar passage bounds are now on C's
constructed run. Target enclosure, positive horizon and
sigma, nonnegative start/targets, deterministic start and identification of
the primitive scalar driver with sigma times the supplied Brownian process
are explicit. constantScalarPassage supplies all nine fields internally.
These are B6 bounds; exact reflected OU/Gaussian first-hit identities and a
continuous killed-kernel identification are not claimed by this theorem. -/
theorem live_03_2_scalar (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N)
    (a lo hi start σ : ℝ) (he : ScalarTargetEnclosure C.control i a lo hi)
    (hH : 0 < C.horizon) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hs : 0 ≤ start) (hσ : 0 < σ)
    (hstart : ∀ z, mindActivity (C.data.toPhysicalNoiseData.start z).val i = start)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B C.data.toPhysicalNoiseData.μ)
    (hnoise : ∀ᵐ z ∂C.data.toPhysicalNoiseData.μ, ∀ t : HorizonTime (C.horizon : ℝ),
      actualScalarDriver C.data.toPhysicalNoiseData C.horizon i z t-
        actualScalarDriver C.data.toPhysicalNoiseData C.horizon i z
          ⟨0,le_rfl,C.horizon.coe_nonneg⟩ = σ*B ⟨t,t.property.1⟩ z) :
    scalarPassageLower C.horizon (actualScalarRate C.data.toPhysicalNoiseData) σ start lo a-
        C.control.failure ≤ C.data.μ.real {z | ∃ t ∈ Icc 0 (C.horizon : ℝ),
          a ≤ (actualScalarPath C.data.toPhysicalNoiseData C.horizon i z).IccExtend
            C.horizon.coe_nonneg t} ∧
      C.data.μ.real {z | ∃ t ∈ Icc 0 (C.horizon : ℝ),
          a ≤ (actualScalarPath C.data.toPhysicalNoiseData C.horizon i z).IccExtend
            C.horizon.coe_nonneg t} ≤
        scalarPassageUpper C.horizon (actualScalarRate C.data.toPhysicalNoiseData) σ start hi a+
          C.control.failure := by
  exact constant_scalar_passage_sandwich C.control i a lo hi start σ he hH hlo hhi hs hσ
    hstart B hB hnoise

/-- 03.2: actual survival means no global first native act by this horizon.
The horizon varies independently of the reference corridor used for bounds. -/
def LiveData.safe (C : LiveData Ω N n T Λ J 𝒩) (H : ℝ≥0) : Set Ω :=
  {z | (C.data.toPhysicalNoiseData.globalData z).finiteEvent H false 0 = none}

/-- 03.2: the distribution of complete-history encodings on surviving
actual native paths. The encoding must include both clocks for a kernel
interpretation; no Markov assertion follows from this definition alone. -/
def LiveData.survivingLaw (C : LiveData Ω N n T Λ J 𝒩)
    {S : Type*} [MeasurableSpace S] (times : ℕ → ℝ≥0)
    (history : ℕ → Ω → S) (k : ℕ) : Measure S :=
  (C.data.μ.restrict (C.safe (times k))).map (history k)

/-- 03.2 killed-history iteration: a supplied killed transition on COMPLETE
history gives the actual surviving law by its iterated action. The exact
missing step is killedKernelIdentification: each actual restricted history
law advances by this kernel, including the true native exit rule, both
release clocks and the read coupling. It is supplied, not proved from scalar
passage or a physical-state Markov assumption. Measurable history encodings
then give survival as the total mass of that iterated law. -/
theorem live_03_2_killed (C : LiveData Ω N n T Λ J 𝒩)
    {S : Type*} [MeasurableSpace S] (times : ℕ → ℝ≥0)
    (history : ℕ → Ω → S) (hhistory : ∀ k, Measurable (history k))
    (killed : ProbabilityTheory.Kernel S S)
    (killedKernelIdentification : ∀ k,
      C.survivingLaw times history (k+1) =
        (C.survivingLaw times history k).bind (fun s ↦ killed s)) (k : ℕ) :
    C.survivingLaw times history k =
      (fun ν : Measure S ↦ ν.bind (fun s ↦ killed s))^[k]
        (C.survivingLaw times history 0) ∧
      C.data.μ (C.safe (times k)) =
        ((fun ν : Measure S ↦ ν.bind (fun s ↦ killed s))^[k]
          (C.survivingLaw times history 0)) univ := by
  have h (j : ℕ) : C.survivingLaw times history j =
      (fun ν : Measure S ↦ ν.bind (fun s ↦ killed s))^[j]
        (C.survivingLaw times history 0) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [killedKernelIdentification,ih,Function.iterate_succ_apply']
  refine ⟨h k,?_⟩
  rw [← h k,LiveData.survivingLaw,Measure.map_apply (hhistory k) MeasurableSet.univ]
  simp

/-- 03.7 P1: first-action presence at the actual horizon, not a separate
scalar threshold time or a frozen reference event. -/
def LiveData.hit (C : LiveData Ω N n T Λ J 𝒩) : Set Ω :=
  {z | ((C.schedule z).search 0).event ≠ none}

/-- 03.7 P1: actual native output qualification at a real deadline. -/
def LiveData.qualifies (C : LiveData Ω N n T Λ J 𝒩) (t : ℝ) : Set Ω :=
  {z | ∃ i, 0 ≤ C.data.reads.guards false
    ((C.data.toPhysicalNoiseData.globalData z).realPath t) i}

/-- 03.7: the deadline-hit event for constant noise, under the name the constant case's
statements use. -/
def LiveBodyData.hit (C : LiveBodyData Ω N n T Λ J) : Set Ω := C.toLiveData.hit

/-- 03.7: the qualifying event for constant noise, under the name the constant case's
statements use. -/
def LiveBodyData.qualifies (C : LiveBodyData Ω N n T Λ J) (t : ℝ) : Set Ω :=
  C.toLiveData.qualifies t

/-- For any case of noise. At the constant case this theorem is
`live_03_7_hit_iff`. -/
theorem live_03_7_hit_iff_general (C : LiveData Ω N n T Λ J 𝒩) (z : Ω) :
    z ∈ C.hit ↔ ∃ t ∈ Icc 0 (C.horizon : ℝ), z ∈ C.qualifies t := by
  constructor
  · intro hz
    cases he : ((C.schedule z).search 0).event with
    | none => exact False.elim (hz he)
    | some p =>
      have ha := ((C.schedule z).search 0).attained p.1 p.2 he
      rw [(C.schedule z).initial_release] at ha
      exact ⟨p.1,⟨ha.1,ha.2.1⟩,p.2,ha.2.2⟩
  · rintro ⟨t,ht,i,hi⟩
    obtain ⟨s,j,he,_⟩ := native_qualified_by ((C.schedule z).search 0)
      ⟨by simpa only [(C.schedule z).initial_release] using ht.1,ht.2⟩ i hi
    exact fun hn ↦ by rw [hn] at he; cases he

/-- 03.7 P1: actual first-action presence is exactly some qualification
on [0,H]. The constructed schedule supplies initial release, attainment and
deferral, including the empty-output and H=0 cases; no Native premise remains. -/
@[clause "03.7" 1]
theorem live_03_7_hit_iff (C : LiveBodyData Ω N n T Λ J) (z : Ω) :
    z ∈ C.hit ↔ ∃ t ∈ Icc 0 (C.horizon : ℝ), z ∈ C.qualifies t :=
  live_03_7_hit_iff_general C.toLiveData z

/-- 03.7 P2: each actual deadline qualification is measurable from the
primitive data and continuous read. Finite candidate unions include empty
acting sets without introducing an arbitrary value for a maximum. -/
theorem live_qualifies_measurable (C : LiveData Ω N n T Λ J 𝒩) (t : ℝ) :
    MeasurableSet (C.qualifies t) := by
  have he : C.qualifies t = ⋃ i : Fin N, {z | 0 ≤ C.data.reads.guards false
      ((C.data.toPhysicalNoiseData.globalData z).realPath t) i} := by
    ext z; simp [LiveData.qualifies]
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_le measurable_const ((measurable_pi_apply i).comp
    ((C.data.reads.guards false).continuous.measurable.comp (frozen_actual_measurable _ t)))

/-- 03.7 P2: on the constructed run, the probability of a first act by H
minus the probability of qualification at H equals the mass of acted paths
unqualified at H. The deadline set inclusion and its measurability are proved
from the actual continuous native read, not supplied as event assumptions. -/
theorem live_03_7_probability (C : LiveData Ω N n T Λ J 𝒩) :
    C.qualifies C.horizon ⊆ C.hit ∧
      C.data.μ.real C.hit-C.data.μ.real (C.qualifies C.horizon) =
        C.data.μ.real (C.hit \ C.qualifies C.horizon) := by
  have hs : C.qualifies C.horizon ⊆ C.hit := by
    intro z hz
    exact (live_03_7_hit_iff_general C z).mpr ⟨C.horizon,⟨C.horizon.coe_nonneg,le_rfl⟩,hz⟩
  refine ⟨hs,?_⟩
  exact (measureReal_sdiff hs (live_qualifies_measurable C C.horizon)).symm

/-- 03.7 P2 recent act: a qualifying actual deadline forces a recorded act
in (H-theta,H]. The last occupied slot is derived by the native finite index
cap and a least empty slot; no last-act or terminal-record hypothesis remains.
The result uses the actual constructed schedule and record on primitive C. -/
theorem live_03_7_recent (C : LiveData Ω N n T Λ J 𝒩) {z : Ω}
    (hz : z ∈ C.qualifies C.horizon) :
    ∃ k t i, C.record k z = (t,Sum.inl i) ∧
      (C.horizon : ℝ)-C.data.pause false < t ∧ t ≤ C.horizon := by
  let s := C.schedule z
  have hex : ∃ k, (s.search k).event = none := by
    refine ⟨⌊(C.horizon : ℝ)/C.data.pause false⌋₊+1,?_⟩
    cases he : (s.search (⌊(C.horizon : ℝ)/C.data.pause false⌋₊+1)).event with
    | none => rfl
    | some p =>
      have hc := native_event_index_cap s he
      change ⌊(C.horizon : ℝ)/C.data.pause false⌋₊+1 ≤
        ⌊(C.horizon : ℝ)/C.data.pause false⌋₊ at hc
      omega
  let k := Nat.find hex
  have hk : (s.search k).event = none := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    have hh := (live_03_7_probability C).1 hz
    exact hh (hk0 ▸ hk)
  have hprev : (s.search (k-1)).event ≠ none := Nat.find_min hex (by omega)
  cases he : (s.search (k-1)).event with
  | none => exact False.elim (hprev he)
  | some p =>
    obtain ⟨j,hj⟩ := hz
    have hk' : (s.search ((k-1)+1)).event = none := by
      have heq : k-1+1 = k := by omega
      rw [heq]; exact hk
    have hr := native_recent_last s (k-1) p.2 j he hk' hj
    refine ⟨k-1,p.1,p.2,?_,hr⟩
    rw [live_record_eq]
    change ((s.search (k-1)).event).elim _ _ = _
    rw [he]; rfl

end
end MindFormal
