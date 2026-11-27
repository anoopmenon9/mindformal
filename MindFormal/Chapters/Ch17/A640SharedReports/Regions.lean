import MindTag
import MindFormal.Tools.A640SharedReports.MenuPure
import MindFormal.Chapters.Ch17.A640Standards.BasinTests
import MindFormal.Chapters.Ch17.A640SharedReports.NativeReads

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory Filter Topology GroupsWorld CalibrationTransfer
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- RM1.13. P: a deterministic repeated comparison with separately declared
winner cells for every action in each player's own menu. H: actual own-menu
payoffs, with all unilateral deviations tested. Steps: none. C: exactly the
union of products indexed by pure Nash profiles, including the empty case.
This does not reset a continuing native experiment or assert stationarity. -/
@[clause "19.27" 41]
theorem result_19_27_41_L642 {A:Type*} [Fintype A] {C:A → Type*}
    [∀ i,Fintype (C i)] (W:(i:A) → C i  → Set ℝ) (u:A → ((i:A) → C i) → ℝ) :
    {P:A → ℝ|∃ a:(i:A) → C i,(∀ i,P i∈W i (a i)) ∧ (MenuPure.law a).Nash u}=
      ⋃ a∈{a:(i:A) → C i|∀ i (d:C i),u i (Function.update a i d) ≤ u i a},
        Set.pi Set.univ (fun i ↦ W i (a i)) ∧
    ((¬∃ a:(i:A) → C i,∀ i (d:C i),u i (Function.update a i d) ≤ u i a)  → 
      {P:A → ℝ|∃ a:(i:A) → C i,(∀ i,P i∈W i (a i)) ∧ (MenuPure.law a).Nash u}=∅) := by
  classical
  refine ⟨MenuPure.region W u,?_⟩
  intro hn
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro P ⟨a,_,ha⟩
  exact hn ⟨a,(MenuPure.nash_iff a u).mp ha⟩

/-- Each of the four whole declared standard tests distinguishes two
verified continuation branches exactly when its endpoint memberships differ.
The transition itself remains the separately verified source premise. -/
@[clause "19.27" 76]
theorem result_19_27_76_L642 {R:Type*} (tests:Fin 4 → Set R) (before after:R) :
    ∀ s:Fin 4,((before∈tests s ∧ after∉tests s) ∨
      (before∉tests s ∧ after∈tests s)) ↔ ¬(before∈tests s ↔ after∈tests s) := by
  intro s
  tauto

/-- RM1 finite sweep. P: SF8's complete moving native lower/upper face,
mode, return and timing certificates, represented by their jointly verified
event and entry/loss bands. H: their stated combined failure bill; the two
bands are expressly premises in the source. Steps: none. C: the observed
width pays both endpoint errors on that event. No roots alone imply a sweep. -/
@[clause "19.27" 77]
theorem result_19_27_77_L642 {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) (good:Set Ω) (hm:MeasurableSet good) (ε:ℝ)
    (bill:1-ε ≤ μ.real good) (entry loss eEntry eLoss:ℝ)
    (actualEntry actualLoss:Ω → ℝ)
    (bands:∀ ω∈good,|actualEntry ω-entry| ≤ eEntry ∧ |actualLoss ω-loss| ≤ eLoss) :
    ∃ event:Set Ω,MeasurableSet event ∧ 1-ε ≤ μ.real event ∧
      ∀ ω∈event,loss-entry-eEntry-eLoss ≤ actualLoss ω-actualEntry ω :=
  ⟨good,hm,bill,fun ω hω ↦
    A640Standards.result_sweep_width_19_63_6_L641 (bands ω hω).1 (bands ω hω).2⟩

/-- RM1 sufficient slope conditions on the complete record law: convergence
in probability and zero limiting mass at the relevant bar/tie/deadline
boundary give continuity of the entire declared test probability. -/
@[clause "19.27" 78]
theorem result_19_27_78_L642 {Ω R:Type*} [MeasurableSpace Ω] [MetricSpace R]
    [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (records:ℕ → Ω → R) (limit:Ω → R)
    (hm:∀ k,Measurable (records k)) (hc:TendstoInMeasure μ records atTop limit)
    (test:Set R) (ht:MeasurableSet test) (boundary:(μ.map limit) (frontier test)=0) :
    Tendsto (fun k ↦ μ.real ((records k) ⁻¹' test)) atTop
      (nhds (μ.real (limit ⁻¹' test))) :=
  A640Standards.record_test_probability_continuity μ records limit hm hc test ht boundary

section Outer
variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n:A → ℕ} {V Λ:A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J → ℝ≥0 → Ω → ℝ} {hB:BrownianFiltration μ ℱ B}
  {E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB} {a:A} {H:ℝ≥0}

/-- RM1.11 outer region. P: the complete experiment and every output rival.
H: primitive native certificate and all-time guard/score enclosures, including
inherited release and unfinished earlier pulses. Steps: none. C: on one event
EVERY realized first mark satisfies qualification, no earlier qualification,
robust rival score bounds and the exact actual tie priority. No selected
winner or desired successful event is assumed. -/
@[clause "19.27" 72]
theorem result_19_27_72_L642 (C:OrdinaryCertificateData (E:=E) a H)
    (eg es:ℝ) (guard score:ℝ → Fin (N a) → ℝ)
    (enclose:∀ ω∈C.stream,
      (∀ t  ≤  H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω))  → 
      ∀ t ∈ Icc (0:ℝ) H,∀ i,
        |E.observed.nativeGuard H ω a false t i-guard t i| ≤ eg ∧
        |E.observed.nativeScore H ω a false t i-score t i| ≤ es) :
    ∃ good:Set Ω,MeasurableSet good ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,∀ k t i,
        (E.observed.nativeSearch H ω a false k).event=some (t,i)  → 
        E.observed.nativeRelease H ω a false k  ≤  t ∧ t ≤ H ∧ -eg ≤ guard t i ∧
        (∀ s,E.observed.nativeRelease H ω a false k ≤ s → s<t  → ∀ j,guard s j<eg) ∧
        (∀ j,eg ≤ guard t j  → score t j ≤ score t i+2*es) ∧
        (∀ j,0 ≤ E.observed.nativeGuard H ω a false t j  → 
          E.observed.nativeScore H ω a false t j=E.observed.nativeScore H ω a false t i  → i ≤ j) := by
  obtain ⟨good,hm,hs,hp,hg⟩ := C.toCertificate.native_event
  refine ⟨good,hm,hp,fun ω hω k t i he ↦ ?_⟩
  have hbox:∀ u ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a u ω) :=
    fun u hu ↦ ((hg ω hω).2.2 u hu).1
  have hen:=enclose ω (hs hω) hbox
  have ha:=(E.observed.nativeSearch H ω a false k).attained t i he
  have hrel:0 ≤ E.observed.nativeRelease H ω a false k :=
    (E.observed.release a ω false).coe_nonneg.trans (le_max_right _ _)
  have ht:t∈Icc (0:ℝ) H:=⟨hrel.trans ha.1,ha.2.1⟩
  have hi:=(abs_le.mp (hen t ht i).1).2
  refine ⟨ha.1,ha.2.1,by linarith [ha.2.2],?_,?_,?_⟩
  · intro s hrs hst j
    have hearly:=(E.observed.nativeSearch H ω a false k).earliest t i he s hrs hst j
    have hb:=(abs_le.mp (hen s ⟨hrel.trans hrs,hst.le.trans ha.2.1⟩ j).1).1
    linarith
  · intro j hj
    have hq:0 ≤ E.observed.nativeGuard H ω a false t j := by
      have hh:=(abs_le.mp (hen t ht j).1).1
      linarith
    have hmax:=(E.observed.nativeSearch H ω a false k).maximal t i he j hq
    have hl:=(abs_le.mp (hen t ht j).2).1
    have hu:=(abs_le.mp (hen t ht i).2).2
    linarith
  · exact (E.observed.nativeSearch H ω a false k).priority t i he
end Outer
end
end MindFormal.A640SharedReports
