import MindTag
import MindFormal.Tools.A641Awareness.RevealedRisk
import MindFormal.Run.A641Awareness.FamilyBounds
import MindFormal.Run.GivenHistoryRecords.Windows

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

section Information
variable {Ω D : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [Fintype D]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The independent-channel product is computed from the complete retained
usable record, including all repetitions and any informative randomization.
The execution distance is the specified read's actual L² distance. -/
@[clause "23.9" 16]
theorem result_23_9_16_information_L645
    (Z : D → Ω → Bool) (hZ : ∀ d,Measurable (Z d)) {π : ℝ}
    (hπ : ∀ d,μ.real (Z d ⁻¹' {true})=π) (hi : iIndepFun Z μ)
    (m : Bool → MeasurableSpace Ω) (hm : ∀ b,m b ≤ mΩ)
    (hc : ∀ b,FactorRisk.ConditionalIndependent (m:=m b) (μ:=μ) Z)
    {R : Bool → D → Type*} [∀ b d,MeasurableSpace (R b d)]
    (channel : ∀ b d,Ω → R b d) (hchannel : ∀ b d,Measurable (channel b d))
    (hind : ∀ b,iIndepFun (channel b) μ)
    (post : ∀ b d,R b d → ℝ) (hpost : ∀ b d,Measurable (post b d))
    (hq : ∀ b d,FactorRisk.q (m:=m b) (μ:=μ) Z d=ᵐ[μ] post b d ∘ channel b d)
    (read : Bool → Lp ℝ 2 μ) (hr : ∀ b,AEStronglyMeasurable[m b] (read b) μ) :
    (∀ b,‖FactorRisk.target (μ:=μ) Z hZ-read b‖^2=
      π^Fintype.card D-(∏ d,(π-FactorRisk.variance (μ:=μ) Z hZ (hm b) d))+
        ‖read b-ConditionalRisk.posterior (hm b) (FactorRisk.target (μ:=μ) Z hZ)‖^2) ∧
    (‖FactorRisk.target (μ:=μ) Z hZ-read true‖^2<
        ‖FactorRisk.target (μ:=μ) Z hZ-read false‖^2 ↔
      ‖read true-ConditionalRisk.posterior (hm true) (FactorRisk.target (μ:=μ) Z hZ)‖^2-
        ‖read false-ConditionalRisk.posterior (hm false) (FactorRisk.target (μ:=μ) Z hZ)‖^2<
      (∏ d,(π-FactorRisk.variance (μ:=μ) Z hZ (hm true) d))-
        (∏ d,(π-FactorRisk.variance (μ:=μ) Z hZ (hm false) d))) := by
  have hf (b : Bool) := FactorRisk.native_risk Z hZ (hm b) hπ hi
    (hc b) (channel b) (hchannel b) (hind b) (post b) (hpost b) (hq b) (read b) (hr b)
  refine ⟨hf,?_⟩
  rw [hf true,hf false]
  exact ConditionalRisk.comparison _ _ _ _ _

/-- Exactly R revealed factors, with the whole unrevealed tuple independent
of the complete usable record; the optimum and every actual record-measurable
read retain their distinct information and execution terms. -/
@[clause "23.9" 16]
theorem result_23_9_16_revealed_L645
    (Z : D → Ω → Bool) (hZ : ∀ d,Measurable (Z d))
    (hm : m ≤ mΩ) (S : Finset D) {π : ℝ}
    (hπ : ∀ d,μ.real (Z d ⁻¹' {true})=π) (hi : iIndepFun Z μ)
    (hseen : ∀ d∈S,@Measurable Ω Bool m inferInstance (Z d))
    (hmiss : Indep (MeasurableSpace.comap (fun ω (d:↑Sᶜ) ↦ Z d ω) inferInstance) m μ)
    (read : Lp ℝ 2 μ) (hr : AEStronglyMeasurable[m] read μ) :
    ‖FactorRisk.target (μ:=μ) Z hZ-ConditionalRisk.posterior hm
        (FactorRisk.target (μ:=μ) Z hZ)‖^2=
      π^Fintype.card D*(1-π^(Fintype.card D-S.card)) ∧
    ‖FactorRisk.target (μ:=μ) Z hZ-read‖^2=
      π^Fintype.card D*(1-π^(Fintype.card D-S.card))+
        ‖read-ConditionalRisk.posterior hm (FactorRisk.target (μ:=μ) Z hZ)‖^2 :=
  FactorRisk.revealed_risk Z hZ hm S hπ hi hseen hmiss read hr
end Information

section Native
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The recipient test is separate from possession of distributed factors.
Actual generated words are derived from all-output window tests with retained
releases. The target/load bounds use every entry in each recipient's pool;
the lower margins certify retained factor overlap and the acquired meaning
carrier at its read, while the calendar pays the declared delivery latency.
The acquired content correspondence and usable-record channel are the
specified task premises; no arbitrary conjunction decoder is constructed. -/
@[clause "23.9" 16]
theorem result_23_9_16_native_L645
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (D : ActivityFamilyBounds
      (fun _p : (a:A)×Fin (N a) ↦ E) Sigma.fst (fun p ↦ p.2) H)
    (K : A → ℕ) (word : (a:A) → Fin (K a) → Fin (N a))
    (center radius phase : (a:A) → Fin (K a) → ℝ)
    (tests : ∀ ω∈D.enclosure,∀ a,GivenHistoryRecords.WindowTests E.observed H a ω
      (word a) (center a) (radius a) (phase a))
    (latency : A → ℝ) (hlatency : ∀ a,0≤latency a)
    (readTime overlapStart : ℝ≥0) (hread : readTime≤H) (hoverlap : overlapStart≤readTime)
    (calendar : ∀ a q,center a q+radius a q+latency a≤readTime)
    (factors : (a:A) → Finset (Fin (N a))) (meaning : (a:A) → Fin (N a))
    (retained : ∀ ω∈D.enclosure,∀ s∈Icc overlapStart readTime,∀ a,∀ i∈factors a,
      (E.observed.member a).reads.awarenessBar≤D.lo ω s ⟨a,i⟩)
    (meaning_margin : ∀ ω∈D.enclosure,∀ a,
      (E.observed.member a).reads.awarenessBar≤D.lo ω readTime ⟨a,meaning a⟩) :
    ∃ good : Set Ω,MeasurableSet good ∧ good⊆D.enclosure ∧
      1-D.price≤μ.real good ∧ ∀ ω∈good,
      (∀ a q,∃ t,(GivenHistoryRecords.search E.observed H a ω q.val).event=some (t,word a q) ∧
        (E.observed.records H ω a false).val.val q.val=(t,Sum.inl (word a q)) ∧
        |t-center a q|≤radius a q ∧ t+latency a≤readTime) ∧
      (∀ s∈Icc overlapStart readTime,∀ a,∀ i∈factors a,
        (E.observed.member a).reads.awarenessBar ≤ mindActivity (E.observed.path a s ω) i) ∧
      (∀ a,(E.observed.member a).reads.awarenessBar≤
        mindActivity (E.observed.path a readTime ω) (meaning a)) ∧
      (∀ t,E.observed.input t ω=E.receipts.emit t
        (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω) ∧
      (∀ a,0≤latency a) ∧ overlapStart≤readTime := by
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨good,hm,he,hp,hg⟩ := D.certificate
  refine ⟨good,hm,he,hp,?_⟩
  intro ω hω
  refine ⟨?_,?_,?_,fun t ↦ E.receipts.actual t ω,hlatency,hoverlap⟩
  · intro a q
    obtain ⟨t,ht,hr,hw⟩ := GivenHistoryRecords.windows_of_tests E.observed H a ω
      (word a) (center a) (radius a) (phase a) (tests ω (he hω) a) q
    refine ⟨t,ht,hr,hw,?_⟩
    linarith [(abs_le.mp hw).2,calendar a q]
  · intro s hs a i hi
    exact (retained ω (he hω) s hs a i hi).trans ((hg ω hω ⟨a,i⟩ s (hs.2.trans hread)).1)
  · intro a
    exact (meaning_margin ω (he hω) a).trans ((hg ω hω ⟨a,meaning a⟩ readTime hread).1)
end Native
end
end MindFormal.A641Awareness

