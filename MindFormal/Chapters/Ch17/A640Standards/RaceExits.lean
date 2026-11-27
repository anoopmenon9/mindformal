import MindFormal.Chapters.Ch17.A640Standards.NativeExits
import MindFormal.Tools.A640Standards.Sampling

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CalibrationTransfer
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- All fields are reference margins or physical enclosure data. No
actual output or successful event is supplied in this certificate. -/
structure RaceMarginData (C : OrdinaryCertificateData (E := E) a H)
    (index : ℕ) (winner : Fin (N a)) (entry deadline : ℝ) where
  L : ℝ
  U : ℝ
  eg : ℝ
  es : ℝ
  guard : ℝ → Fin (N a) → ℝ
  score : ℝ → Fin (N a) → ℝ
  entry_le : entry ≤ L
  window : L ≤ U
  deadline_le : U ≤ deadline
  horizon_le : U ≤ H
  enclosure : ∀ ω ∈ C.stream,
    (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      (∀ t ∈ Icc (min (E.observed.nativeRelease H ω a false index) L) U,∀ i,
        |E.observed.nativeGuard H ω a false t i-guard t i| ≤ eg) ∧
      ∀ t ∈ Icc L U,∀ i,|E.observed.nativeScore H ω a false t i-score t i| ≤ es
  clocks : ∀ ω ∈ C.stream,
    E.observed.nativeRelease H ω a false index ≤ U ∧
      ∀ k,k < index → ((E.observed.records H ω a false).val.val k).2 ≠ Sum.inr () →
        ((E.observed.records H ω a false).val.val k).1 < entry
  before : ∀ ω ∈ C.stream,∀ t,
    E.observed.nativeRelease H ω a false index ≤ t → t < L → ∀ i,guard t i < -eg
  qualifies : eg ≤ guard U winner
  dominates : ∀ t ∈ Icc L U,∀ i,i ≠ winner → -eg ≤ guard t i →
    eg ≤ guard t winner ∧ score t i+2*es < score t winner
  failure : C.toCertificate.errorProbability < 1/2

theorem RaceMarginData.event {C : OrdinaryCertificateData (E := E) a H}
    {index : ℕ} {winner : Fin (N a)} {entry deadline : ℝ}
    (R : RaceMarginData C index winner entry deadline) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      (∀ ω ∈ good,FirstEligible (E := E) (a := a) (H := H)
        ω index winner entry deadline) ∧
      1/2 < μ.real {ω | FirstEligible (E := E) (a := a) (H := H)
        ω index winner entry deadline} :=
  result_19_22_42_L641 C index winner entry deadline R.L R.U R.eg R.es R.guard R.score
    R.entry_le R.window R.deadline_le R.horizon_le R.enclosure R.clocks R.before
      R.qualifies R.dominates R.failure

omit [Finite J] in
theorem firstEligible_disjoint {index : ℕ} {i j : Fin (N a)} (hne : i ≠ j)
    {entry deadline : ℝ} (ω : Ω) :
    ¬ (FirstEligible (E := E) (a := a) (H := H) ω index i entry deadline ∧
      FirstEligible (E := E) (a := a) (H := H) ω index j entry deadline) := by
  rintro ⟨⟨t,_,ht,_⟩,⟨s,_,hs,_⟩⟩
  have he := congrArg Prod.snd (ht.symm.trans hs)
  exact hne (Sum.inl.inj he)

/-- Uniform certificates cover every inside load. A reverse winner
certificate at U bounds the intended mark by the actual failure mass.
An unresolved neighborhood produces a bracket, not an asserted order. -/
@[clause "19.63" 7]
theorem result_native_utility_exit_19_63_7_L641
    (E : ℝ≥0 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (index : ℕ) (intended wrong : Fin (N a))
    (hne : intended ≠ wrong) (entry deadline : ℝ)
    (C : ∀ l, OrdinaryCertificateData (E := E l) a H)
    (L U : ℝ≥0) (hU : 0 < U)
    (inside : ∀ l, 0 < l → l < L →
      RaceMarginData (C l) index intended entry deadline)
    (outside : RaceMarginData (C U) index wrong entry deadline) :
    let passes := fun l ↦ 1/2 < μ.real {ω | FirstEligible (E := E l) (a := a) (H := H)
      ω index intended entry deadline}
    (L : ℝ≥0∞) ≤ FirstExit.outward passes ∧ FirstExit.outward passes ≤ U := by
  apply FirstExit.bracket _ L U ?_ hU ?_
  · intro l hl hL
    exact (inside l hl hL).event.choose_spec.2.2.2
  · obtain ⟨good,hm,hp,hg,_⟩ := outside.event
    have hs : {ω | FirstEligible (E := E U) (a := a) (H := H)
        ω index intended entry deadline} ⊆ goodᶜ := by
      intro ω hi hω
      exact firstEligible_disjoint hne ω ⟨hi,hg ω hω⟩
    have hb := measureReal_mono (μ := μ) hs
    have hc := probReal_add_probReal_compl (μ := μ) hm
    intro hpass
    change 1/2 < _ at hpass
    linarith [outside.failure]

/-- Sampling error is derived from independently replicated complete
records. Within each record, state, clock and partner dependence remain. -/
@[clause "19.63" 7]
theorem result_actual_sampling_19_63_7_L641 {I : Type*} [Fintype I]
    (X : I → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i : I,(X i ω-(∫ z,X i z ∂μ))|} ≤
      2*Real.exp (-ε^2/(2*(Fintype.card I : ℝ)*(1/4))) :=
  bounded_sampling μ X hm hind hb hε

end
end MindFormal.A640Standards
