import MindFormal.Chapters.Ch07Concepts.A699Shared.FourPortRecords
import MindFormal.Chapters.Ch07Concepts.A699Shared.FourPortLongRead
import MindFormal.Tools.A699Shared.ConditionalScores
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal ENNReal

@[instance_reducible] def labelSpace : MeasurableSpace (Option (Fin 6)) := ⊤
attribute [local instance] labelSpace

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- Uniform native read confidence is converted into conditional label
masses at the complete known history. Each level retains the same full
pool and its own missing record. -/
theorem conditional_level_confidence (μ : Measure Ω) [IsProbabilityMeasure μ]
    {J : Type*} [Fintype J] (E : Fin 4 → StateExperiment Ω 10 1 Unit Unit J)
    (c : ℝ) (τ H : ℝ≥0) (α ε : ℝ) (k : Fin 4)
    (m : Set.Iic m₀) (A : Set Ω) (hA : MeasurableSet[m.1] A)
    (hprob : ∀ F : Set Ω, MeasurableSet[m.1] F → F ≤ᵐ[μ] A → 0 < μ.real F →
      1-ε ≤ μ.real (F ∩ ⋂ j, (poolReadSpec (goodLabels k j) (badLabels k j) τ H).event
        (E j) c (τ+H) α)/μ.real F) :
    ∀ᵐ ω ∂μ, ω ∈ A → ∀ level j, ¬ (k = 2 ∧ level = 0) →
      IsLabelMass (conditionalLabels μ m.1 (levelLabel (E j) c (τ+H) α level) ω) ∧
      1-ε ≤ conditionalLabels μ m.1 (levelLabel (E j) c (τ+H) α level) ω
        (expectedLabel k level j) := by
  have hmass (level : Fin 3) (j : Fin 4) := conditionalLabels_isMass μ m.1 m.2
    (levelLabel (E j) c (τ+H) α level) (levelLabel_measurable _ _ _ _ _)
  have hbound (level : Fin 3) (j : Fin 4) (htest : ¬ (k=2 ∧ level=0)) :
      ∀ᵐ ω ∂μ, ω ∈ A →
        1-ε ≤ conditionalLabels μ m.1 (levelLabel (E j) c (τ+H) α level) ω
          (expectedLabel k level j) := by
    apply conditionalProbability_lower_of_ratio μ m.1 m.2 hA
      ((levelLabel_measurable _ _ _ _ _) (measurableSet_singleton _)) (1-ε)
    intro F hF hFA hFpos
    apply (hprob F hF hFA hFpos).trans
    apply div_le_div_of_nonneg_right _ hFpos.le
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro ω ⟨hω,hread⟩
    exact ⟨hω,battery_event_label (E j) c τ H α k level j htest
      (mem_iInter.mp hread j)⟩
  have hmasses := ae_all_iff.mpr fun level ↦ ae_all_iff.mpr (hmass level)
  have hbounds := ae_all_iff.mpr fun level ↦ ae_all_iff.mpr fun j ↦
    ae_all_iff.mpr (hbound level j)
  filter_upwards [hmasses,hbounds] with ω hmω hbω hω level j htest
  exact ⟨hmω level j,hbω level j htest hω⟩

/-- All across, within, and separate-level paired tests. The products
are taken conditionally on the same entire preparation history. -/
def LevelScores (μ : Measure Ω) (past : Set.Iic m₀) (A : Set Ω)
    {J : Type*} [Fintype J] (E : Fin 4 → StateExperiment Ω 10 1 Unit Unit J)
    (c : ℝ) (H : ℝ≥0) (α ε : ℝ) (k : Fin 4) : Prop :=
  ∀ (level : Fin 3) (j l : Fin 4), ε ≤ 1/2 → ¬ (k=2 ∧ level=0) →
    let f := levelLabel (E j) c H α level
    let g := levelLabel (E l) c H α level
    (expectedLabel k level j ≠ expectedLabel k level l →
      1-2*ε ≤ conditionalD μ past.1 A f g ∧ (1-2*ε)^2 ≤ conditionalX μ past.1 A f g) ∧
    (expectedLabel k level j = expectedLabel k level l →
      conditionalD μ past.1 A f g ≤ 2*ε ∧ conditionalX μ past.1 A f g ≤ 8*ε^2)

theorem conditional_level_scores (μ : Measure Ω) [IsProbabilityMeasure μ]
    (past : Set.Iic m₀) {A : Set Ω} (hA : MeasurableSet A) (hpos : 0 < μ.real A)
    {J : Type*} [Fintype J] (E : Fin 4 → StateExperiment Ω 10 1 Unit Unit J)
    (c : ℝ) (H : ℝ≥0) (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (k : Fin 4)
    (hc : ∀ᵐ ω ∂μ, ω ∈ A → ∀ level j, ¬ (k=2 ∧ level=0) →
      IsLabelMass (conditionalLabels μ past.1 (levelLabel (E j) c H α level) ω) ∧
      1 - ε ≤ conditionalLabels μ past.1 (levelLabel (E j) c H α level) ω
        (expectedLabel k level j)) : LevelScores μ past A E c H α ε k := by
  intro level j l hε2 htest f g
  apply conditional_scores_bounds μ past hA hpos f g
    (levelLabel_measurable _ _ _ _ _) (levelLabel_measurable _ _ _ _ _)
    hε hε2 (expectedLabel k level j) (expectedLabel k level l)
  filter_upwards [hc] with ω hω hωA
  exact ⟨(hω hωA level j htest).2,(hω hωA level l htest).2⟩

/-- All probability objects are those of the native four-port histories.
The preparation is priced from the zero bank, the trace is computed by
the full program, and label confidence holds almost surely conditional
on the full filtration at the cut. -/
def ConditionalBattery (P : Parameters) (t : ℝ) (ht : 0 ≤ t)
    (U : ℝ) (hU : 0 < U) (τ H : ℝ≥0) (α ε : ℝ) : Prop :=
  ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
    ∀ (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G) (k : Fin 4),
    let p := programs t ht k
    let c : ℝ≥0 := ⟨(blockTime p.duration p.length+1)/(m : ℝ), div_nonneg
      (by linarith [blockTime_nonneg p.duration p.durations_nonnegative p.length])
      (by exact_mod_cast hm.le)⟩
    let D := fun j : Fin 4 ↦ probe U hU.le τ (j : ℝ)
    let E := fun j ↦ ((D j).delayed c).experiment (by omega) (P.withGain m hm) e he G hG (c+(τ+H))
    let r := p.trace P m hm
    let z := blankState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length) r
    let A := entrance (E 0) c z δ
    (∀ i, r i ∈ Icc 0 1) ∧
      PricedEntrance ((D 0).delayed c) (by omega) (P.withGain m hm) he G hG c (c+(τ+H)) z δ ∧
      0 < G.μ.real A ∧
      (∀ᵐ ω ∂G.μ, ω ∈ A → ∀ level j, ¬ (k=2 ∧ level=0) →
        IsLabelMass (conditionalLabels G.μ (G.filtration c)
          (levelLabel (E j) c (τ+H) α level) ω) ∧
        1-ε ≤ conditionalLabels G.μ (G.filtration c)
          (levelLabel (E j) c (τ+H) α level) ω (expectedLabel k level j)) ∧
      LevelScores G.μ ⟨G.filtration c,G.filtration.le c⟩ A E c (τ+H) α ε k ∧
      (k=0 → ∀ K : ℝ≥0, τ+H ≤ K →
        ∀ᵐ ω ∂G.μ, ω ∈ A → ∀ j,
          1-ε ≤ conditionalLabels G.μ (G.filtration c)
            (levelLabel (((D j).delayed c).experiment (by omega)
              (P.withGain m hm) e he G hG (c+K)) c K α 2) ω (some (parentLabel j)))

/-- Fixed triangular physical encoding, acquired fine and parent banks,
and the native across/within/level label probabilities on complete
conditioned histories. No label law or successful calibration is an input. -/
theorem four_port_conditional (P : Parameters) (hrate : P.rate = 1) :
    ∃ (t : ℝ) (ht : 3 < t) (α : ℚ) (hα : 0 < α) (H : ℝ≥0), 0 < H ∧
      ∃ (U : ℝ) (hU : 0 < U), ∀ ε : ℝ, 0 < ε → ε < 1 →
        ConditionalBattery (Ω := Ω) (withAwareness P α hα.le) t (by linarith)
          U hU (singleLaunch P) H α ε := by
  obtain ⟨t,ht,α,hα,H,hH,U,hU,hall⟩ := four_port_native (Ω := Ω) P hrate
  refine ⟨t,ht,α,hα,H,hH,U,hU,?_⟩
  intro ε hε hε1
  have hb := hall ε hε hε1
  have hD : (fun j : Fin 4 ↦ Calendar.pulseThen (cueActivity {feature j} U)
      (readInput j) (cueActivity_nonnegative _ hU.le)
      (cueActivity_nonnegative _ (by norm_num)) (singleLaunch P)) =
      fun j : Fin 4 ↦ probe U hU.le (singleLaunch P) (j : ℝ) := by
    funext j
    exact (probe_integer _ _ _ j).symm
  rw [hD] at hb
  obtain ⟨m,hm,hm1,e,he,δ,hδ,hbattery⟩ := hb
  refine ⟨m,hm,hm1,e,he,δ,hδ,?_⟩
  intro G hG k p c D E r z A
  obtain ⟨htrace,hpaid,hpos,hprob⟩ := hbattery G hG k
  let := G.probability
  have hc := conditional_level_confidence G.μ E c (singleLaunch P) H α ε k
    ⟨G.filtration c, G.filtration.le c⟩ A (entrance_known (E 0) c z δ)
    hprob
  refine ⟨htrace,hpaid,hpos,hc,conditional_level_scores G.μ
    ⟨G.filtration c,G.filtration.le c⟩
    (G.filtration.le c _ (entrance_known (E 0) c z δ)) hpos E c (singleLaunch P+H)
    α hε.le k hc,?_⟩
  intro hk K hK
  subst k
  exact native_long_parent_confidence D ((withAwareness P α hα.le).withGain m hm)
    he G hG c (singleLaunch P) H K hK α ε A (entrance_known (E 0) c z δ) hprob

end
end MindFormal.A699Shared.FourPort
