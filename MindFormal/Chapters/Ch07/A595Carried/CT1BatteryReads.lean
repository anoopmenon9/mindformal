import MindFormal.Chapters.Ch07.A595Carried.CT1BatteryNative

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1.Embedded
noncomputable section
open Set MeasureTheory CoholdingExample AccessibleOutcome
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

def PreparedBattery.arrival (B : PreparedBattery) (k : Fin 20)
    (C : ConstantSetting (B.preparationTime k+B.reference.horizon) Ω 6 1 Unit Unit)
    (i : Fin 6) : Set Ω :=
  {ω | ∃ t ∈ Icc (0 : ℝ) B.reference.horizon,
    1/50 ≤ mindActivity ((C.actual ω).state (B.preparationTime k+t)) i}

/-- These are the actual arrival chances conditional on the explicitly
priced past, rather than unconditional probabilities of a rare history.
The positive event is a common retained read; rejection excludes all
arrivals on the fixed interval, including its endpoints. -/
def PreparedBattery.ConditionalReads (B : PreparedBattery) (G : EquationGround Ω (Sources 6))
    (hG : CompletedEquationGround G) (ρ e : ℝ) (he : 0 < e) (k : Fin 20) : Prop :=
  ∃ b : ℝ,0 < b ∧
    let A := DeterministicBrownianShift.Joint.pastShiftedGrid G.brownian
      (B.preparationTime k) (fun _ ↦ e) (B.preparation k).inputRawControl b
    MeasurableSet[G.filtration (B.preparationTime k)] A ∧
    0 < (B.preparation k).inputPrice e b ∧
    (B.preparation k).inputPrice e b ≤ G.μ.real A ∧ 0 < G.μ.real A ∧
    (∀ i ∈ batteryYes k,ρ ≤
      G.μ.real (A ∩ B.arrival k (B.setting G hG he k) i)/G.μ.real A) ∧
    ∀ i ∈ batteryNo k,
      G.μ.real (A ∩ B.arrival k (B.setting G hG he k) i)/G.μ.real A ≤ 1-ρ

theorem PreparedBattery.conditional_reads (B : PreparedBattery)
    (G : EquationGround Ω (Sources 6)) (hG : CompletedEquationGround G)
    {ρ e : ℝ} (he : 0 < e) (k : Fin 20)
    (hp : B.NativePaid G hG (1-ρ) e he k) : B.ConditionalReads G hG ρ e he k := by
  let := G.probability
  obtain ⟨Q,δ₀,hδ₀,hδ₀₁,b,hb,hprice,hpriceA,hA,good,hgood,hcorr,hread,hchance⟩ := hp
  let A := DeterministicBrownianShift.Joint.pastShiftedGrid G.brownian
    (B.preparationTime k) (fun _ ↦ e) (B.preparation k).inputRawControl b
  have hApos : 0 < G.μ.real A := hprice.trans_le hpriceA
  have hsub : good ⊆ A := fun ω hω ↦ (hcorr hω).1
  have hmass : ρ*G.μ.real A ≤ G.μ.real good := by
    dsimp only [A]
    nlinarith [hchance]
  refine ⟨b,hb,hA,hprice,hpriceA,hApos,?_,?_⟩
  · intro i hi
    apply (le_div_iff₀ hApos).mpr
    apply hmass.trans
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro ω hω
    refine ⟨hsub hω,B.reference.readStart,⟨by linarith [B.reference.readStart_one],?_⟩,?_⟩
    · change B.reference.readStart ≤ B.reference.readStart+1
      linarith
    · have hh := (hread hω).2.1 B.reference.readStart
        ⟨le_rfl,by change B.reference.readStart ≤ B.reference.readStart+1; linarith⟩ i hi
      linarith [B.reference.clearance_pos]
  · intro i hi
    apply (div_le_iff₀ hApos).mpr
    have hiSub : A ∩ B.arrival k (B.setting G hG he k) i ⊆ A \ good := by
      intro ω hω
      refine ⟨hω.1,?_⟩
      intro hg
      obtain ⟨t,ht,harr⟩ := hω.2
      exact (not_le_of_gt ((hread hg).2.2 t ht i hi)) harr
    have hh := measureReal_mono (μ := G.μ) hiSub
    rw [measureReal_sdiff hsub hgood] at hh
    nlinarith [hmass]

/-- The confidence is chosen after the common finite preparations. Only
the strictly positive original loading is reduced to attain that read
reliability, uniformly over the entire battery. -/
theorem PreparedBattery.confidence (B : PreparedBattery) (G : EquationGround Ω (Sources 6))
    (hG : CompletedEquationGround G) {ρ : ℝ} (hρ : ρ ∈ Ioo (1/2 : ℝ) 1) :
    ∃ e₀ : ℝ,0 < e₀ ∧ ∀ e : ℝ,∀ he : 0 < e,e ≤ e₀ → ∀ k,
      B.NativePaid G hG (1-ρ) e he k ∧ B.ConditionalReads G hG ρ e he k := by
  obtain ⟨e₀,he₀,hpaid⟩ := B.all_native G hG (show 0 < 1-ρ by linarith [hρ.2])
  exact ⟨e₀,he₀,fun e he hemax k ↦ ⟨hpaid e he hemax k,
    B.conditional_reads G hG he k (hpaid e he hemax k)⟩⟩

end
end MindFormal.A595Carried.CT1.Embedded
