import MindTag
import MindFormal.Tools.A641Awareness.InteractionRisk
import MindFormal.Run.GivenHistoryRecords.Native

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The pure-interaction conditional read-off is about the actual specified
finite native experiment and read. Its retained record includes any private
target information or informative read randomization. Communication and load
are scored on the complete native encounter, including its actual returns;
the execution term is derived from that read, not assumed as a loss formula.
No claim about first recognition follows from a smaller statistical loss. -/
@[clause "23.8" 19]
theorem result_23_8_19_L645 {Mark : Type*}
    (E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (entry : Bool → Ω → ℝ≥0) (exit : Bool → Ω → WithTop ℝ≥0)
    (marks : Bool → Ω → Mark) (entryBefore deadlineClosed : Bool)
    (answer cost : Bool → OfferRecord A N n V Λ Mark → ℝ)
    (Z : Fin 2 → Ω → Bool) (hZ : ∀ d,Measurable (Z d))
    (γ : ℝ) (m : Bool → MeasurableSpace Ω) (hm : ∀ b,m b ≤ mΩ)
    (hc : ∀ b,InteractionRisk.ConditionalIndependent (m:=m b) (μ:=μ) Z)
    {R : Bool → Fin 2 → Type*} [∀ b d,MeasurableSpace (R b d)]
    (channel : ∀ b d,Ω → R b d) (hchannel : ∀ b d,Measurable (channel b d))
    (hind : ∀ b,iIndepFun (channel b) μ)
    (post : ∀ b d,R b d → ℝ) (hpost : ∀ b d,Measurable (post b d))
    (hq : ∀ b d,InteractionRisk.q (m:=m b) (μ:=μ) Z d=ᵐ[μ] post b d ∘ channel b d)
    (read : Bool → Lp ℝ 2 μ) (hr : ∀ b,AEStronglyMeasurable[m b] (read b) μ)
    (actual : ∀ b,read b=ᵐ[μ] fun ω ↦ answer b
      ((E b).observed.offerRecord (entry b) (exit b) (marks b) entryBefore deadlineClosed ω))
    (hcost : ∀ b,Integrable (fun ω ↦ cost b
      ((E b).observed.offerRecord (entry b) (exit b) (marks b) entryBefore deadlineClosed ω)) μ)
    (sameB : InteractionRisk.variance (μ:=μ) Z hZ (hm true) 1=
      InteractionRisk.variance (μ:=μ) Z hZ (hm false) 1) :
    let v₀ := InteractionRisk.variance (μ:=μ) Z hZ (hm false) 0
    let v₁ := InteractionRisk.variance (μ:=μ) Z hZ (hm true) 0
    let w := InteractionRisk.variance (μ:=μ) Z hZ (hm false) 1
    let execution := fun b ↦ ‖read b-ConditionalRisk.posterior (hm b)
      (InteractionRisk.target (μ:=μ) Z hZ γ)‖^2
    let communication := fun b ↦ ∫ ω,cost b
      ((E b).observed.offerRecord (entry b) (exit b) (marks b) entryBefore deadlineClosed ω) ∂μ
    let risk := fun b ↦ ∫ ω,(γ*InteractionRisk.product Z ω-answer b
      ((E b).observed.offerRecord (entry b) (exit b) (marks b) entryBefore deadlineClosed ω))^2 ∂μ
    (∀ b,risk b=γ^2*(InteractionRisk.variance (μ:=μ) Z hZ (hm b) 0+w-
      InteractionRisk.variance (μ:=μ) Z hZ (hm b) 0*w)+execution b) ∧
    (risk true+communication true<risk false+communication false ↔
      (execution true-execution false)+(communication true-communication false)<
        γ^2*(v₀-v₁)*(1-w)) ∧
    (risk true+communication true=risk false+communication false ↔
      (execution true-execution false)+(communication true-communication false)=
        γ^2*(v₀-v₁)*(1-w)) ∧
    (risk false+communication false<risk true+communication true ↔
      γ^2*(v₀-v₁)*(1-w)<
        (execution true-execution false)+(communication true-communication false)) ∧
    (w=1 → γ^2*(v₀-v₁)*(1-w)=0) ∧
    (γ≠0 → 0<v₀-v₁ → w<1 → 0<γ^2*(v₀-v₁)*(1-w)) ∧
    (∀ b,Integrable (fun ω ↦ cost b
      ((E b).observed.offerRecord (entry b) (exit b) (marks b) entryBefore deadlineClosed ω)) μ) := by
  dsimp only
  have hactual (b : Bool) :
      (∫ ω,(γ*InteractionRisk.product Z ω-answer b
        ((E b).observed.offerRecord (entry b) (exit b) (marks b) entryBefore deadlineClosed ω))^2 ∂μ)=
      ‖InteractionRisk.target (μ:=μ) Z hZ γ-read b‖^2 := by
    rw [ConditionalRisk.norm_sq]
    apply integral_congr_ae
    filter_upwards [(InteractionRisk.target_memLp (μ:=μ) Z hZ γ).coeFn_toLp,
      Lp.coeFn_sub (InteractionRisk.target (μ:=μ) Z hZ γ) (read b),actual b]
      with ω ht hs ha
    rw [hs]
    change _=((InteractionRisk.target_memLp (μ:=μ) Z hZ γ).toLp _ ω-read b ω)^2
    rw [ht,ha]
  have hf (b : Bool) := InteractionRisk.native_risk Z hZ (hm b) γ
    (hc b) (channel b) (hchannel b) (hind b) (post b) (hpost b) (hq b) (read b) (hr b)
  have hw (b : Bool) : InteractionRisk.variance (μ:=μ) Z hZ (hm b) 1=
      InteractionRisk.variance (μ:=μ) Z hZ (hm false) 1 := by
    cases b
    · rfl
    · exact sameB
  have hf' (b : Bool) := (hactual b).trans (by simpa only [hw b] using hf b)
  refine ⟨hf',?_,?_,?_,?_,?_,hcost⟩
  · rw [hf' true,hf' false]
    exact InteractionRisk.added_report _ _ _ _ _ _ _ _
  · rw [hf' true,hf' false]
    constructor <;> intro h <;> nlinarith
  · rw [hf' true,hf' false]
    constructor <;> intro h <;> nlinarith
  · intro hw
    rw [hw]
    ring
  · exact (InteractionRisk.complementary_gain γ
      (InteractionRisk.variance (μ:=μ) Z hZ (hm false) 0-
        InteractionRisk.variance (μ:=μ) Z hZ (hm true) 0)
      (InteractionRisk.variance (μ:=μ) Z hZ (hm false) 1)).2

end
end MindFormal.A641Awareness

