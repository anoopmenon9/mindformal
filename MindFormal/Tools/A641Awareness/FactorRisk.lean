import MindFormal.Tools.A641Awareness.ConditionalRisk
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.FactorRisk
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def bit (z : Bool) : ℝ := if z=true then 1 else 0

theorem bit_sq (z : Bool) : bit z^2=bit z := by cases z <;> norm_num [bit]

theorem bit_bound (z : Bool) : ‖bit z‖ ≤ 1 := by cases z <;> norm_num [bit]

theorem bit_measurable : Measurable bit := measurable_of_finite _

variable {Ω D : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [Fintype D] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Z : D → Ω → Bool) (hZ : ∀ d,Measurable (Z d))

def conjunction (ω : Ω) : ℝ := ∏ d,bit (Z d ω)

omit mΩ in
theorem conjunction_indicator : conjunction Z=
    (⋂ d,Z d ⁻¹' {true}).indicator (1:Ω→ℝ) := by
  funext ω
  simp [conjunction,bit,Fintype.prod_boole,Set.indicator]

include hZ

omit [Fintype D] in
theorem bit_memLp (d : D) : MemLp (fun ω ↦ bit (Z d ω)) 2 μ :=
  MemLp.of_bound (bit_measurable.comp (hZ d)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ω ↦ bit_bound _)

theorem conjunction_memLp : MemLp (conjunction Z) 2 μ := by
  apply MemLp.of_bound ((Finset.measurable_prod Finset.univ fun d _ ↦ bit_measurable.comp (hZ d)).aestronglyMeasurable) 1
  apply Filter.Eventually.of_forall
  intro ω
  change ‖conjunction Z ω‖ ≤ 1
  rw [conjunction_indicator]
  by_cases h : ω ∈ ⋂ d,Z d ⁻¹' {true} <;> simp [h]

def target : Lp ℝ 2 μ := (conjunction_memLp (μ:=μ) Z hZ).toLp
def factor (d : D) : Lp ℝ 2 μ := (bit_memLp (μ:=μ) Z hZ d).toLp
def variance (hm : m ≤ mΩ) (d : D) : ℝ :=
  ‖factor (μ:=μ) Z hZ d-ConditionalRisk.posterior hm (factor (μ:=μ) Z hZ d)‖^2
def q (d : D) : Ω → ℝ := μ[(fun ω ↦ bit (Z d ω))|m]

/-- Eventwise conditional independence of the finite binary factors.
This definition works on an arbitrary probability space; it requires no
regular conditional probability kernel or standard-Borel ambient space. -/
def ConditionalIndependent : Prop :=
  ∀ v : D → Bool,
    μ[(⋂ d,Z d ⁻¹' {v d}).indicator (1:Ω→ℝ)|m] =ᵐ[μ]
      fun ω ↦ ∏ d,μ[(Z d ⁻¹' {v d}).indicator (1:Ω→ℝ)|m] ω

/-- The all-positive event is one of the conditional independence tests. -/
theorem posterior_product (hm : m ≤ mΩ)
    (hc : ConditionalIndependent (m:=m) (μ:=μ) Z) :
    ConditionalRisk.posterior hm (target (μ:=μ) Z hZ)=ᵐ[μ]
      fun ω ↦ ∏ d,q (μ:=μ) (m:=m) Z d ω := by
  have hh := hc (fun _ ↦ true)
  have ht := (conjunction_memLp (μ:=μ) Z hZ).condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
  have hi (d : D) : (fun ω ↦ bit (Z d ω))=
      (Z d ⁻¹' {true}).indicator (1:Ω→ℝ) := by
    funext ω
    simp [bit,Set.indicator]
  apply ht.trans
  rw [conjunction_indicator]
  filter_upwards [hh] with ω hω
  simpa only [q,hi,Finset.prod_apply,Pi.one_def] using hω

omit [Fintype D] in
theorem factor_moment (hm : m ≤ mΩ) {π : ℝ}
    (hπ : ∀ d,μ.real (Z d ⁻¹' {true})=π) (d : D) :
    (∫ ω,q (μ:=μ) (m:=m) Z d ω^2 ∂μ)=π-variance (μ:=μ) Z hZ hm d := by
  have hbit : ‖factor (μ:=μ) Z hZ d‖^2=π := by
    rw [ConditionalRisk.norm_sq]
    calc
      _ = ∫ ω,bit (Z d ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [(bit_memLp (μ:=μ) Z hZ d).coeFn_toLp] with ω hω
        change ((bit_memLp (μ:=μ) Z hZ d).toLp _ ω)^2=_
        rw [hω,bit_sq]
      _ = μ.real (Z d ⁻¹' {true}) := by
        have hi : (fun ω ↦ bit (Z d ω))=(Z d ⁻¹' {true}).indicator (1:Ω→ℝ) := by
          funext ω; simp [bit,Set.indicator]
        rw [hi,integral_indicator ((hZ d) (measurableSet_singleton _))]
        change (∫ _ in Z d ⁻¹' {true},(1:ℝ) ∂μ)=_
        simp
      _ = π := hπ d
  have hproj := ConditionalRisk.information hm (factor (μ:=μ) Z hZ d)
  have he := (bit_memLp (μ:=μ) Z hZ d).condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
  have hp : ‖ConditionalRisk.posterior hm (factor (μ:=μ) Z hZ d)‖^2=
      ∫ ω,q (μ:=μ) (m:=m) Z d ω^2 ∂μ := by
    rw [ConditionalRisk.norm_sq]
    exact integral_congr_ae (he.mono fun ω hω ↦ congrArg (fun z:ℝ ↦ z^2) hω)
  unfold variance
  linarith

theorem target_moment {π : ℝ} (hπ : ∀ d,μ.real (Z d ⁻¹' {true})=π)
    (hi : iIndepFun Z μ) : ‖target (μ:=μ) Z hZ‖^2=π^Fintype.card D := by
  have hb := hi.comp (fun _ ↦ bit) (fun _ ↦ bit_measurable)
  have hh := ConditionalRisk.posterior_product_moment (fun d ω ↦ bit (Z d ω))
    (fun d ↦ bit_measurable.comp (hZ d)) hb
  rw [ConditionalRisk.norm_sq]
  calc
    _ = ∫ ω,(conjunction Z ω)^2 ∂μ :=
      integral_congr_ae ((conjunction_memLp (μ:=μ) Z hZ).coeFn_toLp.mono
        fun ω hω ↦ congrArg (fun z:ℝ ↦ z^2) hω)
    _ = ∏ d,∫ ω,bit (Z d ω)^2 ∂μ := hh
    _ = ∏ _d : D,π := by
      apply Finset.prod_congr rfl
      intro d _
      simp_rw [bit_sq]
      have hi : (fun ω ↦ bit (Z d ω))=(Z d ⁻¹' {true}).indicator (1:Ω→ℝ) := by
        funext ω; simp [bit,Set.indicator]
      rw [hi,integral_indicator ((hZ d) (measurableSet_singleton _))]
      change (∫ _ in Z d ⁻¹' {true},(1:ℝ) ∂μ)=_
      simpa only [setIntegral_const,smul_eq_mul,mul_one] using hπ d
    _ = _ := by simp

/-- AS6.13 for arbitrary independent channel spaces. The measurable
factor map includes all repetitions of that factor. The equality identifies
the conditional mean of each bit with that channel's posterior; no loss or
successful native read is supplied as a premise. -/
theorem native_risk (hm : m ≤ mΩ)
    {π : ℝ} (hπ : ∀ d,μ.real (Z d ⁻¹' {true})=π)
    (hi : iIndepFun Z μ) (hc : ConditionalIndependent (m:=m) (μ:=μ) Z)
    {R : D → Type*} [∀ d,MeasurableSpace (R d)]
    (channel : ∀ d,Ω → R d) (hchannel : ∀ d,Measurable (channel d))
    (hind : iIndepFun channel μ)
    (post : ∀ d,R d → ℝ) (hpost : ∀ d,Measurable (post d))
    (hq : ∀ d,q (μ:=μ) (m:=m) Z d=ᵐ[μ] post d ∘ channel d)
    (read : Lp ℝ 2 μ) (hr : AEStronglyMeasurable[m] read μ) :
    ‖target (μ:=μ) Z hZ-read‖^2=π^Fintype.card D-
      (∏ d : D,(π-variance (μ:=μ) Z hZ hm d))+
      ‖read-ConditionalRisk.posterior hm (target (μ:=μ) Z hZ)‖^2 := by
  have hprod := posterior_product Z hZ hm hc
  have hall := ae_all_iff.mpr hq
  have hp : ‖ConditionalRisk.posterior hm (target (μ:=μ) Z hZ)‖^2=
      ∏ d : D,(π-variance (μ:=μ) Z hZ hm d) := by
    rw [ConditionalRisk.norm_sq]
    calc
      _ = ∫ ω,(∏ d,post d (channel d ω))^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hprod,hall] with ω hω ha
        rw [hω]
        congr 1
        exact Finset.prod_congr rfl fun d _ ↦ ha d
      _ = ∏ d,∫ ω,(post d (channel d ω))^2 ∂μ :=
        ConditionalRisk.posterior_product_moment _
          (fun d ↦ (hpost d).comp (hchannel d))
          (hind.comp post hpost)
      _ = _ := by
        apply Finset.prod_congr rfl
        intro d _
        rw [← factor_moment Z hZ hm hπ d]
        exact integral_congr_ae ((hq d).symm.mono fun ω hω ↦ congrArg (fun z:ℝ ↦ z^2) hω)
  rw [ConditionalRisk.decomposition hm _ _ hr,
    ConditionalRisk.information hm _,target_moment Z hZ hπ hi,hp]

end
end MindFormal.A641Awareness.FactorRisk
