import MindFormal.Tools.A641Awareness.ConditionalRisk
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.InteractionRisk
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

def sign (z : Bool) : ℝ := if z=true then 1 else -1

theorem sign_sq (z : Bool) : sign z^2=1 := by cases z <;> norm_num [sign]
theorem sign_abs (z : Bool) : |sign z|=1 := by cases z <;> norm_num [sign]
theorem sign_measurable : Measurable sign := measurable_of_finite _

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Z : Fin 2 → Ω → Bool) (hZ : ∀ d,Measurable (Z d))

def product (ω : Ω) : ℝ := ∏ d,sign (Z d ω)
def q (d : Fin 2) : Ω → ℝ := μ[(fun ω ↦ sign (Z d ω))|m]

include hZ

theorem factor_memLp (d : Fin 2) : MemLp (fun ω ↦ sign (Z d ω)) 2 μ :=
  MemLp.of_bound (sign_measurable.comp (hZ d)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ ↦ (sign_abs _).le)

omit hZ mΩ in
theorem product_sq (ω : Ω) : product Z ω^2=1 := by
  simp only [product,← Finset.prod_pow,sign_sq,Finset.prod_const_one]

theorem target_memLp (γ : ℝ) : MemLp (fun ω ↦ γ*product Z ω) 2 μ := by
  apply MemLp.of_bound
    (measurable_const.mul (Finset.measurable_prod Finset.univ
      fun d _ ↦ sign_measurable.comp (hZ d))).aestronglyMeasurable |γ|
  apply Filter.Eventually.of_forall
  intro ω
  change |γ*product Z ω|≤|γ|
  simp only [abs_mul,product,Finset.abs_prod,sign_abs,
    Finset.prod_const_one,mul_one,le_refl]

def factor (d : Fin 2) : Lp ℝ 2 μ := (factor_memLp (μ:=μ) Z hZ d).toLp
def target (γ : ℝ) : Lp ℝ 2 μ := (target_memLp (μ:=μ) Z hZ γ).toLp
def variance (hm : m≤mΩ) (d : Fin 2) : ℝ :=
  ‖factor (μ:=μ) Z hZ d-ConditionalRisk.posterior hm (factor (μ:=μ) Z hZ d)‖^2

/-- Full finite conditional independence, tested against every function
of each factor, rather than a hypothesis about the target loss. -/
def ConditionalIndependent : Prop :=
  ∀ f : Fin 2 → Bool → ℝ,
    μ[(fun ω ↦ ∏ d,f d (Z d ω))|m]=ᵐ[μ]
      fun ω ↦ ∏ d,μ[(fun ω ↦ f d (Z d ω))|m] ω

theorem factor_quality (hm : m≤mΩ) (d : Fin 2) :
    (∫ ω,q (m:=m) (μ:=μ) Z d ω^2 ∂μ)=1-variance (μ:=μ) Z hZ hm d := by
  have hn : ‖factor (μ:=μ) Z hZ d‖^2=1 := by
    rw [ConditionalRisk.norm_sq]
    calc
      _ = ∫ _ω,(1:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [(factor_memLp (μ:=μ) Z hZ d).coeFn_toLp] with ω hω
        change ((factor_memLp (μ:=μ) Z hZ d).toLp _ ω)^2=1
        rw [hω,sign_sq]
      _ = 1 := by simp
  have he := (factor_memLp (μ:=μ) Z hZ d).condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
  have hp : ‖ConditionalRisk.posterior hm (factor (μ:=μ) Z hZ d)‖^2=
      ∫ ω,q (m:=m) (μ:=μ) Z d ω^2 ∂μ := by
    rw [ConditionalRisk.norm_sq]
    exact integral_congr_ae (he.mono fun ω hω ↦ congrArg (fun x:ℝ ↦ x^2) hω)
  have hi := ConditionalRisk.information hm (factor (μ:=μ) Z hZ d)
  unfold variance
  linarith

theorem native_risk (hm : m≤mΩ) (γ : ℝ)
    (hc : ConditionalIndependent (m:=m) (μ:=μ) Z)
    {R : Fin 2 → Type*} [∀ d,MeasurableSpace (R d)]
    (channel : ∀ d,Ω → R d) (hchannel : ∀ d,Measurable (channel d))
    (hind : iIndepFun channel μ)
    (post : ∀ d,R d → ℝ) (hpost : ∀ d,Measurable (post d))
    (hq : ∀ d,q (m:=m) (μ:=μ) Z d=ᵐ[μ] post d ∘ channel d)
    (read : Lp ℝ 2 μ) (hr : AEStronglyMeasurable[m] read μ) :
    ‖target (μ:=μ) Z hZ γ-read‖^2=
      γ^2*(variance (μ:=μ) Z hZ hm 0+variance (μ:=μ) Z hZ hm 1-
        variance (μ:=μ) Z hZ hm 0*variance (μ:=μ) Z hZ hm 1)+
      ‖read-ConditionalRisk.posterior hm (target (μ:=μ) Z hZ γ)‖^2 := by
  have ht := (target_memLp (μ:=μ) Z hZ γ).condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
  have hscale := condExp_smul (μ:=μ) γ (product Z) m
  have hprod := hc (fun _ ↦ sign)
  have hposterior : ConditionalRisk.posterior hm (target (μ:=μ) Z hZ γ)=ᵐ[μ]
      fun ω ↦ γ*∏ d,q (m:=m) (μ:=μ) Z d ω := by
    filter_upwards [ht,hscale,hprod] with ω ht hs hp
    exact ht.trans (hs.trans (congrArg (γ*·) hp))
  have htarget : ‖target (μ:=μ) Z hZ γ‖^2=γ^2 := by
    rw [ConditionalRisk.norm_sq]
    calc
      _ = ∫ _ω,γ^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [(target_memLp (μ:=μ) Z hZ γ).coeFn_toLp] with ω hω
        change ((target_memLp (μ:=μ) Z hZ γ).toLp _ ω)^2=γ^2
        rw [hω,mul_pow,product_sq,mul_one]
      _ = _ := by simp
  have hall := ae_all_iff.mpr hq
  have hp : ‖ConditionalRisk.posterior hm (target (μ:=μ) Z hZ γ)‖^2=
      γ^2*((1-variance (μ:=μ) Z hZ hm 0)*(1-variance (μ:=μ) Z hZ hm 1)) := by
    rw [ConditionalRisk.norm_sq]
    calc
      _ = ∫ ω,γ^2*(∏ d,post d (channel d ω))^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hposterior,hall] with ω hp ha
        rw [hp,mul_pow]
        congr 2
        exact Finset.prod_congr rfl fun d _ ↦ ha d
      _ = γ^2*(∏ d,∫ ω,(post d (channel d ω))^2 ∂μ) := by
        rw [integral_const_mul]
        congr 1
        exact ConditionalRisk.posterior_product_moment (fun d ω ↦ post d (channel d ω))
          (fun d ↦ (hpost d).comp (hchannel d)) (hind.comp post hpost)
      _ = γ^2*(∏ d,(1-variance (μ:=μ) Z hZ hm d)) := by
        congr 1
        apply Finset.prod_congr rfl
        intro d _
        rw [← factor_quality Z hZ hm d]
        exact integral_congr_ae ((hq d).symm.mono fun ω hω ↦ congrArg (fun x:ℝ ↦ x^2) hω)
      _ = _ := by rw [Fin.prod_univ_two]
  rw [ConditionalRisk.decomposition hm _ _ hr,ConditionalRisk.information hm _,htarget,hp]
  ring

omit hZ in
/-- The complete gain/cost boundary for adding an A report in a pure
interaction task. Costs include the actual read's execution deficit. -/
theorem added_report (γ v₀ v₁ w exec₀ exec₁ comm₀ comm₁ : ℝ) :
    γ^2*(v₁+w-v₁*w)+exec₁+comm₁<
      γ^2*(v₀+w-v₀*w)+exec₀+comm₀ ↔
      (exec₁-exec₀)+(comm₁-comm₀)<γ^2*(v₀-v₁)*(1-w) := by
  constructor <;> intro h <;> nlinarith

omit hZ in
theorem complementary_gain (γ Δ w : ℝ) :
    γ^2*Δ*(1-(1:ℝ))=0 ∧
    (γ≠0 → 0<Δ → w<1 → 0<γ^2*Δ*(1-w)) := by
  refine ⟨by ring,?_⟩
  intro hγ hΔ hw
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hγ) hΔ) (sub_pos.mpr hw)

end
end MindFormal.A641Awareness.InteractionRisk

