import MindFormal.Chapters.Ch16.A695LogicPaper.DrawRows

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def ordinaryPrice (n : ℕ) (K σ₀ : ℝ) : ℝ :=
  min 1 (2*(n+4)*Real.exp (-(activityNoiseRoom (n+4))^2/(2*σ₀^2))+
    2*(n+4)^2*Real.exp (-(relationNoiseRoom (n+4) K)^2/(2*σ₀^2)))

def drawPrice (n : ℕ) (K σ₀ σs : ℝ) : ℝ :=
  min 1 (2*((n+4)-2)*Real.exp (-(activityNoiseRoom (n+4))^2/(2*σ₀^2))+
    2*(n+4)^2*Real.exp (-(relationNoiseRoom (n+4) K)^2/(2*σ₀^2))+
    4*Real.exp (-(activityNoiseRoom (n+4))^2/(2*σs^2)))

theorem ordinary_price_sum (n : ℕ) (K σ₀ σs : ℝ) :
    (∑ d,2*Real.exp (-(pricedBudget n K d)^2/(2*(modeCap n σ₀ σs false d)^2)))=
      2*(n+4)*Real.exp (-(activityNoiseRoom (n+4))^2/(2*σ₀^2))+
        2*(n+4)^2*Real.exp (-(relationNoiseRoom (n+4) K)^2/(2*σ₀^2)) := by
  simp [Fintype.sum_sum_type,pricedBudget,modeCap,Finset.sum_const,
    Fintype.card_prod]
  ring

theorem draw_price_sum (n : ℕ) (K σ₀ σs : ℝ) :
    (∑ d,2*Real.exp (-(pricedBudget n K d)^2/(2*(modeCap n σ₀ σs true d)^2)))=
      2*((n+4)-2)*Real.exp (-(activityNoiseRoom (n+4))^2/(2*σ₀^2))+
        2*(n+4)^2*Real.exp (-(relationNoiseRoom (n+4) K)^2/(2*σ₀^2))+
        4*Real.exp (-(activityNoiseRoom (n+4))^2/(2*σs^2)) := by
  let p := 2*Real.exp (-(activityNoiseRoom (n+4))^2/(2*σs^2))
  let q := 2*Real.exp (-(activityNoiseRoom (n+4))^2/(2*σ₀^2))
  have h12 : (1 : Fin (n+4))≠2 := by
    intro h
    have he := congrArg Fin.val h
    norm_num [Nat.mod_eq_of_lt (by omega : 1<n+4),
      Nat.mod_eq_of_lt (by omega : 2<n+4)] at he
  have he (i : Fin (n+4)) :
      2*Real.exp (-(activityNoiseRoom (n+4))^2/
        (2*(if i=1 ∨ i=2 then σs else σ₀)^2))=
      q+(if i=1 then p-q else 0)+(if i=2 then p-q else 0) := by
    by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> simp_all [p,q]
  simp only [Fintype.sum_sum_type,pricedBudget,modeCap,
    true_and,he,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Fintype.card_prod,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,p,q]
  ring

/-- CRS.2's exact row counts, conditional on any event in the complete
entering information. The cap by one uses containment in that event. -/
theorem mode_failure (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs) {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hmind : E.mind=drawMind P σs) (draw : Bool)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ,τ ω+1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hinput : ∀ ω ∈ A,∀ s : ℝ≥0,τ ω<s → s ≤ τ ω+1 →
      ∃ fg : Finset (Fin (n+4)),fg.card=(if draw then 2 else 1) ∧
        (E.own.data.toPhysicalNoiseData.globalData ω).input s=sensoryCode n fg) :
    E.ground.μ.real (A ∩ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1) ≤
      (if draw then drawPrice n P.K P.parameters.σ σs else
        ordinaryPrice n P.K P.parameters.σ)*E.ground.μ.real A := by
  let := E.ground.probability
  have hp := mode_excursion n P hs E hmind draw hτ hH hA hinput
  have hone : E.ground.μ.real
      (A ∩ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1) ≤ E.ground.μ.real A :=
    measureReal_mono inter_subset_left
  cases draw
  · rw [ordinary_price_sum] at hp
    simp only [Bool.false_eq_true,ite_false,ordinaryPrice,min_def]
    split_ifs
    · simpa only [one_mul] using hone
    · exact hp
  · rw [draw_price_sum] at hp
    simp only [ite_true,drawPrice,min_def]
    split_ifs
    · simpa only [one_mul] using hone
    · exact hp

end
end MindFormal.A695LogicPaper.PrivatePaper
