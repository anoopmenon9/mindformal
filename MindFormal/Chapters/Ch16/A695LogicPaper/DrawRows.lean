import MindFormal.Chapters.Ch16.A695LogicPaper.DrawLoading
import MindFormal.Run.A695LogicPaper.DrawExcursion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem activity_row_sq (n : ℕ) (σ₀ σs : ℝ) (u : Fin (n+4) → ℝ)
    (i : Fin (n+4)) :
    (∑ j, (drawMatrix n σ₀ σs u (.inr (.inl i)) j)^2)=
      (drawScale n σ₀ σs u (.inr (.inl i)))^2 := by
  simp [drawMatrix]

theorem relation_row_sq (n : ℕ) (σ₀ σs : ℝ) (u : Fin (n+4) → ℝ)
    (i k : Fin (n+4)) :
    (∑ j, (drawMatrix n σ₀ σs u (.inl (i,k)) j)^2)=σ₀^2 := by
  simp [drawMatrix,drawScale]

theorem ordinary_activity_sq (n : ℕ) (σ₀ σs : ℝ)
    (fg : Finset (Fin (n+4))) (hf : fg.card=1) (i : Fin (n+4)) :
    (∑ j, (drawMatrix n σ₀ σs (sensoryCode n fg) (.inr (.inl i)) j)^2)=σ₀^2 := by
  rw [activity_row_sq]
  simp [drawScale,weight_ordinary n fg hf]

theorem draw_activity_sq (n : ℕ) (σ₀ σs : ℝ)
    (fg : Finset (Fin (n+4))) (hf : fg.card=2) (i : Fin (n+4)) :
    (∑ j, (drawMatrix n σ₀ σs (sensoryCode n fg) (.inr (.inl i)) j)^2)=
      (if i=1 ∨ i=2 then σs else σ₀)^2 := by
  rw [activity_row_sq]
  simp [drawScale,weight_draw n fg hf]

def pricedRows (n : ℕ) : (Fin (n+4) ⊕ (Fin (n+4) × Fin (n+4))) →
    PageFamily.Coord (n+4)
  | .inl i => .inr (.inl i)
  | .inr ij => .inl ij

def pricedBudget (n : ℕ) (K : ℝ) : (Fin (n+4) ⊕ (Fin (n+4) × Fin (n+4))) → ℝ
  | .inl _ => activityNoiseRoom (n+4)
  | .inr _ => relationNoiseRoom (n+4) K

def modeCap (n : ℕ) (σ₀ σs : ℝ) (draw : Bool) :
    (Fin (n+4) ⊕ (Fin (n+4) × Fin (n+4))) → ℝ
  | .inl i => if draw ∧ (i=1 ∨ i=2) then σs else σ₀
  | .inr _ => σ₀

theorem budget_pos (n : ℕ) {K : ℝ} (hK : 0<K) : ∀ d, 0<pricedBudget n K d := by
  intro d
  cases d <;> dsimp [pricedBudget,activityNoiseRoom,relationNoiseRoom,
    rowDecayRoom,activityRoom] <;> positivity

theorem cap_pos (n : ℕ) {σ₀ σs : ℝ} (hσ₀ : 0<σ₀) (hs : 0<σs)
    (draw : Bool) : ∀ d, 0 < modeCap n σ₀ σs draw d := by
  intro d
  cases d <;> dsimp [modeCap]
  · split_ifs <;> assumption
  · exact hσ₀

theorem mode_row (n : ℕ) (σ₀ σs : ℝ) (draw : Bool)
    (fg : Finset (Fin (n+4))) (hf : fg.card=if draw then 2 else 1) (d) :
    (∑ j,(drawMatrix n σ₀ σs (sensoryCode n fg) (pricedRows n d) j)^2)=
      (modeCap n σ₀ σs draw d)^2 := by
  cases d with
  | inr ij => exact relation_row_sq n σ₀ σs _ ij.1 ij.2
  | inl i =>
    cases draw
    · simpa [modeCap,pricedRows] using ordinary_activity_sq n σ₀ σs fg hf i
    · simpa [modeCap,pricedRows] using draw_activity_sq n σ₀ σs fg hf i

/-- The actual experiment's conditional innovation price in either mode.
The input clause specifies the causal sensory display; neither a successful
native command nor an exit enclosure is a premise. -/
theorem mode_excursion (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs)
    {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω (n+4) 2 Unit Unit (PageFamily.Coord (n+4)))
    (hmind : E.mind=drawMind P σs) (draw : Bool)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime E.ground.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hH : ∀ᵐ ω ∂E.ground.μ, τ ω+1 ≤ E.horizon)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hinput : ∀ ω ∈ A, ∀ s : ℝ≥0, τ ω<s → s ≤ τ ω+1 →
      ∃ fg : Finset (Fin (n+4)), fg.card=(if draw then 2 else 1) ∧
        (E.own.data.toPhysicalNoiseData.globalData ω).input s=sensoryCode n fg) :
    E.ground.μ.real (A ∩ E.ownExcursion (pricedRows n) (pricedBudget n P.K) τ 1) ≤
      (∑ d,2*Real.exp (-(pricedBudget n P.K d)^2/
        (2*(modeCap n P.parameters.σ σs draw d)^2)))*E.ground.μ.real A := by
  have hsp : 0<σs := P.parameters.σ_pos.trans_le hs
  have hp := excursion_event E (pricedRows n) (pricedBudget n P.K)
    (modeCap n P.parameters.σ σs draw) (budget_pos n P.K_pos)
    (cap_pos n P.parameters.σ_pos hsp draw) hτ 1 (by norm_num) hH hA
  simp only [NNReal.coe_one,mul_one] at hp
  apply hp
  intro ω hω s hs0 hs1 d
  obtain ⟨fg,hfg,he⟩ := hinput ω hω s hs0 hs1
  unfold StateExperiment.ownLoading
  rw [hmind]
  change (∑ j,(drawMatrix n P.parameters.σ σs
    ((E.own.data.toPhysicalNoiseData.globalData ω).input s) (pricedRows n d) j)^2) ≤ _
  rw [he,mode_row n P.parameters.σ σs draw fg hfg]

end
end MindFormal.A695LogicPaper.PrivatePaper
