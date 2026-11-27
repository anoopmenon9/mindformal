import MindFormal.Tools.A695LogicPaper.SelectedPayment

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory
local instance (k : ℕ) : MeasurableSpace (Option (Fin (k+1))) := ⊤
local instance (k : ℕ) : MeasurableSingletonClass (Option (Fin (k+1))) := ⟨fun _ ↦ trivial⟩
variable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}

def actionPayment (action : Ω → Option (Fin (m+1))) (opponent : Ω → Fin (n+1))
    (pay : Fin (m+1) → Fin (n+1) → ℝ) (L : ℝ) (ω : Ω) : ℝ :=
  (action ω).elim L (fun i ↦ pay i (opponent ω))

omit [MeasurableSpace Ω] in
theorem actionPayment_bounds (action : Ω → Option (Fin (m+1)))
    (opponent : Ω → Fin (n+1)) (pay : Fin (m+1) → Fin (n+1) → ℝ) (L U : ℝ)
    (hp : ∀ i b,L≤pay i b ∧ pay i b≤U) (ω : Ω) :
    L≤actionPayment action opponent pay L ω ∧ actionPayment action opponent pay L ω≤U := by
  have hLU : L≤U := (hp 0 0).1.trans (hp 0 0).2
  cases he : action ω with
  | none => simp [actionPayment,he,hLU]
  | some i => simpa only [actionPayment,he,Option.elim_some] using hp i (opponent ω)

theorem actionPayment_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (action : Ω → Option (Fin (m+1))) (opponent : Ω → Fin (n+1))
    (ha : Measurable action) (ho : Measurable opponent)
    (pay : Fin (m+1) → Fin (n+1) → ℝ) (L U : ℝ)
    (hp : ∀ i b,L≤pay i b ∧ pay i b≤U) :
    Integrable (actionPayment action opponent pay L) μ := by
  let score : Option (Fin (m+1)) × Fin (n+1) → ℝ := fun z ↦ z.1.elim L (fun i ↦ pay i z.2)
  have hm := (measurable_of_finite score).comp (ha.prodMk ho)
  refine ⟨hm.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C := |L|+|U|) ?_⟩
  apply Filter.Eventually.of_forall
  intro ω
  change ‖actionPayment action opponent pay L ω‖≤_
  rw [Real.norm_eq_abs,abs_le]
  have hb := actionPayment_bounds action opponent pay L U hp ω
  have hL := neg_abs_le L
  have hU := le_abs_self U
  have hnL := abs_nonneg L
  have hnU := abs_nonneg U
  constructor <;> linarith

end
end MindFormal.A695LogicPaper.SecurityProgram
