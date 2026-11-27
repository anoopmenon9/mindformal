import MindFormal.Run.GroupsWorld.OfferRecord
import Mathlib.MeasureTheory.Integral.Prod
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Declared point and integral instruments of the stopped raw stream.
Their values can be retained as additional observation coordinates; an
uncountable pointwise product sigma field alone is not used to infer
measurability of a variable-time sample or a path integral. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory Set
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {Mark : Type*} [MeasurableSpace Mark]

def receiptAt (input : ℝ≥0 × (ℕ → Bool) → GroupInput A N)
    (p : OfferCode A N n V Λ Mark) (w : ℝ≥0) : GroupInput A N :=
  input (offerTime p.2.2.1.1 p.2.2.1.2 w, p.2.1.2)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem measurable_receiptAt {input : ℝ≥0 × (ℕ → Bool) → GroupInput A N}
    (hi : Measurable input) : Measurable fun z : OfferCode A N n V Λ Mark × ℝ≥0 ↦
      receiptAt input z.1 z.2 :=
  hi.comp ((measurable_offerTime.comp
    (measurable_fst.snd.snd.fst.prodMk measurable_snd)).prodMk
      measurable_fst.snd.fst.snd)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem measurable_receiptSample {input : ℝ≥0 × (ℕ → Bool) → GroupInput A N}
    (hi : Measurable input) {sample : OfferCode A N n V Λ Mark → ℝ≥0}
    (hs : Measurable sample) : Measurable fun p ↦ receiptAt input p (sample p) :=
  (measurable_receiptAt hi).comp (measurable_id.prodMk hs)

def receiptIntegral (input : ℝ≥0 × (ℕ → Bool) → GroupInput A N)
    (test : ℝ≥0 × GroupInput A N → ℝ) (H : ℝ≥0) (p : OfferCode A N n V Λ Mark) : ℝ :=
  ∫ w in Ioc 0 H, test (w, receiptAt input p w) ∂timeMeasure

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem measurable_receiptIntegral {input : ℝ≥0 × (ℕ → Bool) → GroupInput A N}
    (hi : Measurable input) {test : ℝ≥0 × GroupInput A N → ℝ}
    (ht : Measurable test) (H : ℝ≥0) :
    Measurable (receiptIntegral (n := n) (V := V) (Λ := Λ) (Mark := Mark) input test H) := by
  have hj : Measurable fun z : OfferCode A N n V Λ Mark × ℝ≥0 ↦
      test (z.2, receiptAt input z.1 z.2) :=
    ht.comp (measurable_snd.prodMk (measurable_receiptAt hi))
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

namespace PrimitiveGroup.NativeContinuation
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {hB : BrownianFiltration μ ℱ B}

omit [MeasurableSpace Mark] in
theorem receiptSample_identifies (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (sample : OfferCode A N n V Λ Mark → ℝ≥0) (ω : Ω) :
    receiptAt c.decode (r.offerCode L c entry exit marks ω)
        (sample (r.offerCode L c entry exit marks ω)) =
      r.rawInput (offerTime (entry ω) (exit ω)
        (sample (r.offerCode L c entry exit marks ω))) ω :=
  (c.identifies _ ω).symm

omit [MeasurableSpace Mark] in
theorem receiptIntegral_identifies (r : NativeContinuation G hB) (L : r.Regulator)
    (c : r.InputCoding) (entry : Ω → ℝ≥0) (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark)
    (test : ℝ≥0 × GroupInput A N → ℝ) (H : ℝ≥0) (ω : Ω) :
    receiptIntegral c.decode test H (r.offerCode L c entry exit marks ω) =
      ∫ w in Ioc 0 H, test (w, r.rawInput (offerTime (entry ω) (exit ω) w) ω) ∂timeMeasure := by
  unfold receiptIntegral
  congr 1
  funext w
  rw [r.receiptSample_identifies L c entry exit marks (fun _ ↦ w) ω]

end PrimitiveGroup.NativeContinuation
end
end MindFormal.GroupsWorld
