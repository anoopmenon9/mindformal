import MindFormal.Run.A897RecallCompletion.ListPhases
import MindFormal.Tools.A897RecallCompletion.ListProbability

set_option linter.style.header false

/-! Literal same-run list preparation and its full signed III bill.
The separately owned formation/native event export is still needed to bind
these phase consumers to the complete probabilistic recall conclusion. -/
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A881RecallReports
open GivenCompleteHistory GivenHistoryDynamics
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A literal sequence of twelve equal-duration displays; the word drive
has no point-value argument. The same run then receives the free prompt.
This is a protocol definition, not a claim that native recall succeeds. -/
def twelveDisplayInput (wordDrive numeralDrive : Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Equiv.Perm (Fin 12)) (t : ℝ≥0) : GroupInput A N :=
  if t < 12 then ∑ j : Fin 12,
    if t ∈ Ico (displayStart j) (displayEnd j) then wordDrive j + numeralDrive (assigned j) else 0
  else if t < 32 then prompt else 0

omit [Fintype A] in
theorem twelveDisplayInput_prompt (wordDrive numeralDrive : Fin 12 → GroupInput A N)
    (prompt : GroupInput A N) (assigned : Equiv.Perm (Fin 12)) (t : ℝ≥0)
    (ht : t ∈ Ico (12 : ℝ≥0) 32) :
    twelveDisplayInput wordDrive numeralDrive prompt assigned t = prompt := by
  simp only [twelveDisplayInput, not_lt.mpr ht.1, ↓reduceIte, ht.2]

structure TwelveCreditData (C : TwelvePhases) where
  begin : Fin 12 → ℝ≥0
  h : ℝ≥0
  positive : 0 < h
  at_start : ∀ j, displayStart j ≤ begin j
  in_display : ∀ j, begin j + h ≤ displayEnd j
  η : ℝ
  cw : ℝ
  an : ℝ
  υ : ℝ
  η_positive : 0 < η
  cw_positive : 0 < cw
  an_positive : 0 < an
  υ_positive : 0 < υ
  v₀ : ℝ
  ev : Fin 12 → ℝ
  rv : Fin 12 → ℝ
  Bv : Fin 12 → ℝ
  bv : Fin 12 → ℝ

def TwelveCreditData.rate {C : TwelvePhases} (D : TwelveCreditData C) : ℝ :=
  D.η * D.cw * D.an * D.υ

theorem TwelveCreditData.rate_positive {C : TwelvePhases} (D : TwelveCreditData C) :
    0 < D.rate := mul_pos (mul_pos (mul_pos D.η_positive D.cw_positive) D.an_positive) D.υ_positive

theorem TwelveCreditData.finish_before_recall {C : TwelvePhases} (D : TwelveCreditData C)
    (j : Fin 12) : D.begin j + D.h ≤ C.start j :=
  ((D.in_display j).trans (display_before_recall j)).trans (C.within_prompt j).1

/-- Complete signed III coefficients and innovations, through every point
of the recall phase. The later integral retains cross-credit, prediction
and cancellation from every word and numeral; nothing is frozen. -/
structure TwelveCreditPremises (a : A) (word : Fin 12 → Fin (N a))
    (b : Fin (n a)) (v : V a) (C : TwelvePhases) (D : TwelveCreditData C)
    (assigned : Equiv.Perm (Fin 12)) (k : ℕ) (ω : Ω) : Prop where
  initial : ∀ j, |mindValue (E.observed.path a (D.begin j) ω) (word j) b v - D.v₀| ≤ D.ev j
  credit : ∀ j, ∀ u ∈ Icc (D.begin j : ℝ) (D.begin j + D.h),
    |valueForcing E a ω (word j) b v u.toNNReal - D.rate * ((assigned j).val + 1)| ≤ D.rv j
  later : ∀ j, ∀ r ∈ Icc (C.start j) (C.finish j),
    |∫ u in ((D.begin j + D.h : ℝ≥0) : ℝ)..r,
      writer E a ω u.toNNReal (.inr (.inr (.inl (word j, b, v))))| ≤ D.Bv j
  noise : ∀ j, ∀ r ∈ Icc (C.start j) (C.finish j),
    |innovation E k a (.inr (.inr (.inl (word j, b, v)))) ω r -
      innovation E k a (.inr (.inr (.inl (word j, b, v)))) ω (D.begin j)| ≤ D.bv j

/-- All twelve fresh point credits are integrated on ONE unchanged native
experiment, uniformly until each phase ends (and hence until its preanswer
stop). This is preparation arithmetic, not a whole recall-success tag. -/
theorem native_twelve_signed_credit (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k a, (32 : ℝ≥0) ≤ (E.equations.window k).time ω →
      ∀ (word : Fin 12 → Fin (N a)) (b : Fin (n a)) (v : V a)
      (C : TwelvePhases) (D : TwelveCreditData C) (assigned : Equiv.Perm (Fin 12)),
      (∀ δ, (E.observed.member a).drift.response δ = δ) →
      TwelveCreditPremises E a word b v C D assigned k ω →
      ∀ j, ∀ r ∈ Icc (C.start j) (C.finish j),
      |mindValue (E.observed.path a r ω) (word j) b v -
        (D.v₀ + D.rate * D.h * ((assigned j).val + 1))| ≤
      D.ev j + (D.h : ℝ) * D.rv j + D.Bv j + D.bv j := by
  filter_upwards [native_numeral_credit E floor] with ω hc k a hk word b v C D assigned identity hp j r hr
  have h := hc k a 32 hk (word j) b v identity (D.begin j) (D.begin j + D.h) r
    le_self_add ((D.finish_before_recall j).trans hr.1)
    (hr.2.trans (C.within_prompt j).2) D.rate ((assigned j).val + 1) D.v₀
    (D.ev j) (D.rv j) (D.Bv j) (D.bv j)
    (hp.initial j) (hp.credit j) (hp.later j r hr) (hp.noise j r hr)
  simpa only [NNReal.coe_add, add_sub_cancel_left] using h

/-- Probability transfer for the literal native word event, once the
source coefficient-to-event implications have been proved. Those two
implications remain an explicit, UNTAGGED consumer boundary. -/
theorem literal_probability_sandwich (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a : A) (word : Fin 12 → Fin (N a)) (j : Fin 12) (Z : Ω → ℝ) (F : ℝ → ℝ)
    (K p Δ ε : ℝ) (cdf : ∀ x, ν.real {ω | Z ω ≤ x} = F x)
    (G : Set Ω) (hG : MeasurableSet G) (hp : 1 - ε ≤ ν.real G)
    (lower : ∀ ω ∈ G, Z ω ≤ K * p - Δ → ω ∈ literalRecall E a word j)
    (upper : ∀ ω ∈ G, ω ∈ literalRecall E a word j → Z ω ≤ K * p + Δ) :
    F (K * p - Δ) - ε ≤ ν.real (literalRecall E a word j) ∧
      ν.real (literalRecall E a word j) ≤ F (K * p + Δ) + ε :=
  list_cdf_sandwich ν Z F K p Δ ε cdf (literalRecall E a word j) G hG hp lower upper

/-- The literal balanced twelve-position error price, without asserting
the missing native event implications in a whole clause tag. -/
theorem literal_twelve_probability_error (ν : Fin 12 → Measure Ω)
    (a : A) (word : Fin 12 → Fin (N a)) (F : Fin 12 → ℝ → ℝ)
    (K p ε : ℝ) (Δ L : Fin 12 → ℝ) (hΔ : ∀ j, 0 ≤ Δ j)
    (sandwich : ∀ j, F j (K * p - Δ j) - ε ≤ (ν j).real (literalRecall E a word j) ∧
      (ν j).real (literalRecall E a word j) ≤ F j (K * p + Δ j) + ε)
    (density : ∀ j u v, |F j u - F j v| ≤ L j * |u - v|) :
    |twelveMean (fun j ↦ (ν j).real (literalRecall E a word j)) -
      twelveMean (fun j ↦ F j (K * p))| ≤ ε + (∑ j, L j * Δ j) / 12 :=
  twelve_probability_error _ _ L Δ ε (fun j ↦ cdf_error_of_sandwich _ _ _ _ _ _
    (hΔ j) (sandwich j).1 (sandwich j).2 (density j))

end
end MindFormal.A897RecallCompletion
