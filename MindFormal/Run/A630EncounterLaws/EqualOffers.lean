import MindFormal.Run.A595Trade.GaussianQuote
import MindFormal.Tools.A630EncounterLaws.ScalarChoice

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open scoped BigOperators Topology NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

def buildup (A ν t : ℝ) := A*(1-Real.exp (-ν*t))

theorem buildup_monotone {A ν : ℝ} (hA : 0 ≤ A) (hν : 0 ≤ ν) :
    Monotone (buildup A ν) := by
  intro s t hst
  unfold buildup
  apply mul_le_mul_of_nonneg_left _ hA
  have he : Real.exp (-ν*t) ≤ Real.exp (-ν*s) := Real.exp_le_exp.mpr (by nlinarith)
  linarith

theorem output_guard (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : Fin N) (t : ℝ) (i : QuotingOutput r a) :
    r.nativeGuard H ω a false t i.val=
      r.nativeScore H ω a false t i.val-(r.member a).reads.actionBar := by
  simp [ObservedContinuation.nativeGuard,ObservedContinuation.nativeScore,
    PhysicalNativeReads.guards,PhysicalNativeReads.scores,i.property]

/-- The printed equal-offer certificate bounds actual score errors,
including live III/query writes and all other moving coordinates. Its
reserves are scalar cap/qualification inequalities; no native winner or
successful history is a field. Every competitor is an actual output. -/
structure EqualOfferBounds (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : Fin N) (k : ℕ) (values : QuotingOutput r a → ℝ)
    (A ν β error low high left right : ℝ) : Prop where
  amplitude : 0 ≤ A
  rate : 0 ≤ ν
  read_positive : 0<β
  released : r.nativeRelease H ω a false k ≤ right
  window : left ≤ right
  horizon : right ≤ H
  scores : ∀ t ∈ Icc (min (r.nativeRelease H ω a false k) left) right,
    ∀ i : QuotingOutput r a,
      |r.nativeScore H ω a false t i.val-(buildup A ν t+β*values i)| ≤ error
  left_reserve : buildup A ν left+β*high+error<(r.member a).reads.actionBar
  right_reserve : (r.member a).reads.actionBar+error ≤ buildup A ν right+β*low

theorem equal_offer_native_mark
    {r : ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {ω : Ω} {a : Fin N} {k : ℕ} {values : QuotingOutput r a → ℝ}
    {A ν β error low high left right : ℝ}
    (C : EqualOfferBounds r H ω a k values A ν β error low high left right)
    (caps : ∀ i, low ≤ values i ∧ values i ≤ high)
    (w : QuotingOutput r a)
    (gap : ∀ i, i≠w → 2*error<β*(values w-values i)) :
    ∃ t ∈ Icc left right, (r.records H ω a false).val.val k=(t,Sum.inl w.val) := by
  apply ObservedContinuation.RaceMargin.native_mark
  refine ⟨C.released,C.horizon,?_,?_,?_⟩
  · intro t hrel ht j
    cases hj : (r.member a).reads.outputs j with
    | false =>
      simp [ObservedContinuation.nativeGuard,PhysicalNativeReads.guards,hj]
    | true =>
      let i : QuotingOutput r a := ⟨j,hj⟩
      have hs := (abs_le.mp (C.scores t
        ⟨(min_le_left _ _).trans hrel,ht.le.trans C.window⟩ i)).2
      have hb := buildup_monotone C.amplitude C.rate ht.le
      have hv := mul_le_mul_of_nonneg_left (caps i).2 C.read_positive.le
      rw [show j=i.val from rfl,output_guard]
      linarith [C.left_reserve]
  · rw [output_guard]
    have hs := (abs_le.mp (C.scores right
      ⟨(min_le_left _ _).trans C.released,le_rfl⟩ w)).1
    have hv := mul_le_mul_of_nonneg_left (caps w).1 C.read_positive.le
    linarith [C.right_reserve]
  · intro t ht j hj hqual
    let i : QuotingOutput r a := ⟨j,native_qualified_output r H ω a t j hqual⟩
    have hiw : i≠w := fun h ↦ hj (congrArg Subtype.val h)
    have htime : t∈Icc (min (r.nativeRelease H ω a false k) left) right :=
      ⟨(min_le_right _ _).trans ht.1,ht.2⟩
    have hs := (abs_le.mp (C.scores t htime i)).2
    have hw := (abs_le.mp (C.scores t htime w)).1
    have hd := gap i hiw
    have hstrict : r.nativeScore H ω a false t j<r.nativeScore H ω a false t w.val := by
      change r.nativeScore H ω a false t i.val<_
      linarith
    refine ⟨?_,hstrict⟩
    rw [show j=i.val from rfl,output_guard] at hqual
    rw [output_guard]
    linarith

end
end MindFormal.A630EncounterLaws
