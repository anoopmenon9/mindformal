import FixedPointTheorems.brouwer
import MindFormal.Run.SupportHistory
import MindFormal.Chapters.Ch16.EndpointWelfare
import MindTag

set_option linter.style.header false

/-!
# Implementation-dependent compatible support (ORDER L614)

The only topological existence input is the licensed, kernel-checked Brouwer proof.
The experiment at the resulting price supplies its own judging state. Normalization
and horizon coverage are returned explicitly, as well as the complete L51 conclusion;
they are retained source hypotheses, not additional existence assumptions.
See `../L614.md` for the full binder reading, provenance and verification boundary.
-/

noncomputable section
open Set
open scoped BigOperators NNReal

namespace MindFormal.MarketWelfare

/-- Brouwer on an arbitrary finite commodity space, using only continuity on
the price domain and preservation of that domain. No ambient interior is required. -/
theorem price_selection_fixed_point {C : Type*} [Finite C]
    (prices : Set (C → ℝ)) (selection : (C → ℝ) → C → ℝ)
    (nonempty : prices.Nonempty) (compact : IsCompact prices)
    (convex : Convex ℝ prices) (continuous : ContinuousOn selection prices)
    (selfMap : Set.MapsTo selection prices prices) :
    ∃ p ∈ prices, selection p = p := by
  let _ : Fintype C := Fintype.ofFinite C
  let f : C(prices, prices) :=
    ⟨selfMap.restrict selection prices prices, continuous.mapsToRestrict selfMap⟩
  obtain ⟨p, fixed⟩ := brouwer_fixed_point prices convex compact nonempty f
  exact ⟨p.val, p.property, congrArg Subtype.val fixed⟩

end MindFormal.MarketWelfare

namespace MindFormal

/-- 18.26.6; ORDER L614. For arbitrary finite people and commodities, the
continuous self-selection of a nonempty compact convex normalized nonnegative
price set has a compatible price. At that price, balanced resources give balanced,
financially admissible transfers and exact target wealth. Full-domain budget
support uses the judging state actually produced by the same price-dependent
implementation on the same path and at the same time. Normalization and native
horizon coverage are also returned explicitly. This is pathwise conditional
support, without a measurable random selection or native attainment assertion.
P (primitive data and question): `Ω`, `_space`, `N`, `n`, `T`, `Λ`, `J`, `_ft`,
`_fl`, `_fj`, `P`, `C`, `_fp`, `_fc`, `prices`, `selection`, `E`, `z`, `H`,
`domain`, `judge`, `target`, `endowment`, `admissible`.
E (standing domain, named reference holds and complete controls): `_nonempty`,
`_compact`, `_convex`, `_normalized`, `_continuous`, `_selfMap`, `_horizon`,
`_resources`, `_admissible`, `_support`. U: none. Proof: the licensed finite
dimensional Brouwer theorem through `MarketWelfare.price_selection_fixed_point`,
and the installed `MarketWelfare.redistribution_finance`. Details: L614.md. -/
@[clause "18.26" 6]
theorem result_18_26_compatible_support_L614
    {Ω : Type*} [_space : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [_ft : Fintype T] [_fl : Fintype Λ] [_fj : Fintype J]
    {P C : Type*} [_fp : Fintype P] [_fc : Fintype C]
    (prices : Set (C → ℝ)) (selection : (C → ℝ) → C → ℝ)
    (E : (C → ℝ) → P → StateExperiment Ω N n T Λ J)
    (z : Ω) (H : ℝ≥0) (domain : P → Set (C → ℝ))
    (judge : P → MindState (Fin N) n T Λ → (C → ℝ) → (C → ℝ) → Prop)
    (target endowment : P → C → ℝ) (admissible : P → ℝ → Prop)
    (_nonempty : prices.Nonempty) (_compact : IsCompact prices)
    (_convex : Convex ℝ prices)
    (_normalized : ∀ p ∈ prices, (∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1)
    (_continuous : ContinuousOn selection prices)
    (_selfMap : ∀ p ∈ prices, selection p ∈ prices)
    (_horizon : ∀ p ∈ prices, ∀ l, H ≤ (E p l).horizon)
    (_resources : ∀ c, (∑ l, target l c) = ∑ l, endowment l c)
    (_admissible : ∀ p ∈ prices, ∀ l, admissible l
      (MarketWelfare.spending p (fun c ↦ target l c - endowment l c)))
    (_support : ∀ p ∈ prices, ∀ l y, y ∈ domain l →
      MarketWelfare.spending (selection p) y ≤
        MarketWelfare.spending (selection p) (target l) →
      judge l (((E p l).supportHistory z).state H) (target l) y) :
    ∃ p ∈ prices, selection p = p ∧
      (∑ l, MarketWelfare.spending p (fun c ↦ target l c - endowment l c)) = 0 ∧
      (∀ l, admissible l
        (MarketWelfare.spending p (fun c ↦ target l c - endowment l c))) ∧
      (∀ l, MarketWelfare.spending p (endowment l) +
        MarketWelfare.spending p (fun c ↦ target l c - endowment l c) =
          MarketWelfare.spending p (target l)) ∧
      (∀ l y, y ∈ domain l → MarketWelfare.spending p y ≤
        MarketWelfare.spending p (endowment l) +
          MarketWelfare.spending p (fun c ↦ target l c - endowment l c) →
        judge l (((E p l).supportHistory z).state H) (target l) y) ∧
      (∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1 ∧
      ∀ l, H ≤ (E p l).horizon := by
  obtain ⟨p, hp, fixed⟩ := MarketWelfare.price_selection_fixed_point
    prices selection _nonempty _compact _convex _continuous _selfMap
  obtain ⟨balanced, wealth, support_iff⟩ := MarketWelfare.redistribution_finance
    p target endowment _resources domain
    (fun l ↦ judge l (((E p l).supportHistory z).state H))
  refine ⟨p, hp, fixed, balanced, _admissible p hp, wealth,
    support_iff.mpr ?_, (_normalized p hp).1, (_normalized p hp).2, _horizon p hp⟩
  intro l y hy affordable
  apply _support p hp l y hy
  simpa only [fixed] using affordable

namespace MarketWelfare

/-- The exact stopped L51 proposition, with its original assumptions and
conclusion. The tagged theorem above additionally returns its already assumed
normalization and horizon facts. -/
def compatibleSupportExistence
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {P C : Type*} [Fintype P] [Fintype C]
    (prices : Set (C → ℝ)) (selection : (C → ℝ) → C → ℝ)
    (E : (C → ℝ) → P → StateExperiment Ω N n T Λ J)
    (z : Ω) (H : ℝ≥0) (domain : P → Set (C → ℝ))
    (judge : P → MindState (Fin N) n T Λ → (C → ℝ) → (C → ℝ) → Prop)
    (target endowment : P → C → ℝ) (admissible : P → ℝ → Prop) : Prop :=
  prices.Nonempty → IsCompact prices → Convex ℝ prices →
  (∀ p ∈ prices, (∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1) →
  ContinuousOn selection prices → (∀ p ∈ prices, selection p ∈ prices) →
  (∀ p ∈ prices, ∀ l, H ≤ (E p l).horizon) →
  (∀ c, (∑ l, target l c) = ∑ l, endowment l c) →
  (∀ p ∈ prices, ∀ l, admissible l
    (spending p (fun c ↦ target l c - endowment l c))) →
  (∀ p ∈ prices, ∀ l y, y ∈ domain l →
    spending (selection p) y ≤ spending (selection p) (target l) →
    judge l (((E p l).supportHistory z).state H) (target l) y) →
  ∃ p ∈ prices, selection p = p ∧
    (∑ l, spending p (fun c ↦ target l c - endowment l c)) = 0 ∧
    (∀ l, admissible l (spending p (fun c ↦ target l c - endowment l c))) ∧
    (∀ l, spending p (endowment l) +
      spending p (fun c ↦ target l c - endowment l c) = spending p (target l)) ∧
    ∀ l y, y ∈ domain l → spending p y ≤
      spending p (endowment l) + spending p (fun c ↦ target l c - endowment l c) →
      judge l (((E p l).supportHistory z).state H) (target l) y

/-- The literal wanted proposition follows by discarding only the returned
normalization and horizon receipts from the tagged full consumer. -/
theorem compatible_support_exact
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {P C : Type*} [Fintype P] [Fintype C]
    (prices : Set (C → ℝ)) (selection : (C → ℝ) → C → ℝ)
    (E : (C → ℝ) → P → StateExperiment Ω N n T Λ J)
    (z : Ω) (H : ℝ≥0) (domain : P → Set (C → ℝ))
    (judge : P → MindState (Fin N) n T Λ → (C → ℝ) → (C → ℝ) → Prop)
    (target endowment : P → C → ℝ) (admissible : P → ℝ → Prop) :
    compatibleSupportExistence prices selection E z H domain judge target endowment admissible := by
  intro nonempty compact convex normalized continuous selfMap horizon resources finance support
  obtain ⟨p, hp, fixed, balanced, admissibleAt, wealth, supported, _⟩ :=
    result_18_26_compatible_support_L614 prices selection E z H domain judge
      target endowment admissible nonempty compact convex normalized continuous selfMap
      horizon resources finance support
  exact ⟨p, hp, fixed, balanced, admissibleAt, wealth, supported⟩

end MarketWelfare
end MindFormal
