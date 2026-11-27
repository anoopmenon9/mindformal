import MindFormal.Chapters.Ch16.NativeMarketLedger
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.NativeMarketLedger
noncomputable section
open Set MeasureTheory ProbabilityTheory RetainedClock MarketReplay
open scoped NNReal
attribute [local instance] Classical.propDecidable MarketReplay.firstSpace
attribute [local instance] MarketReplay.finiteOptionSpace MarketReplay.finiteOptionSingleton
attribute [local irreducible] MarketReplay.replay MarketReplay.replayFuel
  MarketReplay.budget nextIndex

variable {A Price : Type} {N : A → ℕ}
  [Fintype A] [Nonempty A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype Price] [MeasurableSpace Price] [MeasurableSingletonClass Price]
  {Ω : Type*} [MeasurableSpace Ω]
  {n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}
  (stream : HomogeneousGroupWorld I G) (deadline minimum : ℝ≥0)
  (hd : 0 < deadline) (hm : 0 < minimum)
  (price : Price → ℝ) (accept : (a : A) → Fin (N a) → Bool)
  (jump : stream.world.Memory → Bilateral.Ledger A → Phase A N Price →
    stream.world.Memory × Bilateral.Ledger A × Plan A Price)
  (hj : ∀ s l p, PlanValid deadline minimum (jump s l p).2.2)
  (hjump : Measurable (fun p : Memory stream.world.Memory A N Price ↦ jump p.1 p.2.1 p.2.2))
  (initialLedger : Ω → Bilateral.Ledger A) (initialPhase : Ω → Phase A N Price)
  (ledger_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialLedger)
  (phase_measurable : @Measurable _ _ (G.filtration 0) inferInstance initialPhase)
  (initial_valid : ∀ ω, PhaseValid deadline minimum (initialPhase ω))
  (read : ValidMemory stream.world.Memory A N Price deadline minimum →
    (a : A) → Fin (N a) → ℝ)
  (read_measurable : Measurable read)
  (read_bound : ∀ a, ∃ U : ℝ, 0 ≤ U ∧ ∀ m, ‖read m a‖ ≤ U)
  (read_positive : ∀ m a, 0 ≤ read m a)
  (read_supported : ∀ m a i, i ∉ (I a).sensed → read m a i = 0)
  (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "W" => market stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported
local notation "P" => HomogeneousGroupWorld.program W admission constant complete start deadline
local notation "menu" => marketMenu deadline minimum hm
  (Prod.snd : CurrentSegmentProgram.State P →
    ValidMemory stream.world.Memory A N Price deadline minimum) measurable_snd

local notation "mark" => paidPriceMark stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start

local notation "markMeas" => paidPriceMark_measurable stream deadline minimum hd hm price
  accept jump hj hjump initialLedger initialPhase ledger_measurable phase_measurable initial_valid
  read read_measurable read_bound read_positive read_supported admission constant complete start

variable [DecidableEq Price]



/-- The accepted mass at a grid price is the mass of that actual paid mark. -/
def acceptedMass (π : Measure (P).State) [IsProbabilityMeasure π] (p : Price) : ℝ := by
  exact MarkedMass.mass (HomogeneousGroupWorld.completedMarkedLaw W admission constant complete
    start
    deadline menu π mark markMeas) (some p)



/-- The accepted-price distribution conditions the native paid mark on trade. -/
def acceptedPrice (π : Measure (P).State) [IsProbabilityMeasure π] (p : Price) : ℝ := by
  exact MarkedMass.price (HomogeneousGroupWorld.completedMarkedLaw W admission constant complete
    start
    deadline menu π mark markMeas) Option.isSome id (some p)



/-- The paid-price row averages the complete native record over fresh sources. -/
def priceRow (p : Price) : (P).State → ℝ :=
  (W).completedMarkRow admission constant complete start deadline menu mark
    (fun r ↦ decide (r = some p))



/-- Accepted masses equal the integrated rows of this same native kernel. -/
theorem acceptedMass_eq_integral (π : Measure (P).State) [IsProbabilityMeasure π] (p : Price) :
  (acceptedMass stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) p
    = ∫ x, (priceRow stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start) p x
    ∂π := by
  change ((HomogeneousGroupWorld.completedMarkedLaw W admission constant complete start
  deadline menu π mark markMeas)).mass (some p) = _
  rw [MarkedMass.option_mass_eq_accepted]
  exact (W).completed_accepted_eq_integral admission constant complete start
    deadline menu π mark markMeas (fun r ↦ decide (r = some p))

/-- The total accepted row is the sum of the paid-price rows. -/
theorem acceptedRow_integral (π : Measure (P).State) [IsProbabilityMeasure π] :
    (∫ x, (W).completedMarkRow admission constant complete start deadline menu mark
      Option.isSome x ∂π) = ∑ p, ∫ x, (priceRow stream deadline minimum hd hm price accept jump
        hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start) p x
    ∂π := by
  rw [← (W).completed_accepted_eq_integral admission constant complete start
    deadline menu π mark markMeas Option.isSome, MarkedMass.option_accepted]
  apply Finset.sum_congr rfl
  intro p _
  exact acceptedMass_eq_integral stream deadline minimum hd hm price accept jump hj hjump
    initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
    read_measurable read_bound read_positive read_supported admission constant complete start π p

/-- PM1.4: accepted prices equal the ratio of integrated paid-price rows,
by the existing completed-kernel ratio theorem at the market menu. -/
theorem acceptedPrice_eq_ratio (π : Measure (P).State) [IsProbabilityMeasure π] (p : Price) :
    (acceptedPrice stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) p
    = (∫ x, (priceRow stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start) p x
    ∂π) / ∑ q, ∫ x, (priceRow stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start) q x
    ∂π := by
  have he := (W).completed_price_eq_ratio admission constant complete start
    deadline menu π mark markMeas Option.isSome id (some p)
  have hflag : (fun r : Option Price ↦ r.isSome && decide (id r = some p)) =
      (fun r : Option Price ↦ decide (r = some p)) := by
    funext r
    cases r <;> simp
  rw [hflag] at he
  unfold KernelPoisson.freeRatio at he
  rw [acceptedRow_integral stream deadline minimum hd hm price accept jump hj hjump
    initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
    read_measurable read_bound read_positive read_supported admission constant complete start π]
      at he
  exact he

/-- Positive accepted mass makes PM1.4 a probability on the price grid. -/
theorem acceptedPrice_probability (π : Measure (P).State) [IsProbabilityMeasure π] (positive : 0
  < ∑ p, (acceptedMass stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) p) :
    (∀ p, 0 ≤ (acceptedPrice stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    p) ∧ (∑ p, (acceptedPrice stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    p) = 1 := by
  apply MarkedMass.option_price_normalized
  simpa only [MarkedMass.option_accepted, acceptedMass] using positive

/-- PM1.4's location is the mean under the same accepted distribution. -/
theorem accepted_mean (π : Measure (P).State) [IsProbabilityMeasure π] :
    ConditionalMassResponse.mean (acceptedMass stream deadline minimum hd hm price accept jump
      hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    price = ∑ p, (acceptedPrice stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) p
    * price p := by
  simpa only [acceptedPrice, MarkedMass.option_price_some, acceptedMass] using
    ConditionalMassResponse.mean_eq_weighted (acceptedMass stream deadline minimum hd hm price
      accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) price

/-- PM1.4's spread has exactly its stated pairwise half-sum form. -/
theorem accepted_spread (π : Measure (P).State) [IsProbabilityMeasure π] (positive : 0 < ∑ p,
  (acceptedMass stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) p) :
    ConditionalMassResponse.variance (acceptedMass stream deadline minimum hd hm price accept
      jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    price =
      (1 / 2 : ℝ) * ∑ p, ∑ q, (acceptedPrice stream deadline minimum hd hm price accept jump hj
        hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) p
    * (acceptedPrice stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) q
    * (price p - price q) ^ 2 := by
  simpa only [acceptedPrice, MarkedMass.option_price_some, acceptedMass] using
    ConditionalMassResponse.variance_half_sum (acceptedMass stream deadline minimum hd hm price
      accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    price positive.ne'

omit [DecidableEq Price] in
/-- Two different prices with positive accepted mass force positive spread. -/
theorem accepted_spread_positive (π : Measure (P).State) [IsProbabilityMeasure π] (positive : 0
  < ∑ p, (acceptedMass stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) p)
    (p q : Price) (hp : 0 < (acceptedMass stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    p) (hq : 0 < (acceptedMass stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    q) (hne : price p ≠ price q) :
    0 < ConditionalMassResponse.variance (acceptedMass stream deadline minimum hd hm price
      accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    price :=
  ConditionalMassResponse.variance_pos_of_two (acceptedMass stream deadline minimum hd hm price
    accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) price
    (fun r ↦ ((HomogeneousGroupWorld.completedMarkedLaw W admission constant complete start
  deadline menu π mark markMeas)).nonnegative (some r)) positive p q hp hq hne

/-- PM1.4's distribution identities hold for any entering probability,
hence for a selected invariant component giving full mass to fresh states.
Only positive accepted mass is needed in this theorem. -/
theorem stationary_price_distribution (π : Measure (P).State) [IsProbabilityMeasure π]
    (positive : 0 < ∑ p, (acceptedMass stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) p) :
    (∀ p, 0 ≤ (acceptedPrice stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    p) ∧ (∑ p, (acceptedPrice stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π)
    p) = 1 ∧
      (∀ p, (acceptedPrice stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start π) p
    = (∫ x, (priceRow stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start) p x
    ∂π) / ∑ q, ∫ x, (priceRow stream deadline minimum hd hm price accept jump hj hjump
  initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
  read_measurable read_bound read_positive read_supported admission constant complete start) q x
    ∂π) := by
  have hp := acceptedPrice_probability stream deadline minimum hd hm price accept jump hj hjump
    initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
    read_measurable read_bound read_positive read_supported admission constant complete start π
      positive
  exact ⟨hp.1, hp.2, acceptedPrice_eq_ratio stream deadline minimum hd hm price accept jump hj hjump
    initialLedger initialPhase ledger_measurable phase_measurable initial_valid read
    read_measurable read_bound read_positive read_supported admission constant complete start π⟩
end
end MindFormal.NativeMarketLedger
