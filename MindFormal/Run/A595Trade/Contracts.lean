import MindFormal.Run.A595Trade.EnclosedRace
import MindFormal.Run.A595Trade.Stages
import MindFormal.Run.A595Trade.CommonErrors
import MindFormal.Run.A595Trade.CompleteIto
import MindFormal.Run.A595Trade.PriceCompletion
import MindFormal.Run.A595Trade.GaussianQuote
import MindFormal.Tools.A595Trade.ReadSurvival
import MindFormal.Run.FiniteReference.Residual
set_option linter.style.header false
set_option linter.style.longLine false

/-! Transparent, universally quantified contracts used to state conjunctions
of the complete comparison/enclosure/endpoint and waiting arms. Every native
hypothesis and conclusion is written here; no success event is a field. -/
namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

def EnclosedNativeLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ},
  ∀
      (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
      (H : ℝ≥0) (ω : Ω) (a : Fin N) (index : ℕ) (winner : Fin (M a))
      (entry deadline L U eg es : ℝ) (guard score : ℝ → Fin (M a) → ℝ)
      (_hentry : entry ≤ L) (_hwindow : L ≤ U) (_hdeadline : U ≤ deadline)
      (_hrelease : r.nativeRelease H ω a false index ≤ U) (_hH : U ≤ H)
      (_hguard : ∀ t ∈ Icc (min (r.nativeRelease H ω a false index) L) U, ∀ i,
        |r.nativeGuard H ω a false t i - guard t i| ≤ eg)
      (_hscore : ∀ t ∈ Icc L U, ∀ i, |r.nativeScore H ω a false t i - score t i| ≤ es)
      (_hbefore : ∀ t, r.nativeRelease H ω a false index ≤ t → t < L →
        ∀ i, guard t i < -eg)
      (_hqualifies : eg ≤ guard U winner)
      (_hdominates : ∀ t ∈ Icc L U, ∀ i, i ≠ winner → -eg ≤ guard t i →
        eg ≤ guard t winner ∧ score t i + 2 * es < score t winner)
      (_hearlier : ∀ k, k < index → ((r.records H ω a false).val.val k).2 ≠ Sum.inr () →
        ((r.records H ω a false).val.val k).1 < entry) ,
  FirstMargin r H ω a index winner entry deadline

theorem EnclosedNativeLaw_proved : EnclosedNativeLaw := @enclosed_first_margin

def NativeStageLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J},
  ∀ {ι : Type*} [Fintype ι] {P : Protocol r} {m : ℕ}
      {past : MeasurableSpace Ω} (C : NativeStages (mΩ := mΩ) (r := r) (ι := ι) P m past) ,
  ∀ᵐ ω ∂μ, (∑ i, (NativeStages.rho (mΩ := mΩ) C) i * (NativeStages.Q (mΩ := mΩ) C) i * (NativeStages.gamma (mΩ := mΩ) C) i) ≤
        μ[((NativeStages.failed (mΩ := mΩ) C) ∪ {ω | Protocol.holdings (mΩ := mΩ) (r := r) P (m+1) ω ≠ Protocol.holdings (mΩ := mΩ) (r := r) P m ω}).indicator (1 : Ω → ℝ) | past] ω

theorem NativeStageLaw_proved : NativeStageLaw := @NativeStages.lower

def ConditionalStageLaw : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ],
  ∀ {ι : Type*} [Fintype ι]
      (past : MeasurableSpace Ω) (meeting quote assent : ι → Set Ω)
      (rho Q gamma : ι → ℝ) (mq ma : ι → MeasurableSpace Ω)
      (_hpq : ∀ i, past ≤ mq i) (_hpa : ∀ i, past ≤ ma i)
      (_hqsub : ∀ i, mq i ≤ mΩ) (_hasub : ∀ i, ma i ≤ mΩ)
      (_he : ∀ i, MeasurableSet[mq i] (meeting i))
      (_hq : ∀ i, MeasurableSet[mΩ] (quote i)) (_ha : ∀ i, MeasurableSet[mΩ] (assent i))
      (_heq : ∀ i, MeasurableSet[ma i] (meeting i ∩ quote i))
      (_hdisj : Pairwise (fun i j ↦ Disjoint (meeting i ∩ quote i) (meeting j ∩ quote j)))
      (_hr : ∀ i, ∀ᵐ ω ∂μ, rho i ≤ μ[(meeting i).indicator (1 : Ω → ℝ) | past] ω)
      (_hQ : ∀ i, 0 ≤ Q i) (_hg : ∀ i, 0 ≤ gamma i)
      (_hql : ∀ i, ∀ᵐ ω ∂μ, ω ∈ meeting i → Q i ≤
        μ[(quote i).indicator (1 : Ω → ℝ) | mq i] ω)
      (_hal : ∀ i, ∀ᵐ ω ∂μ, ω ∈ meeting i ∩ quote i → gamma i ≤
        μ[(assent i).indicator (1 : Ω → ℝ) | ma i] ω)
      {outcome : Set Ω} (_hout : MeasurableSet[mΩ] outcome)
      (_himplemented : ∀ i, meeting i ∩ quote i ∩ assent i ⊆ outcome) ,
  ∀ᵐ ω ∂μ, (∑ i, rho i * Q i * gamma i) ≤
        μ[outcome.indicator (1 : Ω → ℝ) | past] ω

theorem ConditionalStageLaw_proved : ConditionalStageLaw := @stages_conditional_factor

def NativeEndpointLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r),
  ∀ {K T D O : ℕ} (_hK : K ≤ N)
      (_hD : D ≤ 2 * O) (_hT : K * (N - K) ≤ T)
      (_hc : ∀ ω, (P.initial ω).holders.card = K)
      (decision : Fin D → Ω → DecisionSlot M)
      (sell buy : ℕ → Ω → Ticket M → Fin D)
      (_hsell : ∀ m < T, ∀ ω o, o ∈ P.book m ω →
        decision (sell m ω o) ω = .seller (P.cut (m + 1) ω) o)
      (_hbuy : ∀ m < T, ∀ ω o, o ∈ P.book m ω →
        decision (buy m ω o) ω = .buyer (P.cut (m + 1) ω) o)
      (_hquote : ∀ m < T, ∀ ω o, o ∈ P.book m ω → o.nativeQuote = false)
      (survival : Set Ω) {εsurv : ℝ} (_hsurv : μ.real survival ≤ εsurv)
      (_horder : ∀ ω, ω ∉ survival → ∀ m < T, ∀ o ∈ P.book m ω, ∀ z,
        o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
      (_hoffers : ∀ ω, ω ∉ survival → ∀ m < T, P.OfferedPairs m ω)
      (entering : Fin D → Set Ω) (past : Fin D → MeasurableSpace Ω)
      (_hsub : ∀ j, past j ≤ mΩ) (_hp : ∀ j, MeasurableSet[past j] (entering j))
      (_he : ∀ j, MeasurableSet {ω | ¬ (decision j ω).Certified r ω})
      (ε : Fin D → ℝ) (_hε : ∀ j, 0 ≤ ε j)
      (_hl : ∀ j, ∀ᵐ ω ∂μ, ω ∈ entering j →
        μ[({ω | ¬ (decision j ω).Certified r ω}).indicator (1 : Ω → ℝ) | past j] ω ≤ ε j)
      (_hentering : ∀ ω, ω ∉ survival → ∀ j,
        (∀ k, k < j → (decision k ω).Certified r ω) → ω ∈ entering j) ,
  D ≤ 2 * O ∧ μ.real {ω | P.holdings T ω ≠ top N K} ≤ εsurv + ∑ j, ε j

theorem NativeEndpointLaw_proved : NativeEndpointLaw := @Protocol.finite_first_error_endpoint

def CommonEndpointLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r),
  ∀ {K T D O : ℕ} (_hK : 0 < K) (_hKN : K < N)
      (_hD : D ≤ 2 * O) (_hT : ∀ ω, missing (top N K) (P.initial ω).holders = T)
      (c b : ℕ → ℝ) (_hcpos : ∀ i < N, 0 < c i) (_hb : StrictMonoOn b (Iio N))
      (price : ℝ) (_hprice : b (N - K - 1) < price ∧ price < b (N - K))
      (_hpricebook : ∀ m < T, ∀ ω o, o ∈ P.book m ω → o.price = price)
      (_hc : ∀ ω, (P.initial ω).holders.card = K)
      (decision : Fin D → Ω → DecisionSlot M)
      (sell buy : ℕ → Ω → Ticket M → Fin D)
      (_hsell : ∀ m < T, ∀ ω o, o ∈ P.book m ω →
        decision (sell m ω o) ω = .seller (P.cut (m + 1) ω) o)
      (_hbuy : ∀ m < T, ∀ ω o, o ∈ P.book m ω →
        decision (buy m ω o) ω = .buyer (P.cut (m + 1) ω) o)
      (_hquote : ∀ m < T, ∀ ω o, o ∈ P.book m ω → o.nativeQuote = false)
      (survival : Set Ω) {εsurv : ℝ} (_hsurv : μ.real survival ≤ εsurv)
      (_horder : ∀ ω, ω ∉ survival → ∀ m < T, ∀ o ∈ P.book m ω, ∀ z,
        o.Legal (P.histories m ω) z →
        bundleUtility (c o.seller.val) (b o.seller.val) true (z.cash o.seller) <
          bundleUtility (c o.seller.val) (b o.seller.val) false (z.cash o.seller + o.price) ∧
        bundleUtility (c o.buyer.val) (b o.buyer.val) false (z.cash o.buyer) <
          bundleUtility (c o.buyer.val) (b o.buyer.val) true (z.cash o.buyer - o.price))
      (_hoffers : ∀ ω, ω ∉ survival → ∀ m < T, P.OfferedPairs m ω)
      (entering : Fin D → Set Ω) (past : Fin D → MeasurableSpace Ω)
      (_hsub : ∀ j, past j ≤ mΩ) (_hp : ∀ j, MeasurableSet[past j] (entering j))
      (_he : ∀ j, MeasurableSet {ω | ¬ (decision j ω).Certified r ω})
      (ε : Fin D → ℝ) (_hε : ∀ j, 0 ≤ ε j)
      (_hl : ∀ j, ∀ᵐ ω ∂μ, ω ∈ entering j →
        μ[({ω | ¬ (decision j ω).Certified r ω}).indicator (1 : Ω → ℝ) | past j] ω ≤ ε j)
      (_hentering : ∀ ω, ω ∉ survival → ∀ j,
        (∀ k, k < j → (decision k ω).Certified r ω) → ω ∈ entering j) ,
  D ≤ 2 * O ∧ μ.real {ω | ¬ (P.holdings T ω = top N K ∧ P.gross T ω = T ∧
        P.prices T ω = List.replicate T price ∧
        (∀ i, (P.state T ω).cash i - (P.initial ω).cash i =
          price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val)))} ≤
        εsurv + ∑ j, ε j

theorem CommonEndpointLaw_proved : CommonEndpointLaw := @Protocol.common_first_error_endpoint

def CompleteReadLaw : Prop :=
  ∀ {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
    {M n : A → ℕ} {V Λ : A → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (w : E.observed.EquationWindow hB H),
  ∀
      (_hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S) (a : A)
      {F : MindState (Fin (M a)) (n a) (V a) (Λ a) → ℝ} (hF : ContDiff ℝ 2 F) (R : ℝ≥0) ,
  ∃ C : ℝ, ∃ hC : ∀ i t ω, |stateFirst F (stateLocalization (windowState E w a) R t ω) i| ≤ C,
        ∀ᵐ ω ∂μ, F (stateLocalization (windowState E w a) R H ω) -
          F (stateLocalization (windowState E w a) R 0 ω) =
          finiteStieltjes F (fun t ↦ stateLocalization (windowState E w a) R t ω)
            (fun t i ↦ localizedFiniteVariation (windowState E w a) R (windowFV E w a) i t ω) H +
          finiteStochasticTerm hB H hF
            (stateLocalization_predictable (windowState_adapted E w a) (windowState_continuous E w a) R)
            hC (fun i ↦ stateLocalizedRow H (windowState E w a) (windowState_adapted E w a)
              (windowState_continuous E w a) R (w.rows a i)) ω +
          (1/2:ℝ) * finiteCovarianceTerm F H
            (fun i ↦ stateLocalizedRow H (windowState E w a) (windowState_adapted E w a)
              (windowState_continuous E w a) R (w.rows a i)) (stateLocalization (windowState E w a) R) ω

theorem CompleteReadLaw_proved : CompleteReadLaw := @complete_window_ito

def ComparisonSurvivalLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ},
  ∀ (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
      (f : OriginalRow ℱ μ H J) (read A : ℝ≥0 → Ω → ℝ)
      (cap : Set Ω) {Δ drift b V ε : ℝ} (_hb : 0 < b) (_hV : 0 ≤ V)
      (_hgap : drift + b < Δ)
      (_hinit : ∀ ω ∈ cap, Δ ≤ read 0 ω)
      (_hA : ∀ ω ∈ cap, ∀ t ≤ H, -drift ≤ A t ω)
      (_hread : ∀ᵐ ω ∂μ, ∀ t ≤ H, read t ω = read 0 ω + A t ω + rowCont hB H f t ω)
      (_henergy : ∀ ω ∈ cap, sourceEnergy H f ω ≤ ENNReal.ofReal V)
      (_hcap : μ.real capᶜ ≤ ε) ,
  μ.real {ω | ∃ t ≤ H, read t ω ≤ 0} ≤ rowPrice b V + ε

theorem ComparisonSurvivalLaw_proved : ComparisonSurvivalLaw := @comparison_survival

def EventReadLaw : Prop :=
  ∀ {X L : Type*} (F : X → L → ℝ)
      (x : ℕ → X) (ledger : ℕ → L) (m : ℕ) ,
  F (x m) (ledger m) - F (x 0) (ledger 0) =
        ∑ j ∈ Finset.range m,
          ((F (x (j+1)) (ledger j) - F (x j) (ledger j)) +
            (F (x (j+1)) (ledger (j+1)) - F (x (j+1)) (ledger j)))

theorem EventReadLaw_proved : EventReadLaw := @read_event_accounting

def LipschitzReadLaw : Prop :=
  ∀ {X : Type*} [PseudoMetricSpace X] (read : X → ℝ)
      {L : ℝ≥0} (_hl : LipschitzWith L read) {x reference : X} {Δ δ : ℝ}
      (_href : Δ ≤ read reference) (_htube : dist x reference ≤ δ)
      (_hgap : (L : ℝ) * δ < Δ) ,
  0 < read x

theorem LipschitzReadLaw_proved : LipschitzReadLaw := @lipschitz_read_margin

def FiniteEnclosureLaw : Prop :=
  ∀
      {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
      [Fintype T] [Fintype Λ] [Fintype J]
      (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (_hH : H ≤ E.horizon)
      (R : Ω → ResidualReference N n T Λ H)
      (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
      (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance : ℝ}
      (_h_allowance : ∀ c, 0 < allowance c)
      (_h_stream : MeasurableSet stream) {failure : ℝ}
      (_h_mass : 1-failure ≤ E.ground.μ.real stream)
      (_h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
      (_h_d0 : 0 ≤ d0) (_h_L : 0 ≤ L) (_h_delta : 0 ≤ delta)
      (_h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
      (_h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
        (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
      (_h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
        ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
        ‖s-(R ω).path t‖ ≤ clearance →
        ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
            ((E.supportHistory ω).pulse t) s -
          (R ω).forcing t‖ ≤
          L*‖s-(R ω).path t‖+mismatch ω t)
      (_h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
        ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
        ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
        ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
          (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
      (_h_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance) ,
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
        1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
          2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
        ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
          (∀ t : HorizonTime (H : ℝ),
            ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤
              2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) ∧
            ‖(E.supportHistory ω).state t-(R ω).path t‖ < clearance) ∧
          ∀ t : ℝ≥0, t ≤ H → ∀ c,
            |(E.supportHistory ω).driver t c| < allowance c

theorem FiniteEnclosureLaw_proved : FiniteEnclosureLaw := @StateExperiment.residual_reference_event

def GaussianQuoteLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ},
  ∀
      (r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J)
      (H : ℝ≥0) (a : Fin N) (index : ℕ) (entry deadline threshold : ℝ)
      (Z : Ω → QuotingOutput r a → ℝ) (_hZ : Measurable Z)
      (mean eigen : QuotingOutput r a → ℝ)
      (U : EuclideanSpace ℝ (QuotingOutput r a) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (QuotingOutput r a))
      (_hlaw : μ.map Z = volume.withDensity (fun x ↦
        ENNReal.ofReal (spectralGaussianDensity mean eigen U x)))
      (j : QuotingOutput r a) {d bμ vmin vmax ε : ℝ} (_hd : 0 < d) (_hb : 0 ≤ bμ)
      (_hm : ∀ i, |mean i| ≤ bμ) (_hv : 0 < vmin)
      (_he : ∀ i, vmin ≤ eigen i ∧ eigen i ≤ vmax)
      (bad : Set Ω) (_hbad : μ.real bad ≤ ε)
      (_hc : ∀ ω, ω ∉ bad → ReleaseCoupling r H a index entry deadline threshold d Z ω) ,
  max 0 (gaussianBoxLower (Fintype.card (QuotingOutput r a)) threshold d bμ vmin vmax - ε) ≤
        μ.real {ω | FirstMark (nativeHistories r H ω) a index j.val entry deadline}

theorem GaussianQuoteLaw_proved : GaussianQuoteLaw := @gaussian_native_quote

def PriceSparseLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r),
  ∀ {K Q : ℕ} (_hK : 0 < K) (_hKN : K < N)
      (c b : ℕ → ℝ) (_hcpos : ∀ i < N, 0 < c i) (_hb : StrictMonoOn b (Iio N))
      (_hc : ∀ ω, (P.initial ω).holders.card = K) (price : ℝ)
      (_hinterior : b (N - K - 1) < price ∧ price < b (N - K))
      (_hprice : ∀ j ω o, o ∈ P.book j ω → o.price = price)
      (_hcomparison : ∀ j ω o, o ∈ P.book j ω → ∀ z, o.Legal (P.histories j ω) z →
        bundleUtility (c o.seller.val) (b o.seller.val) true (z.cash o.seller) <
          bundleUtility (c o.seller.val) (b o.seller.val) false (z.cash o.seller + o.price) ∧
        bundleUtility (c o.buyer.val) (b o.buyer.val) false (z.cash o.buyer) <
          bundleUtility (c o.buyer.val) (b o.buyer.val) true (z.cash o.buyer - o.price))
      (_hQ : ∀ ω, P.missingCost K 0 ω = Q)
      (past : ℕ → MeasurableSpace Ω) (_hsub : ∀ j, past j ≤ mΩ)
      (_hu : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω ≠ top N K})
      (_hm : ∀ j, MeasurableSet[mΩ] {ω | P.holdings (j + 1) ω ≠ P.holdings j ω})
      {p : ℝ} (_hp : 0 < p)
      (_hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → p ≤
        μ[({ω | P.holdings (j + 1) ω ≠ P.holdings j ω}).indicator (1 : Ω → ℝ) | past j] ω) ,
  (∀ᵐ ω ∂μ, ∃ m, P.holdings m ω = top N K ∧ P.gross m ω = Q ∧
        P.prices m ω = List.replicate Q price ∧
        (∀ i, (P.state m ω).cash i - (P.initial ω).cash i =
          price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val))) ∧
      (∫⁻ ω, SparseAgreement.extendedWait (fun j ↦ {ω | P.holdings j ω ≠ top N K}) ω ∂μ) ≤
        ENNReal.ofReal ((Q : ℝ) / p)

theorem PriceSparseLaw_proved : PriceSparseLaw := @Protocol.learned_sparse_price_completion

def PriceFiniteLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r),
  ∀ {K Q : ℕ} (_hK : K ≤ N)
      (_hc : ∀ ω, (P.initial ω).holders.card = K)
      (failed : ℕ → Set Ω) (_hf : Monotone failed)
      (_hd : ∀ j ω, ω ∉ failed (j + 1) → ∀ o ∈ P.book j ω, ∀ z,
        o.Legal (P.histories j ω) z → o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K)
      (_hQ : ∀ ω, P.missingCost K 0 ω = Q)
      (past : ℕ → MeasurableSpace Ω) (_hsub : ∀ j, past j ≤ mΩ) (_hm : Monotone past)
      (_hknown : ∀ j, MeasurableSet[past (j + 1)] (terminatedTrials N K P.holdings failed j))
      (_hstop : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω = top N K ∨ ω ∈ failed j})
      (p : ℕ → ℝ) (_hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
      (_hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → ω ∉ failed j → p j ≤
        μ[(terminatedTrials N K P.holdings failed j).indicator (1 : Ω → ℝ) | past j] ω)
      (m : ℕ) {ε : ℝ} (_hfail : μ.real (failed m) ≤ ε) ,
  μ.real {ω | P.holdings m ω ≠ top N K} ≤ min 1 (bernoulliTail p m Q + ε)

theorem PriceFiniteLaw_proved : PriceFiniteLaw := @Protocol.price_finite

def PriceExpectedLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r),
  ∀ {K Q : ℕ} (_hK : K ≤ N)
      (_hc : ∀ ω, (P.initial ω).holders.card = K)
      (_hd : ∀ j ω o, o ∈ P.book j ω → ∀ z, o.Legal (P.histories j ω) z →
        o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K)
      (_hQ : ∀ᵐ ω ∂μ, P.missingCost K 0 ω = Q)
      (past : ℕ → MeasurableSpace Ω) (_hsub : ∀ j, past j ≤ mΩ)
      (_hu : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω ≠ top N K})
      (_hm : ∀ j, MeasurableSet[mΩ] {ω | P.holdings (j + 1) ω ≠ P.holdings j ω})
      {p : ℝ} (_hp : 0 < p)
      (_hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → p ≤
        μ[({ω | P.holdings (j + 1) ω ≠ P.holdings j ω}).indicator (1 : Ω → ℝ) | past j] ω) ,
  (∫⁻ ω, SparseAgreement.extendedWait (fun j ↦ {ω | P.holdings j ω ≠ top N K}) ω ∂μ) ≤
        ENNReal.ofReal ((Q : ℝ) / p)

theorem PriceExpectedLaw_proved : PriceExpectedLaw := @Protocol.price_expected

def PriceAccountingLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r),
  ∀ {K : ℕ} (ω : Ω) (price : ℝ)
      (_hp : ∀ j o, o ∈ P.book j ω → o.price = price)
      (_hd : ∀ j o, o ∈ P.book j ω → ∀ z, o.Legal (P.histories j ω) z →
        o.seller.val ∉ top N K ∧ o.buyer.val ∈ top N K)
      (m : ℕ) (_ht : P.holdings m ω = top N K) ,
  P.gross m ω = missing (top N K) (P.initial ω).holders ∧
        P.prices m ω = List.replicate (missing (top N K) (P.initial ω).holders) price ∧
        (∀ i, (P.state m ω).cash i - (P.initial ω).cash i =
          price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val))

theorem PriceAccountingLaw_proved : PriceAccountingLaw := @Protocol.price_on_completion

def LearnedPriceLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r),
  ∀ {K : ℕ} (_hK : 0 < K) (_hKN : K < N)
      (ω : Ω) (_hc : (P.initial ω).holders.card = K) (c b : ℕ → ℝ)
      (_hcpos : ∀ i < N, 0 < c i) (_hb : StrictMonoOn b (Set.Iio N)) (price : ℝ)
      (_hprice : b (N - K - 1) < price ∧ price < b (N - K))
      (_hp : ∀ m < missing (top N K) (P.initial ω).holders, ∀ o ∈ P.book m ω, o.price = price)
      (_hcomparison : ∀ m < missing (top N K) (P.initial ω).holders, ∀ o ∈ P.book m ω,
        ∀ z, o.Legal (P.histories m ω) z →
        bundleUtility (c o.seller.val) (b o.seller.val) true (z.cash o.seller) <
          bundleUtility (c o.seller.val) (b o.seller.val) false (z.cash o.seller + o.price) ∧
        bundleUtility (c o.buyer.val) (b o.buyer.val) false (z.cash o.buyer) <
          bundleUtility (c o.buyer.val) (b o.buyer.val) true (z.cash o.buyer - o.price))
      (_hcover : ∀ m < missing (top N K) (P.initial ω).holders, P.PairCoverage m ω) ,
  let Q := missing (top N K) (P.initial ω).holders;
      P.holdings Q ω = top N K ∧ P.gross Q ω = Q ∧ P.prices Q ω = List.replicate Q price ∧
        (∀ i, (P.state Q ω).cash i - (P.initial ω).cash i =
          price * (unitHolding (P.initial ω).holders i.val - unitHolding (top N K) i.val))

theorem LearnedPriceLaw_proved : LearnedPriceLaw := @Protocol.learned_price_sweeps

def PredictableCompletionLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r),
  ∀ {K L : ℕ} (_hK : K ≤ N)
      (_hc : ∀ ω, (P.initial ω).holders.card = K)
      (failed : ℕ → Set Ω) (_hf : Monotone failed)
      (_ho : ∀ m ω, ω ∉ failed m → ∀ j < m, ∀ o ∈ P.book j ω, ∀ z,
        o.Legal (P.histories j ω) z → o.seller.val < o.buyer.val)
      (_hL : ∀ ω, deficit N K (P.holdings 0 ω) = L)
      (past : ℕ → MeasurableSpace Ω) (_hsub : ∀ j, past j ≤ mΩ)
      (_hu : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω ≠ top N K ∧ ω ∉ failed j})
      (_hs : ∀ j, MeasurableSet[mΩ] (terminatedTrials N K P.holdings failed j))
      (p : ℕ → Ω → ℝ) (_hp : ∀ j, Measurable[past j] (p j))
      (_hp01 : ∀ j ω, 0 ≤ p j ω ∧ p j ω ≤ 1)
      (_hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → ω ∉ failed j → p j ω ≤
        μ[(terminatedTrials N K P.holdings failed j).indicator (1 : Ω → ℝ) | past j] ω)
      (_hdiv : ∀ ω, (∀ j, P.holdings j ω ≠ top N K ∧ ω ∉ failed j) →
        (∑' j, ENNReal.ofReal (p j ω)) = ⊤) ,
  ∀ᵐ ω ∂μ, (∀ j, ω ∉ failed j) → ∃ j, P.holdings j ω = top N K

theorem PredictableCompletionLaw_proved : PredictableCompletionLaw := @Protocol.sparse_completion

def ConstantWaitingLaw : Prop :=
  ∀ {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {r : GroupsWorld.ObservedContinuation μ ℱ (Fin N) M n V Λ J} (P : Protocol r),
  ∀ {K L : ℕ} (_hK : K ≤ N)
      (_hc : ∀ᵐ ω ∂μ, (P.initial ω).holders.card = K)
      (_ho : ∀ᵐ ω ∂μ, ∀ m o, o ∈ P.book m ω → ∀ z,
        o.Legal (P.histories m ω) z → o.seller.val < o.buyer.val)
      (_hL : ∀ᵐ ω ∂μ, deficit N K (P.holdings 0 ω) = L)
      (past : ℕ → MeasurableSpace Ω) (_hsub : ∀ j, past j ≤ mΩ)
      (_hu : ∀ j, MeasurableSet[past j] {ω | P.holdings j ω ≠ top N K})
      (_hm : ∀ j, MeasurableSet[mΩ] {ω | P.holdings (j + 1) ω ≠ P.holdings j ω})
      {p : ℝ} (_hp : 0 < p)
      (_hl : ∀ j, ∀ᵐ ω ∂μ, P.holdings j ω ≠ top N K → p ≤
        μ[({ω | P.holdings (j + 1) ω ≠ P.holdings j ω}).indicator (1 : Ω → ℝ) | past j] ω) ,
  (∫⁻ ω, SparseAgreement.extendedWait (fun j ↦ {ω | P.holdings j ω ≠ top N K}) ω ∂μ) ≤
        ENNReal.ofReal ((L:ℝ)/p)

theorem ConstantWaitingLaw_proved : ConstantWaitingLaw := @Protocol.sparse_expected

end
end MindFormal.A595Trade
