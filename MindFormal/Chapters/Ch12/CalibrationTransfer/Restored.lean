import MindFormal.Run.CalibrationTransfer.Ordinary
import MindFormal.Chapters.Ch12.CalibrationTransfer.Algebra
import MindFormal.Chapters.Ch12.CalibrationTransfer.Information
import MindFormal.Chapters.Ch12.CalibrationTransfer.Moving
import MindFormal.Tools.JudgmentMargins.Calculus
import MindTag
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open CalibrationScale MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set
open scoped BigOperators NNReal ENNReal

/-- At an ordinary noise-free settled comparison the zero-floor balance
forces x=T, including the threshold branch; no extra zero-push hypothesis
or upper face is required. -/
theorem ordinary_settled_target {C : Type*} [Fintype C] {ν σ g : ℝ}
    {Z x k : C → ℝ} (F : HalflineFaces ν (fun _ ↦ 0) (normalizedTarget σ g Z) x k) :
    ∀ i, x i = normalizedTarget σ g Z i := by
  intro i
  exact (F.projected i).trans (max_eq_right (le_max_right _ _))

/-- 15.17.2; L604 at the restored printed U12. P: a complete finite
catalogue A+B, named positive interpreted probabilities summing to one,
one chi>0, nonnegative cutoff/supports and the actual unreported load L>0.
H: the labelled settled noise-free comparison x=T, with the ordinary
activity floor at zero. C: calibration requires chi+mg<1; whenever that
benchmark exists, its unique full-support residual gives the exact clipped
and active discrepancies, signed tests and simultaneous calibration iff all
residuals vanish. Zero atoms keep their support in B and obey the cutoff
iff. All recurrent cross terms, actual transforms and the complete pool are
retained. No acquisition is inferred. Ordinary settled normal balances
imply x=T by ordinary_settled_target; no cap or link floor is introduced. -/
@[clause "15.17" 2]
theorem result_15_17_2_L604 {A B : Type*} [Fintype A] [Fintype B]
    {χ g σ : ℝ} (hχ : 0 < χ) (hg : 0 ≤ g) (p : A → ℝ) (Z x : A ⊕ B → ℝ)
    (hp : ∑ a, p a = 1) (hpos : ∀ a, 0 < p a) (hZ : ∀ i, 0 ≤ Z i)
    (hload : 0 < σ + ∑ b, Z (.inr b))
    (hsettled : ∀ i, x i = normalizedTarget σ g Z i) :
    ((∀ a, x (.inl a) / χ = p a) → χ + (Fintype.card A : ℝ) * g < 1) ∧
      (χ + (Fintype.card A : ℝ) * g < 1 → CompleteSettledConclusions χ g σ p Z x) := by
  refine ⟨?_, fun hc ↦ complete_settled_conclusions hχ hg p Z x hp hpos hZ hload hc hsettled⟩
  intro hc
  have hr : ∀ a, normalizedTarget (σ + ∑ b, Z (.inr b)) g
      (fun a ↦ Z (.inl a)) a / χ = p a := by
    intro a
    rw [← hc a, hsettled]
    simp only [normalizedTarget, complete_pool_split σ Z]
  exact ((Judgment.positive_support_iff hχ hload p (fun a ↦ Z (.inl a)) hp hpos
    (fun a ↦ hZ (.inl a))).mp hr).1

variable {Ω A J D Seed : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- 15.17.4; L604, the restored signed-residual clause. P: a supplied
complete native history, truthful interpreted events and one chi>0.
H: every original writer, activity floor, gain/vector value/trace, focus
clock, act and causal return stays actual. C: upward error, disappearance
and reversal are exactly the three signs of the complete instantaneous
residual, including ongoing activity minus target, full competing supports,
threshold and fixed unit. The explicit complete-pool comparison holds the
rare support fixed while a competitor removes and reverses its upward
error. Rarity alone entails no sign. Settled U12 and finite noisy U15 give
the corresponding support tests and strict live margins. -/
@[clause "15.17" 4]
theorem result_15_17_4_L604 (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (a : A) {χ : ℝ} (hχ : 0 < χ)
    (label : D → Fin (N a)) (F : InterpretedEvents μ D) :
    SignedConclusions E a χ label F ∧
      (normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 0) true / (1 / 2) > 1 / 2 ∧
       normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 2) true / (1 / 2) = 1 / 2 ∧
       normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 1 else 3) true / (1 / 2) < 1 / 2) :=
  ⟨signed_conclusions E a hχ label F, competition_disappearance⟩

/-- 15.17.5; L604, the restored U14 clause. P/H: the expressly labelled
binding-dominant episode comparison with negligible across-case background,
weak read feedback and negligible threshold relative to signal; its two
reference activities are the printed common positive factor c times
(p/mu,(1-p)/(1-mu)), with 0<mu<1 and 0<p<1. C: their best one-unit read
is the displayed tilt, its exact discrepancy is positive for mu<1/2 and
zero at mu=1/2. The complete flight table mu=.1,p=.5,other row1/18 gives
ratio9:1, read .9 and error .4; every scale has maximal error at least .4.
This labelled corner asserts no native acquisition at finite coefficients;
those use the full support read and the separate U15 certificate. -/
@[clause "15.17" 5]
theorem result_15_17_5_L604 {c m p : ℝ} (hc : 0 < c) (hm : 0 < m) (hm1 : m < 1)
    (hp : 0 < p) (hp1 : p < 1) : BindingConclusions c m p :=
  binding_conclusions hc hm hm1 hp hp1

/-- The whole native path consequence on the one coefficient-derived event. -/
def OrdinaryPathConclusions (C : OrdinaryCertificateData (E := E) a H)
    (P : OrdinaryProfileData C) (χ : ℝ) (p : Fin (N a) → ℝ) (ω : Ω) : Prop :=
  (H : WithTop ℝ≥0) < C.toCertificate.stop ω ∧
    (∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
    P.ReadConclusions χ p ω ∧
    (∀ t ≤ H, E.observed.rawMode t ω a =
      residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
        (E.observed.records H ω a true).val t) ∧
    ∀ t : ℝ≥0, E.observed.input t ω = E.receipts.emit t
      (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω

def OrdinaryMovingConclusions (C : OrdinaryCertificateData (E := E) a H)
    (P : OrdinaryProfileData C) (χ : ℝ) (p : Fin (N a) → ℝ) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.stream ∧
    1 - C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω ∈ good, OrdinaryPathConclusions C P χ p ω

/-- Finite batteries pay participating run failures without independence;
all reads within one run share the event already derived for that run. -/
def OrdinaryBatteryConclusions (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (χ : ℝ) : Prop :=
  ∀ (K : ℕ) (member : Fin K → A) (horizon : Fin K → ℝ≥0)
    (C : (k : Fin K) → OrdinaryCertificateData (E := E) (member k) (horizon k))
    (P : (k : Fin K) → OrdinaryProfileData (C k))
    (p : (k : Fin K) → Fin (N (member k)) → ℝ),
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ k, (C k).toCertificate.errorProbability) ≤ μ.real good ∧
        ∀ ω ∈ good, ∀ k, OrdinaryPathConclusions (C k) (P k) χ (p k) ω

theorem ordinary_battery [Finite J] {χ : ℝ} (hχ : 0 < χ) :
    OrdinaryBatteryConclusions E χ := by
  intro K member horizon C P p
  choose good hm hs hp hg using fun k ↦ (P k).native_read hχ (p k)
  obtain ⟨hgm, hmass⟩ := JudgmentMargins.intersection_mass μ good
    (fun k ↦ (C k).toCertificate.errorProbability) hm hp
  exact ⟨⋂ k, good k, hgm, hmass,
    fun ω hω k ↦ hg k ω (mem_iInter.mp hω k)⟩

/-- 15.17.6; L604, restored U15. P: EQUATIONS' finite original Brownian
family and a supplied complete native history, ordinary activity floor0,
unbounded links/values, fixed chi>0 and specified interpreted frequencies.
H: OrdinaryCertificateData contains only input/entering envelopes, all-mode
full writer and original-loading energy bounds and precisely the printed
strict X/W/v closure inequalities. OrdinaryProfileData contains the finite
partition, complete support profiles/errors and entering uncertainty.
C: original stopped brackets imply one measurable innovation event with
min(1,epsilon_u+sum 2 exp(-b²/(2V))); V=0 costs0. Strict closure excludes
first exit, D4 bounds traces, and every full-pool target/activity/read error,
two-sided discrepancy and both strict signs hold at every time. The
comparison is the explicit nonnegative partitioned convolution, constructed
here, and E=discounted start+sum Gamma*dT+4b, with no boundary term. The
actual zero-floor regulator, gain, all values, focus/act clocks and causal
returns are retained. Finite batteries pay the union bill without
independence. No reference equation, successful event, no-exit, stochastic
mean or learned support is supplied as an extra premise. -/
@[clause "15.17" 6]
theorem result_15_17_6_L604 [Finite J] (C : OrdinaryCertificateData (E := E) a H)
    (P : OrdinaryProfileData C) {χ : ℝ} (hχ : 0 < χ) (p : Fin (N a) → ℝ) :
    OrdinaryMovingConclusions C P χ p ∧
      (∀ i (t : HorizonTime (H : ℝ)), P.reference i t = P.comparison i t) ∧
      OrdinaryBatteryConclusions E χ :=
  ⟨P.native_read hχ p, P.reference_eq, ordinary_battery hχ⟩

/-- 15.18.4; L604, restored U17/UC3. P/H: the same complete finite-source
ordinary U15 certificate and target probabilities. Latest-news sufficiency
identifies these with the latest table only in the world where it holds;
no equal rates, multiplication or erasure of previous state is required.
C: the constant-reference identity retains both entering discrepancy and
complete target discrepancy; exact target matching still leaves the
exponentially discounted entering activity. Varying support profiles use
the constructed partitioned convolution and exact U15 error/probability,
including entering uncertainty and old traces that continue to change the
target. Every original writer, focus/act clock, causal return and strict
sign margin is retained. There is no cap/link-floor correction and no
stochastic-mean substitution. The separate information obstruction does
not assume sufficiency or the positive settled endpoint holds. -/
@[clause "15.18" 4]
theorem result_15_18_4_L604 [Finite J] (C : OrdinaryCertificateData (E := E) a H)
    (P : OrdinaryProfileData C) {χ : ℝ} (hχ : 0 < χ) (p : Fin (N a) → ℝ) :
    OrdinaryMovingConclusions C P χ p ∧
      (∀ i (t : HorizonTime (H : ℝ)), P.reference i t = P.comparison i t) ∧
      (∀ (i : Fin (N a)) (start target t : ℝ),
        referenceActivity (E.observed.member a).activity.ν target start t / χ - p i =
          Real.exp (-(E.observed.member a).activity.ν * t) * (start / χ - p i) +
            (1 - Real.exp (-(E.observed.member a).activity.ν * t)) * (target / χ - p i)) ∧
      (∀ (i : Fin (N a)) (start t : ℝ),
        referenceActivity (E.observed.member a).activity.ν (χ * p i) start t / χ - p i =
          Real.exp (-(E.observed.member a).activity.ν * t) * (start / χ - p i)) := by
  refine ⟨P.native_read hχ p, P.reference_eq, fun _ _ _ _ ↦ constant_reference_error, ?_⟩
  intro i start t
  rw [constant_reference_error, mul_div_cancel_left₀ _ hχ.ne']
  ring

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (response : (ℕ → PresentedCase) → Seed → Ω)

/-- 15.18.5; L604. P: every 0<mu<=1/2; the printed same admissible
response kernel/program, supplied complete original-noise native history,
and a common original seed, with no hidden joint-bit feedback. H: the
explicit plus/minus PMFs and infinitely fresh cases, including the independent
selector, are constructed here. The response's only data argument is the
entire presented stream; acts and causal deliveries are part of its native
output. C: the complete single-bit/outcome training laws agree, both bits
are fair conditional on either outcome, the full histories and native
original drivers/innovations, gain/values/traces, focus/acts and query reads
agree under the displayed coupling, while pair11 has mass mu/2 and the
posteriors are 1 and 0. Arbitrary common randomized kernels also have the
same full native-sample law. No latest-news sufficiency or history equality
is assumed. No universal native solver is asserted. The proof also holds for arbitrary J,
so in particular for EQUATIONS' finite original source family. -/
@[clause "15.18" 5]
theorem result_15_18_5_L604 [MeasurableSpace Seed]
    {m : ℝ} (hm : 0 < m) (hh : m ≤ 1 / 2) :
    PairTables m hm hh ∧ NativePair E response ∧
      ∀ (ρ : Measure ((ℕ → CoupledCase) × Seed))
        (K : Kernel ((ℕ → PresentedCase) × Seed) Ω),
        K ∘ₘ ρ.map (fun z ↦ (plusPresented z.1, z.2)) =
          K ∘ₘ ρ.map (fun z ↦ (minusPresented z.1, z.2)) :=
  ⟨pair_tables hm hh, native_pair E response, full_kernel_equal⟩

/-- 15.18.6; L604. P: the same constructed rare-outcome pair, common
admissible accessible response and original seed; any probability law on
the coupled fresh cases/seed, any native query x/chi, measurable response,
and epsilon<1/2. H: neither distinguishability nor equality of reports is
a premise: both follow from the explicit private completions and the
response's accessible arguments. C: the native query reports coincide;
their two accuracy events are disjoint, probabilities sum to <=1 and one
is <=1/2. Their extended expected absolute errors sum to >=1 and one is
>=1/2, without a hidden integrability premise. The external constant-half
report attains both expected errors; no native realization of that report
or latest-news sufficiency is asserted. The proof works for arbitrary
original-source indices, in particular EQUATIONS' finite family. The law
may in particular be caseStream.prod seedLaw. -/
@[clause "15.18" 6]
theorem result_15_18_6_L604 [MeasurableSpace Seed]
    {m : ℝ} (hm : 0 < m) (hh : m ≤ 1 / 2)
    (ρ : Measure ((ℕ → CoupledCase) × Seed)) [IsProbabilityMeasure ρ]
    (hr : Measurable fun z : (ℕ → PresentedCase) × Seed ↦ response z.1 z.2)
    (a : A) (χ : ℝ) (t : ℝ≥0) (i : Fin (N a)) {ε : ℝ} (hε : ε < 1 / 2) :
    let R := fun z ↦ likelihood E.observed a χ t (plusSample response z) i
    PairTables m hm hh ∧ NativePair E response ∧
      (∀ z, R z = likelihood E.observed a χ t (minusSample response z) i) ∧
      Disjoint {z | |R z - 1| ≤ ε} {z | |R z| ≤ ε} ∧
      (ρ.real {z | |R z - 1| ≤ ε} + ρ.real {z | |R z| ≤ ε} ≤ 1 ∧
        (ρ.real {z | |R z - 1| ≤ ε} ≤ 1 / 2 ∨ ρ.real {z | |R z| ≤ ε} ≤ 1 / 2)) ∧
      1 ≤ expectedError ρ R 1 + expectedError ρ R 0 ∧
      ((1 / 2 : ℝ≥0∞) ≤ expectedError ρ R 1 ∨ (1 / 2 : ℝ≥0∞) ≤ expectedError ρ R 0) ∧
      (expectedError ρ (fun _ ↦ (1 / 2 : ℝ)) 1 = 1 / 2 ∧
        expectedError ρ (fun _ ↦ (1 / 2 : ℝ)) 0 = 1 / 2) := by
  let R := fun z ↦ likelihood E.observed a χ t (plusSample response z) i
  have hR : Measurable R :=
    (likelihood_measurable E.observed a χ t i).comp (measurable_plusSample response hr)
  exact ⟨pair_tables hm hh, native_pair E response,
    fun z ↦ (native_pair E response).queries z a χ t i, accuracy_disjoint R hε,
    accuracy_probability ρ R hR hε, expected_error_sum ρ R hR,
    expected_error_half ρ R hR, external_half_sharp ρ⟩


end
end MindFormal.CalibrationTransfer
