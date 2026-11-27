import MindFormal.Chapters.Ch10.FiniteClassicalCoupling
import MindFormal.Chapters.Ch11.PendingResponses
import MindFormal.Chapters.Ch11.PendingCorner
import MindFormal.Chapters.Ch10.CompletedResponse
import MindFormal.Chapters.Ch10.Rules
import MindFormal.Chapters.Ch10.WriterBudget
import MindFormal.Chapters.Ch10.Native
import MindFormal.Chapters.Ch10.ResponseAlgebra
import MindFormal.Chapters.Ch10.Information
import MindFormal.Chapters.Ch10.CompleteRecord
import MindTag
import MindFormal.Chapters.Ch10.ReasoningPreparations.WasonFull
import MindFormal.Chapters.Ch10.ReasoningPreparations.WasonCorner
import MindFormal.Chapters.Ch10.ReasoningPreparations.Opposed
import MindFormal.Chapters.Ch10.ReasoningPreparations.BeliefFull
import MindFormal.Chapters.Ch10.L79Information
import MindFormal.Chapters.Ch10.OwnHistoryNative
import MindFormal.Chapters.Ch10.NegativeLink.Held
import MindFormal.Chapters.Ch10.ActivityDelay.SourceEvent
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Chapter 10, ORDER L04. Numbered statements and readings.
Native sentences use the complete own-noise run. Scalar held comparisons, abstract rule
algebra and table checks say their scope; acquisition and source-certificate gaps are
recorded in book/claims.json. New numbered statements await an independent read. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Logic
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] {C : Type*}

/-- 06.3 clause 1; ORDER L04. A and B are annotations on a complete StateExperiment, including
its world, measurable start, ground and constructed solution. samePhysical equates that
physical data; truth labels may differ. At draw omega and horizon H, their entire continuous
states and both native event records agree under the shared innovations. Gain, value, focus
and acts remain in the physical experiment. -/
@[clause "06.3" 1]
theorem result_06_3_truth_blind_history (A B : AnnotatedExperiment (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (samePhysical : A.physical = B.physical) (ω : Ω) (H : ℝ≥0) :
    A.history ω H = B.history ω H := by
  exact Logic.truth_blind_history (A := A) (B := B) (samePhysical := samePhysical) (ω := ω) (H :=
    H)

/-- 06.3 clause 1; ORDER L04. For annotated experiments A and B with samePhysical, a horizon H
and any history read into a measurable space Y, the observation pushforwards agree. The
ground law and solution rule are part of the fixed physical experiment. The physical value
ledger is retained. Different physical preparations or truth-dependent worlds are outside
this equality. -/
@[clause "06.3" 1]
theorem result_06_3_truth_blind_law {Y : Type*} [MeasurableSpace Y]
    (A B : AnnotatedExperiment (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J))
    (samePhysical : A.physical = B.physical) (H : ℝ≥0)
    (read : (C(ℝ, MindState (Fin N) n T Λ) × (ℕ → Option (ℝ × Fin N)) ×
      (ℕ → Option (ℝ × Fin N))) → Y) :
    A.physical.ground.μ.map (fun ω ↦ read (A.history ω H)) =
      B.physical.ground.μ.map (fun ω ↦ read (B.history ω H)) := by
  exact Logic.truth_blind_law (Y := Y) (A := A) (B := B) (samePhysical := samePhysical) (H := H)
    (read := read)

/-- 06.3 entry calculation; ORDER L04. For probability measures mu and nu, a measurable
affirmative event A (hA), and a bound hd on their probability difference by delta,
equal-prior binary accuracy is at most (1+delta)/2. This is the testing algebra only. The
common-kernel total-variation contraction needed for clause 2 is not assumed proved here. -/
@[clause "06.3"]
theorem result_06_3_binary_equal_prior (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) {δ : ℝ} (hd : |μ.real A-ν.real A| ≤ δ) :
    (μ.real Aᶜ + ν.real A)/2 ≤ (1+δ)/2 := by
  exact Logic.binary_equal_prior (μ := μ) (ν := ν) (A := A) (hA := hA) (δ := δ) (hd := hd)

/-- 06.13 clause 2; ORDER L04. For record maps R0 and R1 on measures mu and nu and an Option
Bool decoder, support supplies positive mass of every record in both worlds, and
terminatesSomewhere supplies one terminating decoder cell. Some answer error has positive
probability. These two steps are named supplies: the native full-support and
almost-sure-termination-to-cell arguments remain to be constructed. -/
@[clause "06.13" 2 if support terminatesSomewhere]
theorem result_06_13_support_excludes_exact_decoder {D : Type*} (μ ν : Measure Ω)
    (R₀ R₁ : Ω → D) (decode : D → Option Bool)
    (support : ∀ d, 0 < μ {ω | R₀ ω = d} ∧ 0 < ν {ω | R₁ ω = d})
    (terminatesSomewhere : ∃ d b, decode d = some b) :
    0 < μ {ω | decode (R₀ ω) = some true} ∨
      0 < ν {ω | decode (R₁ ω) = some false} := by
  exact Logic.support_excludes_exact_decoder (D := D) (μ := μ) (ν := ν) (R₀ := R₀) (R₁ := R₁)
    (decode := decode) (support := support) (terminatesSomewhere := terminatesSomewhere)

/-- 06.13 clause 3; ORDER L04. For eight probabilities p, hcap bounds p7 by one; h1,h2,h4 are
zero singleton effects and h3,h5,h6 are zero pair effects. Supplied hbase is strict
positivity of p0, which the native support theorem has not yet supplied. The third-order
effect cannot equal one. No numerical lower bound on rare native records is claimed. -/
@[clause "06.13" 3 if hbase]
theorem result_06_13_unit_cube_impossible (p : Fin 8 → ℝ) (hbase : 0 < p 0) (hcap : p 7 ≤ 1)
    (h1 : p 1-p 0 = 0) (h2 : p 2-p 0 = 0) (h4 : p 4-p 0 = 0)
    (h3 : p 3-p 1-p 2+p 0 = 0) (h5 : p 5-p 1-p 4+p 0 = 0)
    (h6 : p 6-p 2-p 4+p 0 = 0) :
    p 7-p 3-p 5-p 6+p 1+p 2+p 4-p 0 ≠ 1 := by
  exact Logic.unit_cube_impossible (p := p) (hbase := hbase) (hcap := hcap) (h1 := h1) (h2 := h2)
    (h4 := h4) (h3 := h3) (h5 := h5) (h6 := h6)

/-- 06.14 entry calculation; ORDER L04. The finite last-letter table has WCET code 5 (0101), and
the nonempty-both table has code 15 (1111), by kernel reduction over the length-three binary
battery. There are no hypotheses. This checks tables only: the shared native preparation,
fixed gain .01, zero other ports, original 54 innovations and signed writer bounds are not
instantiated. -/
@[clause "06.14"]
theorem result_06_14_formation_tables :
    binaryProfile (fun w i ↦ w.getLast? == some i) = 5 ∧
    binaryProfile (fun w _ ↦ !w.isEmpty) = 15 := by
  exact Logic.formation_tables

/-- 06.16 entry calculation; ORDER L04. With the sixteen explicit thirty-bit masks in
runtimeMasks, kernel reduction gives codes 0 through 15 on the same length-three
two-conclusion battery. There are no hypotheses. This is the finite specification, not
execution of the fixed 197-NOR program. The source's constant gain .01, zero primary/other
ports and original innovations remain missing from a built case. -/
@[clause "06.16"]
theorem result_06_16_runtime_profiles : runtimeMasks.map (fun k ↦ binaryProfile (maskRelation k)) =
    List.range 16 := by
  exact Logic.runtime_profiles

/-- 06.17 clause 1; ORDER L04. For admitted StateExperiment E, draw omega, time t in its horizon
and link i,j, the actual complete assembled Equation II drift is F-KW with linkForcing and
linkDamping expanded from all predictors, drive, traces and the current surprise gain. No
coefficient is held. The experiment supplies the existing own-noise path and native
feedback, not a scalar reference trajectory. -/
@[clause "06.17" 1]
theorem result_06_17_own_writer (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (i j : Fin N) :
    assembledDrift (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) (.inl (i,j)) =
    linkForcing (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) i j -
    linkDamping (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).state t) i j * mindRelation ((ownGlobal E ω).state t) i j := by
  exact Logic.own_writer (E := E) (ω := ω) (t := t) (i := i) (j := j)

/-- 06.17 clause 1; ORDER L04. For E, omega, bounded time t and i,j on the own-noise run,
linkDamping is nonnegative. Positivity of gain, 0<beta<1 and nonnegative
activities/presences are derived from E's admission and physical path. There is no added
damping-sign hypothesis and no claim that the forcing has one sign. -/
@[clause "06.17" 1]
theorem result_06_17_own_damping_nonnegative (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ))
    (i j : Fin N) :
    0 ≤ linkDamping (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).state t) i j := by
  exact Logic.own_damping_nonnegative (E := E) (ω := ω) (t := t) (i := i) (j := j)

/-- 06.17 clause 2; ORDER L04. For E, omega, bounded time t, content j and trace rate l, D4 on
the actual own-noise path equals its initial exponential plus the convolution of the actual
activity with that rate. The coefficient rate is the admitted mind's rate; activity,
relations, gain and value are not frozen. The physical increment equation supplies the
identity. -/
@[clause "06.17" 2]
theorem result_06_17_own_trace_convolution (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (j : Fin N) (l : Λ) :
    mindTrace ((ownGlobal E ω).state t) j l =
      Real.exp (-E.mind.rate l*t)*mindTrace ((ownGlobal E ω).state 0) j l +
        E.mind.rate l * ∫ s in (0:ℝ)..(t:ℝ), Real.exp (-E.mind.rate l*(t-s))*
          mindActivity ((ownGlobal E ω).state s) j := by
  exact Logic.own_trace_convolution (E := E) (ω := ω) (t := t) (j := j) (l := l)

/-- 06.17 clause 3; ORDER L04. For E, omega, bounded time t, content i and positive threshold
alpha (hα), the complete target is strictly above, or at least, alpha exactly when the
full-pool support margin is positive, or nonnegative. Pool positivity is derived from the
admitted transform and pool floor. This is a target test, not instantaneous awareness. -/
@[clause "06.17" 3]
theorem result_06_17_own_margin (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (α : ℝ)
    (i : Fin N) (hα : 0 < α) :
    (α < (ownGlobal E ω).target i t ↔
      0 < ownInputs E ω t i - ((ownGlobal E ω).data.activity.g + α) *
        pool (ownGlobal E ω).data.activity.σ (ownInputs E ω t)) ∧
    (α ≤ (ownGlobal E ω).target i t ↔
      0 ≤ ownInputs E ω t i - ((ownGlobal E ω).data.activity.g + α) *
        pool (ownGlobal E ω).data.activity.σ (ownInputs E ω t)) := by
  exact Logic.own_margin (E := E) (ω := ω) (t := t) (α := α) (i := i) (hα := hα)

/-- 06.17 clause 4; ORDER L04. For scalar support J, complete pool P, increments deltaJ and
deltaP and bar theta, hP and hP' require both pools nonzero. The exact finite margin change
is deltaJ-theta*deltaP, and the exact share change has numerator P*deltaJ-J*deltaP. These
are pointwise identities that retain the full pool; no temporal hold or independent noise
assumption is used. -/
@[clause "06.17" 4]
theorem result_06_17_margin_share_increment (J P ΔJ ΔP ϑ : ℝ) (hP : P ≠ 0) (hP' : P + ΔP ≠ 0) :
    ((J + ΔJ) - ϑ * (P + ΔP)) - (J - ϑ * P) = ΔJ - ϑ * ΔP ∧
    (J + ΔJ) / (P + ΔP) - J / P = (P * ΔJ - J * ΔP) / (P * (P + ΔP)) := by
  exact margin_share_increment (J := J) (P := P) (ΔJ := ΔJ) (ΔP := ΔP) (ϑ := ϑ) (hP := hP) (hP' :=
    hP')

omit [Fintype T] in
/-- 06.17 clause 5; ORDER L04. For own support z, full pool P, own increment dz, other support
increment other and bar theta, the new margin equals the old margin minus
theta*other-(1-theta)*dz. Its strict loss criterion is equivalent to that bill exceeding the
old margin. All five real quantities are parameters; no dynamical benefit or report is
inferred from this identity. -/
@[clause "06.17" 5]
theorem result_06_17_suppression_bill (z P dz other θ : ℝ) :
    (z+dz)-θ*(P+dz+other) = (z-θ*P) - (θ*other-(1-θ)*dz) ∧
    ((z+dz)-θ*(P+dz+other) < 0 ↔ z-θ*P < θ*other-(1-θ)*dz) := by
  exact Logic.suppression_bill (z := z) (P := P) (dz := dz) (other := other) (θ := θ)

omit [Fintype T] in
/-- 06.17 clause 5; ORDER L04. For z,P,dz, removed, added and theta, the post-change margin is
nonnegative exactly when the old deficit is paid by (1-theta)*dz+theta*(removed-added).
Removed and added refer to the complete other-content pool. This algebra requires no
probabilistic or frozen-writer hypothesis and supplies no unconstructed relief route. -/
@[clause "06.17" 5]
theorem result_06_17_relief_bill (z P dz removed added θ : ℝ) :
    0 ≤ (z+dz)-θ*(P+dz-removed+added) ↔
      -(z-θ*P) ≤ (1-θ)*dz+θ*(removed-added) := by
  exact Logic.relief_bill (z := z) (P := P) (dz := dz) (removed := removed) (added := added) (θ :=
    θ)

omit [Fintype T] in
/-- 06.17 clause 5; ORDER L04. For a negative old margin hm, nonnegative added load ha and
nonnegative bar hθ, adding that load with unchanged own support leaves the margin strictly
negative. z,P,added and theta are pointwise quantities. A different conclusion needs changed
support or removed load; this is not a theorem that load universally blocks responses. -/
@[clause "06.17" 5]
theorem result_06_17_added_load_no_relief {z P added θ : ℝ} (hm : z-θ*P < 0)
    (ha : 0 ≤ added) (hθ : 0 ≤ θ) : z-θ*(P+added) < 0 := by
  exact Logic.added_load_no_relief (z := z) (P := P) (added := added) (θ := θ) (hm := hm) (ha :=
    ha) (hθ := hθ)

/-- 06.17 clause 6; ORDER L04. E is an admitted own-noise experiment; i,omega and bounded time t
specify the read. hθ and hδ are nonnegative comparison target and driver allowance.
target_floor bounds the actual complete target through t and innovation_bound bounds its
actual activity driver about its start. The reflected activity is at least its exponential
relaxation comparison minus 2*delta. These are pathwise conditions, not a claim that the
noise event is certain. -/
@[clause "06.17" 6]
theorem result_06_17_own_activity_lower (E : StateExperiment Ω N n T Λ J) (i : Fin N) (ω : Ω)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (t : HorizonTime (E.horizon : ℝ))
    (target_floor : ∀ s : HorizonTime (E.horizon : ℝ), s ≤ t →
      θ ≤ actualTarget E.own.data.toPhysicalNoiseData i ω s)
    (innovation_bound : ∀ s, s ≤ t →
      |actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω s -
        actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω
          ⟨0, le_rfl, E.horizon.coe_nonneg⟩| ≤ δ) :
    Real.exp (-E.mind.activity.ν*t) * mindActivity (E.start.state ω).val i +
      θ*(1-Real.exp (-E.mind.activity.ν*t))-2*δ ≤
        actualScalarPath E.own.data.toPhysicalNoiseData E.horizon i ω t := by
  exact Logic.own_activity_lower (E := E) (i := i) (ω := ω) (θ := θ) (δ := δ) (hθ := hθ) (hδ :=
    hδ) (t := t) (target_floor := target_floor) (innovation_bound := innovation_bound)

/-- 06.17 clause 6; ORDER L04. For E,i,omega,t and nonnegative hθ,hδ, target_ceiling bounds the
complete moving target and innovation_bound bounds its own activity driver through t. Actual
reflected activity is at most max(initial activity,theta)+2*delta. All other state
coordinates and native events continue; this bound alone does not assert a strict
nonawareness margin. -/
@[clause "06.17" 6]
theorem result_06_17_own_activity_upper (E : StateExperiment Ω N n T Λ J) (i : Fin N) (ω : Ω)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (t : HorizonTime (E.horizon : ℝ))
    (target_ceiling : ∀ s : HorizonTime (E.horizon : ℝ), s ≤ t →
      actualTarget E.own.data.toPhysicalNoiseData i ω s ≤ θ)
    (innovation_bound : ∀ s, s ≤ t →
      |actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω s -
        actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω
          ⟨0, le_rfl, E.horizon.coe_nonneg⟩| ≤ δ) :
    actualScalarPath E.own.data.toPhysicalNoiseData E.horizon i ω t ≤
      max (mindActivity (E.start.state ω).val i) θ+2*δ := by
  exact Logic.own_activity_upper (E := E) (i := i) (ω := ω) (θ := θ) (δ := δ) (hθ := hθ) (hδ :=
    hδ) (t := t) (target_ceiling := target_ceiling) (innovation_bound := innovation_bound)

/-- 06.17 clause 7; ORDER L04. A admits EquationInstance I; u,q,s are its complete input, focus
and state. Vanishing assembled I/II/III/D4 drift is equivalent to activity equalling
full-pool target, traces equalling activity, every structural bracket vanishing, and every
present value response to delivery-minus-forecast vanishing. Gain and rates are positive by
A. This is a balance characterization, not equilibrium existence or noisy convergence. -/
@[clause "06.17" 7]
theorem result_06_17_drift_zero_iff {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
        ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0) := by
  exact drift_zero_iff (I := I) (A := A) (u := u) (q := q) (s := s)

omit [Fintype T] [Fintype Λ] in
/-- 06.17 clause 8; ORDER L04. For complete drift data d, input u, focus q, state s and receiver
i, hβ0,hβ1 give 0<beta<1, hx gives positive receiver activity, and hL gives nonnegative
total presence load. The whole relation row balances exactly at the displayed
presence-proportional formula. Both prediction and binding writers are included; no
convergence or persistence is asserted. -/
@[clause "06.17" 8]
theorem result_06_17_active_row_balance (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hβ0 : 0 < d.β) (hβ1 : d.β < 1)
    (hx : 0 < mindActivity s i) (hL : 0 ≤ presenceLoad d s) :
    (∀ j, structuralBracket d u q s i j = 0) ↔
      ∀ j, mindRelation s i j = ((1 - d.β) * d.drive (u i) (q i) (mindValue s i) +
        d.β * mindActivity s i) / (d.β * mindActivity s i + (1 - d.β) * presenceLoad d s) *
          d.presence (mindTrace s j) := by
  exact active_row_balance (d := d) (u := u) (q := q) (s := s) (i := i) (hβ0 := hβ0) (hβ1 := hβ1)
    (hx := hx) (hL := hL)

omit [Fintype T] [Fintype Λ] in
/-- 06.17 clause 8; ORDER L04. For d,u,q,s,i, hβ1 states beta<1 and hx states zero receiver
activity. The complete relation row balances exactly when every predictor presence vanishes
or the complete prediction equals its drive. This is the inactive branch of the balance
equation; zero activity is not a claim of zero trace, innovation or value update. -/
@[clause "06.17" 8]
theorem result_06_17_inactive_row_balance (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hβ1 : d.β < 1) (hx : mindActivity s i = 0) :
    (∀ j, structuralBracket d u q s i j = 0) ↔
      (∀ j, d.presence (mindTrace s j) = 0) ∨
        ∑ l, mindRelation s i l * mindActivity s l = d.drive (u i) (q i) (mindValue s i) := by
  exact inactive_row_balance (d := d) (u := u) (q := q) (s := s) (i := i) (hβ1 := hβ1) (hx := hx)

/-- 06.17 entry calculation; ORDER L04. The six rational quantities in LG1.18 have the stated
strict order around 3/10, 7/30 and 9/40. There are no hypotheses; Lean checks the
arithmetic. Native acquisition of those links and the random-deadline probabilities
1,2/3,1/3,0 are still missing, so clause 11 is not closed by this calculation. -/
@[clause "06.17"]
theorem result_06_17_four_inference_numbers :
    (1850:ℝ)/5929 > 3/10 ∧ (3:ℝ)/10 > 17/70 ∧
    (17:ℝ)/70 > 5/21 ∧ (5:ℝ)/21 > 7/30 ∧
    (7:ℝ)/30 > 9/40 ∧ (9:ℝ)/40 > 9320/43197 := by
  exact Logic.four_inference_numbers

/-- 06.17 clause 13; ORDER L04. For a declared equivalence relation r on content type C, taking
the union of represented groups is extensive, monotone and idempotent on sets. The
equivalence data are the hypothesis; no acquired neural group or equality between this
operator and a native read is assumed proved. The missing physical construction is clause
12. -/
@[clause "06.17" 13]
theorem result_06_17_group_closure_properties (r : Setoid C) :
    (∀ S : Set C, S ⊆ groupClosure r S) ∧
    Monotone (groupClosure r) ∧
    (∀ S, groupClosure r (groupClosure r S) = groupClosure r S) := by
  exact Logic.group_closure_properties (r := r)

/-- 06.17 clause 13; ORDER L04. For a declared group equivalence r and battery cap m, the group
relation on words satisfies weakening, adjacent contraction, exchange, matched-prefix cut,
cautious monotonicity and reflexivity. This is the algebra of the proposed classical
comparison. Its native acquisition and probability clearance belong to clause 12. -/
@[clause "06.17" 13]
theorem result_06_17_group_rules (r : Setoid C) (m : ℕ) :
    Weakening m (groupRelation r) ∧ Contraction m (groupRelation r) ∧
    Exchange m (groupRelation r) ∧ Cut m (groupRelation r) ∧
    Cautious m (groupRelation r) ∧ Reflexive m (groupRelation r) := by
  exact Logic.group_rules (r := r) (m := m)

/-- 06.17 clause 14; ORDER L04. C supplies a complete StateLearning reference and control; hC is
containment and hu is zero input discrepancy. On its good event, almost surely under its
ground, every bounded-time reference activity above alpha+error gives actual own-noise
awareness, and below alpha-error gives nonawareness. C.reference and C.control are named
supplies because LG1.13's coefficient-to-reference construction is not instantiated. Native
path agreement is derived, not supplied. -/
@[clause "06.17" 14 if C.reference C.control]
theorem result_06_17_own_terminal_transfer (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu = 0) :
    ∀ᵐ ω ∂C.run.data.μ, ω ∈ C.run.good →
      ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ i : Fin N, ∀ α : ℝ,
      (α + C.run.control.error ≤ C.run.refCoordinate ω (.inr (.inl i)) t →
        α ≤ mindActivity ((ownGlobal C.experiment ω).state t) i) ∧
      (C.run.refCoordinate ω (.inr (.inl i)) t < α - C.run.control.error →
        mindActivity ((ownGlobal C.experiment ω).state t) i < α) := by
  exact Logic.own_terminal_transfer (C := C) (hC := hC) (hu := hu)

/-- 06.18 clause 1; ORDER L04. E assigns an admitted own-noise physical experiment to each word;
H assigns a read inside that experiment's horizon, alpha is its awareness threshold and m
the word-length cap. The weakening test holds exactly when there is no forbidden pattern: an
old majority conclusion disappears after appending one premise. Probabilities are actual
terminal awareness laws, with equality at alpha included and a probability tie at one half
OFF. No acquisition or common preparation is inferred from this logical equivalence. -/
@[clause "06.18" 1]
theorem result_06_18_weakening_test (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (m : ℕ) :
    Weakening m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j i, w.length+1 ≤ m ∧ 1/2 < verdictProbability E H α w i ∧
        verdictProbability E H α (w++[j]) i ≤ 1/2 := by
  exact Logic.weakening_test (E := E) (H := H) (α := α) (m := m)

/-- 06.18 clause 2; ORDER L04. E assigns an admitted own-noise physical experiment to each word;
H assigns a read inside that experiment's horizon, alpha is its awareness threshold and m
the word-length cap. The adjacent contraction test holds exactly when there is no forbidden
pattern: one versus two appended copies disagree. Probabilities are actual terminal
awareness laws, with equality at alpha included and a probability tie at one half OFF. No
acquisition or common preparation is inferred from this logical equivalence. -/
@[clause "06.18" 2]
theorem result_06_18_contraction_test (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (m : ℕ) :
    Contraction m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j i, w.length+2 ≤ m ∧
        ¬ (1/2 < verdictProbability E H α (w++[j]) i ↔
          1/2 < verdictProbability E H α (w++[j,j]) i) := by
  exact Logic.contraction_test (E := E) (H := H) (α := α) (m := m)

/-- 06.18 clause 3; ORDER L04. E assigns an admitted own-noise physical experiment to each word;
H assigns a read inside that experiment's horizon, alpha is its awareness threshold and m
the word-length cap. The exchange test holds exactly when there is no forbidden pattern:
permutations of one word disagree. Probabilities are actual terminal awareness laws, with
equality at alpha included and a probability tie at one half OFF. No acquisition or common
preparation is inferred from this logical equivalence. -/
@[clause "06.18" 3]
theorem result_06_18_exchange_test (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (m : ℕ) :
    Exchange m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w v i, w.length ≤ m ∧ w.Perm v ∧
        ¬ (1/2 < verdictProbability E H α w i ↔ 1/2 < verdictProbability E H α v i) := by
  exact Logic.exchange_test (E := E) (H := H) (α := α) (m := m)

/-- 06.18 clause 4; ORDER L04. E assigns an admitted own-noise physical experiment to each word;
H assigns a read inside that experiment's horizon, alpha is its awareness threshold and m
the word-length cap. The matched-prefix cut test holds exactly when there is no forbidden
pattern: the inserted conclusion and the extended-word conclusion hold while the original
conclusion fails. Probabilities are actual terminal awareness laws, with equality at alpha
included and a probability tie at one half OFF. No acquisition or common preparation is
inferred from this logical equivalence. -/
@[clause "06.18" 4]
theorem result_06_18_cut_test (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (m : ℕ) :
    Cut m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j i, w.length+1 ≤ m ∧ 1/2 < verdictProbability E H α w j ∧
        1/2 < verdictProbability E H α (w++[j]) i ∧ verdictProbability E H α w i ≤ 1/2 := by
  exact Logic.cut_test (E := E) (H := H) (α := α) (m := m)

/-- 06.18 clause 5; ORDER L04. E assigns an admitted own-noise physical experiment to each word;
H assigns a read inside that experiment's horizon, alpha is its awareness threshold and m
the word-length cap. The cautious monotonicity test holds exactly when there is no forbidden
pattern: appending an already concluded premise removes an old conclusion. Probabilities are
actual terminal awareness laws, with equality at alpha included and a probability tie at one
half OFF. No acquisition or common preparation is inferred from this logical equivalence. -/
@[clause "06.18" 5]
theorem result_06_18_cautious_test (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (m : ℕ) :
    Cautious m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j i, w.length+1 ≤ m ∧ 1/2 < verdictProbability E H α w j ∧
        1/2 < verdictProbability E H α w i ∧ verdictProbability E H α (w++[j]) i ≤ 1/2 := by
  exact Logic.cautious_test (E := E) (H := H) (α := α) (m := m)

/-- 06.18 clause 6; ORDER L04. E assigns an admitted own-noise physical experiment to each word;
H assigns a read inside that experiment's horizon, alpha is its awareness threshold and m
the word-length cap. The reflexivity test holds exactly when there is no forbidden pattern:
a presented item is not a majority conclusion. Probabilities are actual terminal awareness
laws, with equality at alpha included and a probability tie at one half OFF. No acquisition
or common preparation is inferred from this logical equivalence. -/
@[clause "06.18" 6]
theorem result_06_18_reflexive_test (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (m : ℕ) :
    Reflexive m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j, w.length ≤ m ∧ j ∈ w ∧ verdictProbability E H α w j ≤ 1/2 := by
  exact Logic.reflexive_test (E := E) (H := H) (α := α) (m := m)

/-- 06.18 clause 7; ORDER L04. E assigns an admitted own-noise physical experiment to each word;
H assigns a read inside that experiment's horizon, alpha is its awareness threshold and m
the word-length cap. entails is the additional semantic annotation. The semantic closure
test holds exactly when there is no forbidden pattern: an entailment from a set of majority
conclusions fails. Probabilities are actual terminal awareness laws, with equality at alpha
included and a probability tie at one half OFF. No acquisition or common preparation is
inferred from this logical equivalence. -/
@[clause "06.18" 7]
theorem result_06_18_semantic_test (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (m : ℕ) (entails : Set (Fin N) → Fin N → Prop) :
    SemanticClosure m (Majority (verdictProbability E H α)) entails ↔
      ¬ ∃ w S i, w.length ≤ m ∧ (∀ j ∈ S, 1/2 < verdictProbability E H α w j) ∧
        entails S i ∧ verdictProbability E H α w i ≤ 1/2 := by
  exact Logic.semantic_test (E := E) (H := H) (α := α) (m := m) (entails := entails)

/-- 06.18 clause 8; ORDER L04. E assigns an admitted own-noise physical experiment to each word;
H assigns a read inside that experiment's horizon, alpha is its awareness threshold and m
the word-length cap. equiv is the additional annotation on word/conclusion pairs. The
description invariance test holds exactly when there is no forbidden pattern: declared
equivalent descriptions have different majority verdicts. Probabilities are actual terminal
awareness laws, with equality at alpha included and a probability tie at one half OFF. No
acquisition or common preparation is inferred from this logical equivalence. -/
@[clause "06.18" 8]
theorem result_06_18_description_test (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (m : ℕ)
    (equiv : (List (Fin N) × Fin N) → (List (Fin N) × Fin N) → Prop) :
    DescriptionInvariant m (Majority (verdictProbability E H α)) equiv ↔
      ¬ ∃ w v i j, w.length ≤ m ∧ v.length ≤ m ∧ equiv (w,i) (v,j) ∧
        ¬ (1/2 < verdictProbability E H α w i ↔ 1/2 < verdictProbability E H α v j) := by
  exact Logic.description_test (E := E) (H := H) (α := α) (m := m) (equiv := equiv)

/-- 06.18 clause 9; ORDER L04. For battery cap m and word relation R, hW assumes weakening.
Cautious monotonicity follows because its old conclusion is retained on every appended
premise. This implication applies to any relation, including the native majority relation;
it does not assert weakening of every mind. -/
@[clause "06.18" 9]
theorem result_06_18_weakening_cautious {m : ℕ} {R : List C → C → Prop} (hW : Weakening m R) :
    Cautious m R := by
  exact Logic.weakening_cautious (m := m) (R := R) (hW := hW)

/-- 06.18 clause 9; ORDER L04. For m and R, cautious monotonicity together with the
matched-prefix cut is equivalent to equality of all conclusions after appending any already
concluded premise, within the same length budget. No connective interpretation,
resource-calculus cut or physical closure construction is supplied. -/
@[clause "06.18" 9]
theorem result_06_18_cautious_cut_iff (m : ℕ) (R : List C → C → Prop) :
    Cautious m R ∧ Cut m R ↔
      ∀ w j, w.length + 1 ≤ m → R w j → ∀ i, (R (w ++ [j]) i ↔ R w i) := by
  exact Logic.cautious_cut_iff (m := m) (R := R)

/-- 06.18 clause 9; ORDER L04. For m,R with hW weakening, hT the tested matched-prefix cut and
hR reflexivity, adjacent contraction follows. Every word used obeys the contraction length
cap. The cut is the chapter's specific test; a four-bit signature alone does not identify a
complete calculus. -/
@[clause "06.18" 9]
theorem result_06_18_weakening_cut_reflexive_contraction {m : ℕ} {R : List C → C → Prop}
    (hW : Weakening m R) (hT : Cut m R) (hR : Reflexive m R) : Contraction m R := by
  exact Logic.weakening_cut_reflexive_contraction (m := m) (R := R) (hW := hW) (hT := hT) (hR :=
    hR)

/-- 06.18 clause 10; ORDER L04. For E,omega,bounded t,i and hα>0, the actual complete target
clears alpha exactly when own support exceeds (gain threshold plus alpha) times the complete
pool; strict and non-strict forms are proved. The activity threshold parameter of Equation I
is used, not the surprise gain. Pool positivity comes from admission; no writer is held. -/
@[clause "06.18" 10]
theorem result_06_18_own_margin (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (α : ℝ)
    (i : Fin N) (hα : 0 < α) :
    (α < (ownGlobal E ω).target i t ↔
      0 < ownInputs E ω t i - ((ownGlobal E ω).data.activity.g + α) *
        pool (ownGlobal E ω).data.activity.σ (ownInputs E ω t)) ∧
    (α ≤ (ownGlobal E ω).target i t ↔
      0 ≤ ownInputs E ω t i - ((ownGlobal E ω).data.activity.g + α) *
        pool (ownGlobal E ω).data.activity.σ (ownInputs E ω t)) := by
  exact Logic.own_margin (E := E) (ω := ω) (t := t) (α := α) (i := i) (hα := hα)

/-- 06.18 clause 12; ORDER L04. C.reference and C.control are supplied full moving
reference/control data. hC supplies containment, hu zero input error, i and alpha the
terminal read, and small requires computed failure below one half. Uniform reference margins
beyond the computed state error imply the corresponding strict majority ON/OFF laws on the
actual own-noise run. Constructing these certificates for the seven acquired regimes remains
outside this statement. -/
@[clause "06.18" 12 if C.reference C.control]
theorem result_06_18_terminal_majority (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu = 0) (i : Fin N) (α : ℝ)
    (small : C.run.control.failure < 1/2) :
    ((∀ ω ∈ C.run.good, α+C.run.control.error ≤
        C.run.refCoordinate ω (.inr (.inl i)) C.horizon) →
      1/2 < C.run.data.μ.real (terminalAwareness C i α)) ∧
    ((∀ ω ∈ C.run.good, C.run.refCoordinate ω (.inr (.inl i)) C.horizon <
        α-C.run.control.error) →
      C.run.data.μ.real (terminalAwareness C i α) < 1/2) := by
  exact Logic.terminal_majority (C := C) (hC := hC) (hu := hu) (i := i) (α := α) (small := small)

/-- 06.18 clause 16; ORDER L04. For support z, base pool P, added load d, gate g and positive
awareness alpha (hα), hP gives a positive resulting pool and hθ a positive g+alpha. The
held-support comparison target stays at least alpha exactly when added load does not exceed
z/(g+alpha)-P. This conditional budget neither freezes the general mind nor guarantees
recovery after learned support changes. -/
@[clause "06.18" 16]
theorem result_06_18_no_loss_budget {z P d g α : ℝ} (hP : 0 < P+d) (hα : 0 < α)
    (hθ : 0 < g+α) :
    α ≤ max (z/(P+d)-g) 0 ↔ d ≤ z/(g+α)-P := by
  exact Logic.no_loss_budget (z := z) (P := P) (d := d) (g := g) (α := α) (hP := hP) (hα := hα)
    (hθ := hθ)

/-- 06.18 clause 16; ORDER L04. For k copies each adding q>0 (hq), hP is positivity of the
resulting pool, hα and hθ the positive awareness and total bar, and slack is a nonnegative
initial support budget. The held-support target remains at least alpha exactly for k at most
the natural-number floor of slack/q. k is a count, not an acquired relation; all dynamic
departures still need margins. -/
@[clause "06.18" 16]
theorem result_06_18_no_loss_count {z P g α q : ℝ} (k : ℕ) (hP : 0 < P+k*q)
    (hα : 0 < α) (hθ : 0 < g+α) (hq : 0 < q) (slack : 0 ≤ z/(g+α)-P) :
    α ≤ max (z/(P+k*q)-g) 0 ↔ k ≤ Nat.floor ((z/(g+α)-P)/q) := by
  exact Logic.no_loss_count (z := z) (P := P) (g := g) (α := α) (q := q) (k := k) (hP := hP) (hα
    := hα) (hθ := hθ) (hq := hq) (slack := slack)

/-- 06.18 clause 17; ORDER L04. For the stated held rational support curve with parameters
G,d,sigma and dose r, hσ,h0,h1 require its denominators nonzero. The difference between
successive doses is exactly G*d*(1-d^2*r*(r+1)) over the displayed common denominator. This
proves the conditional repetition formula, not invariance of the learned curve while other
parts move. -/
@[clause "06.18" 17]
theorem result_06_18_repetition_difference (G d σ r : ℝ) (hσ : σ ≠ 0)
    (h0 : 1+d*r ≠ 0) (h1 : 1+d*(r+1) ≠ 0) :
    G*d*(r+1)/(σ*(1+d*(r+1))^2)-G*d*r/(σ*(1+d*r)^2) =
      G*d*(1-d^2*r*(r+1))/(σ*(1+d*r)^2*(1+d*(r+1))^2) := by
  exact Logic.repetition_difference (G := G) (d := d) (σ := σ) (r := r) (hσ := hσ) (h0 := h0) (h1
    := h1)

/-- 06.18 clause 18; ORDER L04. For an exponentially relaxing extra load D*exp(-chi*t), hD,hs,hχ
require positive initial load, remaining slack and decay rate. Falling within the slack is
equivalent to t at least log(D/slack)/chi. These are fixed parameters of the named
comparison, not a universal recovery law for the learning mind. -/
@[clause "06.18" 18]
theorem result_06_18_recovery_clock {D slack χ t : ℝ} (hD : 0 < D) (hs : 0 < slack) (hχ : 0 < χ) :
    D*Real.exp (-χ*t) ≤ slack ↔ Real.log (D/slack)/χ ≤ t := by
  exact Logic.recovery_clock (D := D) (slack := slack) (χ := χ) (t := t) (hD := hD) (hs := hs) (hχ
    := hχ)

/-- 06.18 clause 18; ORDER L04. With hD positive extra load and hs nonpositive remaining slack,
no finite t and real chi put D*exp(-chi*t) within that slack. This is the held-load
comparison's nonrecovery boundary. It does not identify the actual mind's support or clock
without the declared comparison conditions. -/
@[clause "06.18" 18]
theorem result_06_18_no_positive_slack {D slack χ t : ℝ} (hD : 0 < D) (hs : slack ≤ 0) :
    ¬ D*Real.exp (-χ*t) ≤ slack := by
  exact Logic.no_positive_slack (D := D) (slack := slack) (χ := χ) (t := t) (hD := hD) (hs := hs)

omit [Fintype T] in
/-- 06.19 clause 1; ORDER L04. For z,P,dz,other and theta at the full-pool read, the exact
added-premise bill is theta*other-(1-theta)*dz. A strictly negative new margin is equivalent
to that bill exceeding the original margin. All other recruited contents contribute to
other. This support identity alone does not produce a completed uncertainty report. -/
@[clause "06.19" 1]
theorem result_06_19_suppression_bill (z P dz other θ : ℝ) :
    (z+dz)-θ*(P+dz+other) = (z-θ*P) - (θ*other-(1-θ)*dz) ∧
    ((z+dz)-θ*(P+dz+other) < 0 ↔ z-θ*P < θ*other-(1-θ)*dz) := by
  exact Logic.suppression_bill (z := z) (P := P) (dz := dz) (other := other) (θ := θ)

/-- 06.19 clause 2; ORDER L04. simple and added are complete StateLearning experiments; hs,ha
are containment and hus,hua zero input discrepancies. yes and other are distinct report
labels (hne). cs and ca are full first-response reference score certificates. Their native
first-yes probabilities differ by at least 1 minus both computed failures; event transfer
uses the mind's own noise. The source-specific construction of references, controls and
score margins is still supplied, explicitly listed in the tag. Noncompletion is charged to
failure. -/
@[clause "06.19" 2 if simple.reference simple.control added.reference added.control cs ca]
theorem result_06_19_response_difference (simple added : StateLearning Ω N n T Λ J)
    (hs : simple.Contained) (ha : added.Contained)
    (hus : simple.control.εu = 0) (hua : added.control.εu = 0)
    (yes other : Fin N) (hne : yes ≠ other)
    (cs : FirstCertificate simple yes) (ca : FirstCertificate added other) :
    1-simple.run.control.failure-added.run.control.failure ≤
      simple.run.data.μ.real (ownFirst simple yes)-added.run.data.μ.real (ownFirst added yes) := by
  exact Logic.response_difference (simple := simple) (added := added) (hs := hs) (ha := ha) (hus
    := hus) (hua := hua) (yes := yes) (other := other) (hne := hne) (cs := cs) (ca := ca)

/-- 06.19 clause 3; ORDER L04. mu is a probability measure; hAd,hAp,hBd,hBp make the actual and
reference affirmative events measurable. Their actual probability difference differs from
the reference gains-minus-losses mass by at most both disagreement masses. Choose Ap as the
simple arm and Ad as the added arm for GI2.4. Native disagreement bounds are a separate
certificate obligation; no independence is required. -/
@[clause "06.19" 3]
theorem result_06_19_population_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Ad Ap Bd Bp : Set Ω} (hAd : MeasurableSet Ad)
    (hAp : MeasurableSet Ap) (hBd : MeasurableSet Bd) (hBp : MeasurableSet Bp) :
    |μ.real Ap - μ.real Ad - (μ.real (Bp \ Bd) - μ.real (Bd \ Bp))| ≤
      μ.real (symmDiff Ap Bp) + μ.real (symmDiff Ad Bd) := by
  exact population_identity (Ω := Ω) (μ := μ) (Ad := Ad) (Ap := Ap) (Bd := Bd) (Bp := Bp) (hAd :=
    hAd) (hAp := hAp) (hBd := hBd) (hBp := hBp)

/-- 06.19 clause 4; ORDER L04. x and score are comparison paths. held_target is the
constant-target activity ODE and held_offset fixes score=x+o; hν>0, hx below the remaining
bar and hb target above that bar give the finite case. The displayed logarithmic arrival
reaches omega and every earlier score is below it. These named holds do not describe the
actual noisy path as a mean. -/
@[clause "06.19" 4]
theorem result_06_19_held_score_arrival {ν Tg o ω : ℝ} (x score : ℝ → ℝ)
    (held_target : ReferenceEquation ν Tg x)
    (held_offset : ∀ t, score t = x t+o)
    (hν : 0 < ν) (hx : x 0 < ω-o) (hb : ω-o < Tg) :
    score (arrival ν Tg (x 0) (ω-o)) = ω ∧
      ∀ t, t < arrival ν Tg (x 0) (ω-o) → score t < ω := by
  exact Logic.held_score_arrival (ν := ν) (Tg := Tg) (o := o) (ω := ω) (x := x) (score := score)
    (held_target := held_target) (held_offset := held_offset) (hν := hν) (hx := hx) (hb := hb)

/-- 06.19 clause 4; ORDER L04. No hypotheses: rational arithmetic gives simple margin 3/20, bill
1/5, added margin -1/20, the simple affirmative clock log(7/3), and the uncertainty clock
log(3), at rate one. The added affirmative target 7/100 is below bar 2/25. These
held-comparison numbers are not a compatible native worked case. -/
@[clause "06.19" 4]
theorem result_06_19_suppression_numbers :
    (2/5:ℝ)-(1/10)*(5/2) = 3/20 ∧
    (1/10:ℝ)*(3/5+37/20)-(9/10)*(1/20) = 1/5 ∧
    (2/5+1/20:ℝ)-(1/10)*5 = -1/20 ∧
    arrival 1 (7/50) 0 (2/25) = Real.log (7/3) ∧
    arrival 1 (3/25) 0 (2/25) = Real.log 3 ∧
    (7/100:ℝ) < 2/25 := by
  exact Logic.suppression_numbers

/-- 06.20 clause 1; ORDER L04. J is affirmative support, H all other support including the pool
floor, deltaJ the added affirmative support, deltaH its full other-content price, and g the
activity gate. h0,h1 make both complete pools nonzero. The unclipped share/target difference
has numerator H*deltaJ-J*deltaH. Its sign is conditional; clipping and overt-report
completion remain separate. -/
@[clause "06.20" 1]
theorem result_06_20_help_harm_difference (J H ΔJ ΔH g : ℝ)
    (h0 : J + H ≠ 0) (h1 : J + H + ΔJ + ΔH ≠ 0) :
    ((J + ΔJ) / (J + H + ΔJ + ΔH) - g) - (J / (J + H) - g) =
      (H * ΔJ - J * ΔH) / ((J + H) * (J + H + ΔJ + ΔH)) := by
  exact help_harm_difference (J := J) (H := H) (ΔJ := ΔJ) (ΔH := ΔH) (g := g) (h0 := h0) (h1 :=
    h1)

/-- 06.20 clause 2; ORDER L04. Z,N,R,sigma,chi,Q,theta are held affirmative support, rejection
support, other load, floor, retrieved support, extra load and action bar. hθ1 gives theta<1
and hP a positive full pool. Beating rejection and clearing the action target is equivalent
to Z exceeding the maximum of both exact cutoffs. This is a held-read comparison, not an
assumed physical validity label. -/
@[clause "06.20" 2]
theorem result_06_20_belief_cutoff {Z N R σ χ Q θ : ℝ} (hθ1 : θ < 1)
    (hP : 0 < σ+Z+χ+N+R+Q) :
    (N < Z+χ ∧ θ < (Z+χ)/(σ+Z+χ+N+R+Q)) ↔
    max (N-χ) (θ*(σ+N+R+Q)/(1-θ)-χ) < Z := by
  exact Logic.belief_cutoff (Z := Z) (N := N) (R := R) (σ := σ) (χ := χ) (Q := Q) (θ := θ) (hθ1 :=
    hθ1) (hP := hP)

/-- 06.20 clause 2; ORDER L04. hν,hb,hP give positive relaxation rate, common remaining action
bar and complete pool. hY,hN make both constant targets clear that bar. From equal zero
activity starts and a common affine read, the affirmative arrival precedes rejection exactly
when its raw support is larger. Gain g and supports zY,zN are fixed comparison parameters;
no noisy waiting-time mean is asserted. -/
@[clause "06.20" 2]
theorem result_06_20_equal_start_race {ν g b P zY zN : ℝ} (hν : 0 < ν) (hb : 0 < b)
    (hP : 0 < P) (hY : b < zY/P-g) (hN : b < zN/P-g) :
    arrival ν (zY/P-g) 0 b < arrival ν (zN/P-g) 0 b ↔ zN < zY := by
  exact Logic.equal_start_race (ν := ν) (g := g) (b := b) (P := P) (zY := zY) (zN := zN) (hν :=
    hν) (hb := hb) (hP := hP) (hY := hY) (hN := hN)

/-- 06.20 clause 3; ORDER L04. mu is the preparation measure, Z its real support, hlu makes
[l,u] nondegenerate, and uniform states precisely that Z is uniform on that interval. For
cutoff K, the strict acceptance mass is max(0,min(1,(u-K)/(u-l))). This is the specified
preparation corner. The theorem does not silently transfer its fractions to a moving noisy
population. -/
@[clause "06.20" 3]
theorem result_06_20_uniform_acceptance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) {l u : ℝ} (hlu : l < u)
    (uniform : MeasureTheory.pdf.IsUniform Z (Icc l u) μ) (K : ℝ) :
    μ.real {ω | K < Z ω} = acceptedFraction l u K := by
  exact Logic.uniform_acceptance (Ω := Ω) (μ := μ) (Z := Z) (l := l) (u := u) (hlu := hlu)
    (uniform := uniform) (K := K)

/-- 06.20 clause 3; ORDER L04. No hypotheses: the source's sigma=1, rejection=1/2, other
load=7/10, retrieved support=2/5 and extra load=1/10 give cutoffs 1/2 and 1/10. The two
uniform intervals give acceptance pairs (1/4,1) and (5/8,1). These are exact scalar-corner
computations, with no empirical calibration or native compatible case claimed. -/
@[clause "06.20" 3]
theorem result_06_20_belief_numbers :
    max ((1:ℝ)/2) (((1:ℝ)/10)*(1+1/2+7/10)/(1-1/10)) = 1/2 ∧
    max ((1:ℝ)/2-2/5) (((1:ℝ)/10)*(1+1/2+7/10+1/10)/(1-1/10)-2/5) = 1/10 ∧
    acceptedFraction (1/5) (3/5) (1/2) = 1/4 ∧
    acceptedFraction (1/5) (3/5) (1/10) = 1 ∧
    acceptedFraction (7/20) (3/4) (1/2) = 5/8 ∧
    acceptedFraction (7/20) (3/4) (1/10) = 1 := by
  exact Logic.belief_numbers

/-- 06.20 clause 4; ORDER L04. On any validity class's probability measure mu, hAd,hAp,hBd,hBp
make the two actual affirmative events and two reference affirmative events measurable. The
actual increase differs from reference gains minus losses by at most the two disagreement
masses. Applied separately within each class, this is GI3.4's probability algebra; it
supplies no native error bound or prevalence assumption. -/
@[clause "06.20" 4]
theorem result_06_20_population_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Ad Ap Bd Bp : Set Ω} (hAd : MeasurableSet Ad)
    (hAp : MeasurableSet Ap) (hBd : MeasurableSet Bd) (hBp : MeasurableSet Bp) :
    |μ.real Ap - μ.real Ad - (μ.real (Bp \ Bd) - μ.real (Bd \ Bp))| ≤
      μ.real (symmDiff Ap Bp) + μ.real (symmDiff Ad Bd) := by
  exact population_identity (Ω := Ω) (μ := μ) (Ad := Ad) (Ap := Ap) (Bd := Bd) (Bp := Bp) (hAd :=
    hAd) (hAp := hAp) (hBd := hBd) (hBp := hBp)

/-- 06.20 clause 5; ORDER L04. simple and added are complete StateLearning experiments; hs,ha
are containment and hus,hua zero input discrepancies. yes and other are distinct report
labels (hne). cs and ca are full first-response reference score certificates. Their native
first-yes probabilities differ by at least 1 minus both computed failures; event transfer
uses the mind's own noise. The source-specific construction of references, controls and
score margins is still supplied, explicitly listed in the tag. Noncompletion is charged to
failure. Here simple denotes the believable arm and added its matched control. The general
mixed-population case additionally requires the classwise disagreement bounds of clause 4. -/
@[clause "06.20" 5 if simple.reference simple.control added.reference added.control cs ca]
theorem result_06_20_response_difference (simple added : StateLearning Ω N n T Λ J)
    (hs : simple.Contained) (ha : added.Contained)
    (hus : simple.control.εu = 0) (hua : added.control.εu = 0)
    (yes other : Fin N) (hne : yes ≠ other)
    (cs : FirstCertificate simple yes) (ca : FirstCertificate added other) :
    1-simple.run.control.failure-added.run.control.failure ≤
      simple.run.data.μ.real (ownFirst simple yes)-added.run.data.μ.real (ownFirst added yes) := by
  exact Logic.response_difference (simple := simple) (added := added) (hs := hs) (ha := ha) (hus
    := hus) (hua := hua) (yes := yes) (other := other) (hne := hne) (cs := cs) (ca := ca)

/-- 06.21 clause 1; ORDER L04. For E,omega,bounded t,i and positive alpha (hα), the full
support-minus-pool budget gives the exact strict and non-strict target test on the actual
own-noise path. Every token and report content contributes to the pool. This characterizes
instantaneous support, not selection of a mentioned or falsifying card. -/
@[clause "06.21" 1]
theorem result_06_21_own_margin (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (α : ℝ)
    (i : Fin N) (hα : 0 < α) :
    (α < (ownGlobal E ω).target i t ↔
      0 < ownInputs E ω t i - ((ownGlobal E ω).data.activity.g + α) *
        pool (ownGlobal E ω).data.activity.σ (ownInputs E ω t)) ∧
    (α ≤ (ownGlobal E ω).target i t ↔
      0 ≤ ownInputs E ω t i - ((ownGlobal E ω).data.activity.g + α) *
        pool (ownGlobal E ω).data.activity.σ (ownInputs E ω t)) := by
  exact Logic.own_margin (E := E) (ω := ω) (t := t) (α := α) (i := i) (hα := hα)

/-- 06.21 clause 1; ORDER L04. E,omega,t,i,j specify the actual own-noise link. Both Equation II
writers give F-KW using the complete prediction, current traces, gain, value-dependent drive
and actual focus/input. This is the recruitment coefficient underlying the card task. No
learned token-to-report mapping is constructed or inferred from the English task. -/
@[clause "06.21" 1]
theorem result_06_21_own_writer (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (i j : Fin N) :
    assembledDrift (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) (.inl (i,j)) =
    linkForcing (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) i j -
    linkDamping (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).state t) i j * mindRelation ((ownGlobal E ω).state t) i j := by
  exact Logic.own_writer (E := E) (ω := ω) (t := t) (i := i) (j := j)

/-- 06.21 clause 2; ORDER L04. C is a full StateLearning experiment; hC gives containment and hu
zero input discrepancy. K,labels,L,U specify every report slot and window, including
completion. margins supplies each full score-window certificate; initial places the first
release after its phase and next bounds each subsequent release from the preceding actual
action plus refractory pause. Native history agreement is derived from own_eq_run.
Probability of the entire own-noise record is at least 1-computed failure.
C.reference,C.control,margins are supplied: the source's pending-act envelopes and
coefficient construction are not replaced by an unmarked assumption. -/
@[clause "06.21" 2 if C.reference C.control margins]
theorem result_06_21_own_complete_record (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu = 0)
    (K : ℕ) (labels : ℕ → Fin N) (L U : ℕ → ℝ)
    (margins : ∀ k, k < K → ∀ ω ∈ C.run.good,
      LearningWindowMargins C.run ω (labels k) (L k) (U k))
    (initial : ∀ h : 0 < K, ∀ ω (hω : ω ∈ C.run.good), (margins 0 h ω hω).phase ≤ 0)
    (next : ∀ k (hk : k+1 < K) ω (hω : ω ∈ C.run.good),
      (margins (k+1) hk ω hω).phase ≤ L k+C.run.data.pause false ∧
      U k+C.run.data.pause false ≤ U (k+1)) :
    1-C.run.control.failure ≤ C.run.data.μ.real (ownRecordEvent C K labels L U) := by
  exact Logic.own_complete_record (C := C) (hC := hC) (hu := hu) (K := K) (labels := labels) (L :=
    L) (U := U) (margins := margins) (initial := initial) (next := next)

/-- 06.21 clause 3; ORDER L04. C,hC,hu,K,labels,L,U,margins,initial,next are the
complete-reference certificate and release conditions of clause 2. done and card identify
completion and the omitted card; hK makes the record nonempty, last_done makes its last slot
completion, and no_card excludes that card from every slot. Its probability of selection
before first completion is at most computed failure. Both its complement and the specified
completed prefix have probability at least 1-failure. This upper bound includes every D-and-7
completion when card is 7; C.reference,C.control,margins remain named supplies. -/
@[clause "06.21" 3 if C.reference C.control margins]
theorem result_06_21_omission_probability (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu = 0)
    (K : ℕ) (labels : ℕ → Fin N) (L U : ℕ → ℝ)
    (margins : ∀ k, k < K → ∀ ω ∈ C.run.good,
      LearningWindowMargins C.run ω (labels k) (L k) (U k))
    (initial : ∀ h : 0 < K, ∀ ω (hω : ω ∈ C.run.good), (margins 0 h ω hω).phase ≤ 0)
    (next : ∀ k (hk : k+1 < K) ω (hω : ω ∈ C.run.good),
      (margins (k+1) hk ω hω).phase ≤ L k+C.run.data.pause false ∧
      U k+C.run.data.pause false ≤ U (k+1))
    (done card : Fin N) (hK : 0 < K) (last_done : labels (K-1) = done)
    (no_card : ∀ k, k < K → labels k ≠ card) :
    1-C.run.control.failure ≤ C.run.data.μ.real (ownRecordEvent C K labels L U) ∧
    1-C.run.control.failure ≤ C.run.data.μ.real (selectedBeforeDone C done card)ᶜ ∧
    C.run.data.μ.real (selectedBeforeDone C done card) ≤ C.run.control.failure := by
  exact Logic.omission_probability (C := C) (hC := hC) (hu := hu) (K := K) (labels := labels) (L
    := L) (U := U) (margins := margins) (initial := initial) (next := next) (done := done) (card
    := card) (hK := hK) (last_done := last_done) (no_card := no_card)

/-- 06.21 clause 4; ORDER L04. For comparison paths x,score, held_target is the constant-target
ODE and held_offset the constant score offset. hν>0, hx below omega-o and hb target above
omega-o give the logarithmic first arrival and exclusion of every earlier time. The
constants are local to a held reporting phase; successive actual release times are handled
by clause 2. -/
@[clause "06.21" 4]
theorem result_06_21_held_score_arrival {ν Tg o ω : ℝ} (x score : ℝ → ℝ)
    (held_target : ReferenceEquation ν Tg x)
    (held_offset : ∀ t, score t = x t+o)
    (hν : 0 < ν) (hx : x 0 < ω-o) (hb : ω-o < Tg) :
    score (arrival ν Tg (x 0) (ω-o)) = ω ∧
      ∀ t, t < arrival ν Tg (x 0) (ω-o) → score t < ω := by
  exact Logic.held_score_arrival (ν := ν) (Tg := Tg) (o := o) (ω := ω) (x := x) (score := score)
    (held_target := held_target) (held_offset := held_offset) (hν := hν) (hx := hx) (hb := hb)

/-- 06.21 clause 4; ORDER L04. With hν>0, entering activity x below bar b (hx), target Tg at
most b (hb), and t nonnegative (ht), the constant-target comparison remains strictly below b
at every finite t. Together with the finite-arrival branch this gives the subthreshold held
clock. The release-time already-eligible maximum-score rule and worked card cascade remain
noted in clause 5. -/
@[clause "06.21" 4]
theorem result_06_21_no_finite_arrival {ν Tg x b t : ℝ} (hν : 0 < ν) (hx : x < b)
    (hb : Tg ≤ b) (ht : 0 ≤ t) : referenceActivity ν Tg x t < b := by
  exact Logic.no_finite_arrival (ν := ν) (Tg := Tg) (x := x) (b := b) (t := t) (hν := hν) (hx :=
    hx) (hb := hb) (ht := ht)

/-- 06.22 clause 1; ORDER L04. mu and nu are probability laws on the available complete
observation Y. hLaw states their indistinguishability; hA,hB make the two success regions
measurable and hab makes them disjoint. Their error probabilities sum to at least one,
without a small-noise condition. Indistinguishability must include checking returns; equal
current activity alone is not hLaw. -/
@[clause "06.22" 1]
theorem result_06_22_equal_law_errors {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hLaw : μ = ν)
    {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) (hab : Disjoint A B) :
    1 ≤ μ.real Aᶜ + ν.real Bᶜ := by
  exact Logic.equal_law_errors (Y := Y) (μ := μ) (ν := ν) (hLaw := hLaw) (A := A) (B := B) (hA :=
    hA) (hB := hB) (hab := hab)

omit [Fintype T] in
/-- 06.22 clause 2; ORDER L04. For complete drift data d,u,q,s and link i,j, hC states that
predictor j has zero traced presence. Its full Equation II drift is then
-currentGain*beta*x_i*W_ij. This is a pointwise complete-coefficient identity valid on the
actual run; it does not silence innovations or assume a zero row invariant. -/
@[clause "06.22" 2]
theorem result_06_22_untraced_writer (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    (hC : d.presence (mindTrace s j) = 0) :
    assembledDrift d u q s (.inl (i,j)) =
      -currentGain d u s * d.β * mindActivity s i * mindRelation s i j := by
  exact Logic.untraced_writer (d := d) (u := u) (q := q) (s := s) (i := i) (j := j) (hC := hC)

/-- 06.22 clause 2; ORDER L04. For E,omega,bounded t,i,j, inactive states that the receiver's
actual activity is zero. The own-run complete writer still equals
currentGain*(1-beta)*presence_j*(drive_i-total prediction). All other coordinates and native
feedback are retained. Zero activity therefore does not identify zero drive, trace or drift. -/
@[clause "06.22" 2]
theorem result_06_22_own_inactive_writer (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (i j : Fin N)
    (inactive : mindActivity ((ownGlobal E ω).state t) i = 0) :
    assembledDrift E.mind.drift ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) (.inl (i,j)) =
    currentGain E.mind.drift ((ownGlobal E ω).input t) ((ownGlobal E ω).state t) *
      (1-E.mind.β) * E.mind.presence (mindTrace ((ownGlobal E ω).state t) j) *
      (E.mind.drive ((ownGlobal E ω).input t i) ((ownGlobal E ω).pulse t i)
        (mindValue ((ownGlobal E ω).state t) i) -
        ∑ l, mindRelation ((ownGlobal E ω).state t) i l *
          mindActivity ((ownGlobal E ω).state t) l) := by
  exact Logic.own_inactive_writer (E := E) (ω := ω) (t := t) (i := i) (j := j) (inactive :=
    inactive)

omit [Fintype T] in
/-- 06.22 clause 2; ORDER L04. For d,u,q,s and receiver i, hx states zero activity, he zero
drive and hW the entire row zero. Every instantaneous row drift is zero. The hypotheses are
all used and concern only this state; no pathwise invariant at nonzero noise, absent thought
semantics or absence of another response is claimed. -/
@[clause "06.22" 2]
theorem result_06_22_zero_row_writer (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hx : mindActivity s i = 0)
    (he : d.drive (u i) (q i) (mindValue s i) = 0) (hW : ∀ j, mindRelation s i j = 0) :
    ∀ j, assembledDrift d u q s (.inl (i,j)) = 0 := by
  exact Logic.zero_row_writer (d := d) (u := u) (q := q) (s := s) (i := i) (hx := hx) (he := he)
    (hW := hW)

/-- 06.22 clause 3; ORDER L04. For E,omega,bounded t,i,j, the complete actual Equation II writer
is the displayed forcing minus damping times its link. The forcing uses every other
predictor and the value/focus-dependent drive; the damping includes both beta and 1-beta
terms. No independent sign, held-coefficient or silent-noise premise is added. -/
@[clause "06.22" 3]
theorem result_06_22_own_writer (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (i j : Fin N) :
    assembledDrift (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) (.inl (i,j)) =
    linkForcing (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) i j -
    linkDamping (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).state t) i j * mindRelation ((ownGlobal E ω).state t) i j := by
  exact Logic.own_writer (E := E) (ω := ω) (t := t) (i := i) (j := j)

/-- 06.22 clause 3; ORDER L04. E,omega,bounded t,i,j specify the own-noise run. Its scalar link
damping is nonnegative by physical activities, admitted presence, binding coefficient and
positive current gain. This coefficient fact does not make the signed forcing beneficial or
replace the complete moving row by a held scalar solution. -/
@[clause "06.22" 3]
theorem result_06_22_own_damping_nonnegative (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ))
    (i j : Fin N) :
    0 ≤ linkDamping (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).state t) i j := by
  exact Logic.own_damping_nonnegative (E := E) (ω := ω) (t := t) (i := i) (j := j)

/-- 06.22 clause 4; ORDER L04. For E,omega,bounded t,i,j, zeroLink requires the actual link to
equal zero. Its full negative drift is equivalent to positive predictor presence and other
prediction minus drive exceeding beta*x_i/(1-beta). Gain positivity, presence nonnegativity
and beta<1 are derived from admission and the physical path, not assumed as outcome signs. -/
@[clause "06.22" 4]
theorem result_06_22_own_zero_link_negative (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ))
    (i j : Fin N) (zeroLink : mindRelation ((ownGlobal E ω).state t) i j = 0) :
    assembledDrift (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) (.inl (i,j)) < 0 ↔
    0 < E.mind.presence (mindTrace ((ownGlobal E ω).state t) j) ∧
      E.mind.β * mindActivity ((ownGlobal E ω).state t) i / (1-E.mind.β) <
        otherPrediction ((ownGlobal E ω).state t) i j -
          E.mind.drive ((ownGlobal E ω).input t i) ((ownGlobal E ω).pulse t i)
            (mindValue ((ownGlobal E ω).state t) i) := by
  exact Logic.own_zero_link_negative (E := E) (ω := ω) (t := t) (i := i) (j := j) (zeroLink :=
    zeroLink)

omit [Fintype T] in
/-- 06.22 clause 5; ORDER L04. For d,u,q,s,i,j, hx is zero receiver activity, he zero drive and
hp zero other prediction. The complete forcing F is zero. Failure of the positive thought
alone supplies only hx and cannot supply he or hp. This is the instantaneous
absence-of-prediction boundary, not a no-learning theorem for the noisy mind. -/
@[clause "06.22" 5]
theorem result_06_22_absent_forcing (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    (hx : mindActivity s i = 0) (he : d.drive (u i) (q i) (mindValue s i) = 0)
    (hp : otherPrediction s i j = 0) : linkForcing d u q s i j = 0 := by
  exact Logic.absent_forcing (d := d) (u := u) (q := q) (s := s) (i := i) (j := j) (hx := hx) (he
    := he) (hp := hp)

omit [Fintype T] in
/-- 06.22 clause 6; ORDER L04. z is an already supported rival, P the full initial pool, removed
the suppressed support and added the cue's other cost. hP,hP' make both pools nonzero. The
exact share gain is z*(removed-added)/(P*(P-removed+added)); at z=0 it is zero. Clipping and
finite activity/report margins are separate. No negative concept or response route is
created by this identity. -/
@[clause "06.22" 6]
theorem result_06_22_disinhibition_share (z P removed added : ℝ) (hP : P ≠ 0)
    (hP' : P-removed+added ≠ 0) :
    z/(P-removed+added)-z/P = z*(removed-added)/(P*(P-removed+added)) := by
  exact Logic.disinhibition_share (z := z) (P := P) (removed := removed) (added := added) (hP :=
    hP) (hP' := hP')

omit [Fintype T] in
/-- 06.22 clause 7; ORDER L04. F,K,w0,t are fixed scalar comparison parameters and hK excludes
zero damping. The displayed exponential curve has derivative F-K*w. These constants define
the held-coefficient corner explicitly; the theorem does not call it the actual stochastic
link or its mean, and it supplies no source-to-coefficient hold for a moving experiment. -/
@[clause "06.22" 7]
theorem result_06_22_held_link_solves (F K w₀ t : ℝ) (hK : K ≠ 0) :
    HasDerivAt (fun s ↦ F/K+(w₀-F/K)*Real.exp (-K*s))
      (F-K*(F/K+(w₀-F/K)*Real.exp (-K*t))) t := by
  exact Logic.held_link_solves (F := F) (K := K) (w₀ := w₀) (t := t) (hK := hK)

omit [Fintype T] in
/-- 06.22 clause 7; ORDER L04. In the same fixed-coefficient comparison, hF is negative forcing,
hK positive damping and hw nonnegative initial link w0. At log(1+K*w0/(-F))/K the closed
exponential curve is exactly zero. F,K,w0 are held parameters; no actual-noise hitting law
or semantic negative label follows. -/
@[clause "06.22" 7]
theorem result_06_22_held_link_zero (F K w₀ : ℝ) (hF : F < 0) (hK : 0 < K) (hw : 0 ≤ w₀) :
    F/K+(w₀-F/K)*Real.exp (-K*(Real.log (1+K*w₀/(-F))/K)) = 0 := by
  exact Logic.held_link_zero (F := F) (K := K) (w₀ := w₀) (hF := hF) (hK := hK) (hw := hw)

/-- 06.23 clause 1; ORDER L04. hz is nonnegative held own support z, hP positive base pool and
hQ nonnegative extra pool load. With fixed gate g, the clipped held-support target at P+Q is
no larger than at P. This is a conditional comparative static; unrelated input may also
change other state coordinates in the complete mind. -/
theorem result_06_23_load_target_mono {z P Q g : ℝ} (hz : 0 ≤ z) (hP : 0 < P) (hQ : 0 ≤ Q) :
    max (z/(P+Q)-g) 0 ≤ max (z/P-g) 0 := by
  exact Logic.load_target_mono (z := z) (P := P) (Q := Q) (g := g) (hz := hz) (hP := hP) (hQ :=
    hQ)

/-- 06.23 clause 1; ORDER L04. For fixed own support z, base pool P and gate g, at added load Q
with hP nonzero total pool, the unclipped target derivative is -z/(P+Q)^2. It is a partial
derivative under those held comparison parameters, not the total derivative along a learning
experiment. -/
theorem result_06_23_load_target_partial (z P g Q : ℝ) (hP : P+Q ≠ 0) :
    HasDerivAt (fun q ↦ z/(P+q)-g) (-z/(P+Q)^2) Q := by
  exact Logic.load_target_partial (z := z) (P := P) (g := g) (Q := Q) (hP := hP)

/-- 06.23 clause 2; ORDER L04. hν,hz,hP give positive rate, support and pool, hx a start below
bar b, and hT a target capable of crossing (theta*P<z). The held clock poolArrival has the
displayed strictly positive pool derivative. theta includes the read bar and gate. This
proves slowing within the finite-completion region; it is not a noisy passage-time mean. -/
theorem result_06_23_pool_arrival_derivative {ν θ z x b P : ℝ} (hν : 0 < ν) (hz : 0 < z)
    (hx : x < b) (hP : 0 < P) (hT : θ*P < z) :
    HasDerivAt (poolArrival ν θ z x b)
      (z*(b-x)/(ν*P^2*(z/P-θ)*(z/P-θ+b-x))) P ∧
      0 < z*(b-x)/(ν*P^2*(z/P-θ)*(z/P-θ+b-x)) := by
  exact Logic.pool_arrival_derivative (ν := ν) (θ := θ) (z := z) (x := x) (b := b) (P := P) (hν :=
    hν) (hz := hz) (hx := hx) (hP := hP) (hT := hT)

/-- 06.23 clause 3; ORDER L04. For rate nu>0 (hν), positive combined bar theta (hθ), assent head
start xS<xE (hx), both starts below b (hb), positive pool (hP), and both supports above
theta*P (hE,hS), assent's held arrival precedes rejection exactly below the displayed
critical pool. zE,zS and starts are fixed comparison data; no native completion certificate
is hidden here. -/
theorem result_06_23_pool_crossover {ν θ zE zS xE xS b P : ℝ} (hν : 0 < ν)
    (hθ : 0 < θ) (hx : xS < xE) (hb : xE < b) (hP : 0 < P)
    (hE : θ*P < zE) (hS : θ*P < zS) :
    poolArrival ν θ zE xE b P < poolArrival ν θ zS xS b P ↔
      P < ((b-xS)*zE-(b-xE)*zS)/(θ*(xE-xS)) := by
  exact Logic.pool_crossover (ν := ν) (θ := θ) (zE := zE) (zS := zS) (xE := xE) (xS := xS) (b :=
    b) (P := P) (hν := hν) (hθ := hθ) (hx := hx) (hb := hb) (hP := hP) (hE := hE) (hS := hS)

/-- 06.23 clause 3; ORDER L04. Under hν,hθ,hx,hb,hP,hE,hS as in the preceding held-support
crossover, rejection's arrival precedes assent exactly above the same critical pool. The
strict finite-target conditions bound the valid load interval; excessive load is not
silently counted as a rejecting answer. -/
theorem result_06_23_pool_crossover_after {ν θ zE zS xE xS b P : ℝ} (hν : 0 < ν)
    (hθ : 0 < θ) (hx : xS < xE) (hb : xE < b) (hP : 0 < P)
    (hE : θ*P < zE) (hS : θ*P < zS) :
    poolArrival ν θ zS xS b P < poolArrival ν θ zE xE b P ↔
      ((b-xS)*zE-(b-xE)*zS)/(θ*(xE-xS)) < P := by
  exact Logic.pool_crossover_after (ν := ν) (θ := θ) (zE := zE) (zS := zS) (xE := xE) (xS := xS)
    (b := b) (P := P) (hν := hν) (hθ := hθ) (hx := hx) (hb := hb) (hP := hP) (hE := hE) (hS := hS)

/-- 06.23 clause 4; ORDER L04. No hypotheses: the source's starts, supports and bar give
critical pool 10/3 and extra load 5/6. At pools 5/2 and 15/4 the two held clocks are
respectively log(4/3),log(11/7) and log(4),log(7/3), at unit rate. This is the exact
comparison arithmetic, not a built mind with all parts moving. -/
theorem result_06_23_load_numbers :
    ((2/25-0)*(2/5)-(2/25-3/50)*(3/5))/((1/10:ℝ)*(3/50-0)) = 10/3 ∧
    (10/3:ℝ)-5/2 = 5/6 ∧
    poolArrival 1 (1/10) (2/5) (3/50) (2/25) (5/2) = Real.log (4/3) ∧
    poolArrival 1 (1/10) (3/5) 0 (2/25) (5/2) = Real.log (11/7) ∧
    poolArrival 1 (1/10) (2/5) (3/50) (2/25) (15/4) = Real.log 4 ∧
    poolArrival 1 (1/10) (3/5) 0 (2/25) (15/4) = Real.log (7/3) := by
  exact Logic.load_numbers

/-- 06.23 clause 4; ORDER L04. No hypotheses: strict monotonicity of log proves assent first at
the smaller pool, rejection first at the larger pool, and both individual arrivals later
under the added load. This completes the direction checks of the source's scalar numerical
comparison. It does not establish the valid-class controls. -/
theorem result_06_23_load_number_order :
    Real.log ((4:ℝ)/3) < Real.log (11/7) ∧
    Real.log ((7:ℝ)/3) < Real.log 4 ∧
    Real.log ((4:ℝ)/3) < Real.log 4 ∧
    Real.log ((11:ℝ)/7) < Real.log (7/3) := by
  exact Logic.load_number_order

/-- 06.23 clause 5; ORDER L04. simple and added denote the unloaded and loaded complete
StateLearning experiments. hs,ha give containment, hus,hua zero input discrepancy, yes and
other are distinct (hne), and cs,ca certify their opposed native first responses. The
affirmative probability drops by at least 1 minus both computed failures on the mind's own
noise. References, controls and score certificates are named supplies; deriving them from
VN1's source data and proving the matched controls remains open. -/
theorem result_06_23_response_difference (simple added : StateLearning Ω N n T Λ J)
    (hs : simple.Contained) (ha : added.Contained)
    (hus : simple.control.εu = 0) (hua : added.control.εu = 0)
    (yes other : Fin N) (hne : yes ≠ other)
    (cs : FirstCertificate simple yes) (ca : FirstCertificate added other) :
    1-simple.run.control.failure-added.run.control.failure ≤
      simple.run.data.μ.real (ownFirst simple yes)-added.run.data.μ.real (ownFirst added yes) := by
  exact Logic.response_difference (simple := simple) (added := added) (hs := hs) (ha := ha) (hus
    := hus) (hua := hua) (yes := yes) (other := other) (hne := hne) (cs := cs) (ca := ca)

/-- 06.23 clause 2; ORDER L04. For fixed comparison rate nu, combined gate/bar theta,
support z, entering activity x, remaining bar b and pool P, hT excludes a zero crossing
denominator. The pool clock is exactly the constant-target arrival with target z/P-theta+b.
Together with the strict finite-target hypotheses and held_target/held_offset theorem,
this identifies the clock used in the crossover. It is not a noisy passage-time mean. -/
theorem result_06_23_pool_arrival_eq_arrival (ν θ z x b P : ℝ) (hT : z/P-θ ≠ 0) :
    poolArrival ν θ z x b P = arrival ν (z/P-θ+b) x b := by
  exact Logic.pool_arrival_eq_arrival ν θ z x b P hT

end
end MindFormal


namespace MindFormal
noncomputable section
open Set

/-- 06.20 clause 2; ORDER L44. P: nu,g,bar,o,sigma,Z,N,R,chi,Q,H,
activity paths x, score and S are the two-output comparison, with rejection
label 0 ahead of affirmation label 1. E: h_target holds both complete targets,
h_start gives zero starts, and h_read_offset holds their common affine offset;
hnu is positive, hb makes the remaining bar positive, htheta gives the stated
gate/bar range, hP gives the positive complete pool, and completion is exactly
the entry's "provided a report completes" domain. No rejecting-target bound is
assumed. Affirmation is equivalent both to own support dominance plus own
finite reach, and to the strict GI3.2 maximum cutoff, including subbar rejection.
This is the named held comparison. No desired response or probability is supplied. -/
@[clause "06.20" 2]
theorem result_06_20_completed_response_L44 {ν g bar o σ Z N R χ Q H : ℝ}
    (x : Fin 2 → ℝ → ℝ) (score : ℝ → Fin 2 → ℝ)
    (h_target : ∀ j, ReferenceEquation ν
      (max ((![N, Z + χ] j) / (σ + Z + χ + N + R + Q) - g) 0) (x j))
    (h_start : ∀ j, x j 0 = 0)
    (h_read_offset : ∀ t j, score t j = x j t + o)
    (hν : 0 < ν) (hb : 0 < bar - o) (hθ : g + (bar - o) < 1)
    (hP : 0 < σ + Z + χ + N + R + Q)
    (S : NativeSearch (fun t j ↦ score t j - bar) score 0 H)
    (completion : ∃ t i, S.event = some (t, i)) :
    ((∃ t, S.event = some (t, 1)) ↔
      N < Z + χ ∧ g + (bar - o) < (Z + χ) / (σ + Z + χ + N + R + Q)) ∧
    ((∃ t, S.event = some (t, 1)) ↔ max (N - χ)
      ((g + (bar - o)) * (σ + N + R + Q) / (1 - (g + (bar - o))) - χ) < Z) := by
  obtain ⟨t, i, hit⟩ := completion
  have hc := Logic.completed_belief_cutoff x score h_target h_start h_read_offset
    hν hb hθ hP S hit
  have he : (∃ s, S.event = some (s, 1)) ↔ i = 1 := by
    constructor
    · rintro ⟨s, hs⟩
      exact congrArg Prod.snd (Option.some.inj (hit.symm.trans hs))
    · intro hi
      exact ⟨t, hi ▸ hit⟩
  exact ⟨he.trans hc.1, he.trans hc.2⟩

end
end MindFormal


namespace MindFormal

/-- 06.19 clause 2; ORDER L58. P: arbitrary admitted experiment family E,
preparation indices and measures μ,ν, finite causal policies M,phase references
R,original record language and complete-response decoder observe,reference,
hclassify. The decoder classifies arbitrary policy words, including later
answer/reason acts; it supplies no actual outcome. E: hground and all
hstream,hH,hrange,hd0,hb,hL,hΔ,hLg,hLf,hroom,hcalendar,hlo,hlh,hzero,
henter,hcarry,hm,hbudget,hcap,hlocal,hgeometry,hguard,hscore,hbefore,hready,
houtside are GI2.2/GI1.4/GI1.6's entering, full-target/read, pending-return,
residual, loading, clearance and race controls; hob,href are interpretation
measurability. Every original native phase is derived. The simple/added
contrast differs from reference gain minus loss by both complete own-noise
bills; separated reference outcomes give at least one minus those bills.
For that specialization hbase,hchanged are E conditions on the reference
word interpretation only. P includes the finite mixture weight and its
base,changed indices; hw is E, requiring nonnegative weights. The GI2.4
finite preparation mixture is derived with its weighted error,
without scoring an uncertified failure or noncompletion as a wrong answer. -/
@[clause "06.19" 2]
theorem result_06_19_native_responses_L58 :
    (type_of% @StateExperiment.pending_response_population) ∧
    (type_of% @StateExperiment.pending_separated_responses) ∧
    (type_of% @StateExperiment.pending_finite_mixture) :=
  ⟨@StateExperiment.pending_response_population,
    @StateExperiment.pending_separated_responses,@StateExperiment.pending_finite_mixture⟩

/-- 06.20 clause 5; ORDER L58. P: the complete moving experiment family,
preparation distributions, validity/arm indices and declared affirmative,
rejecting and complete-response word interpretation observe,reference,
hclassify; validity remains an external index. E: the full pending controls
hground,hstream,hH,hrange,hd0,hb,hL,hΔ,hLg,hLf,hroom,hcalendar,hlo,hlh,
hzero,henter,hcarry,hm,hbudget,hcap,hlocal,hgeometry,hguard,hscore,hbefore,
hready,houtside,hob,href of result_06_19_native_responses_L58. Their native
response and gain/loss bounds hold separately at every validity index and
under arbitrary preparation integration, with strict advantage when its
net reference gain exceeds both bills. In the optional corner calculation,
P includes cg,cf,eg,ef; E includes hcg,hcf,hcbefore,hcready,
hcoutside, explicitly charging full-reference guard/score discrepancy.
Cutoff/tie/noncompletion/interpretation exclusions are charged as stream
complement mass. The complete pool, both writers, native focus and returns
remain in the full-state residual; no held scalar winner is called native. -/
@[clause "06.20" 5]
theorem result_06_20_native_affirmative_L58 :
    (type_of% @StateExperiment.pending_response_population) ∧
    (type_of% @StateExperiment.pending_corner_population) :=
  ⟨@StateExperiment.pending_response_population,@StateExperiment.pending_corner_population⟩

end MindFormal

namespace MindFormal

/-- 06.21.2; ORDER L67. P: arbitrary admitted original experiment, injective physical card names,
either source branch, native calendars and full carried boxes. E: complete conditional prefix
input/focus budgets, full drift/loading/read bounds, geometry, entering/transport tests and
strict pre-hit margins. The phasewise theorem derives all D/(3)/done records with the sum of
the stopped own-noise prices. The second component supplies the explicitly allowed uniform
full-calendar alternative. Prior outcomes and future agreement are never premises. See
Chapters/L67.md for the exhaustive source and hypothesis inventory. -/
@[clause "06.21" 2]
theorem result_06_21_completed_branches_L67 :
    (type_of% @Logic.Reasoning.wason_completed_branches) ∧
    (type_of% @Logic.Reasoning.pending_record_event) :=
  ⟨@Logic.Reasoning.wason_completed_branches,
    @Logic.Reasoning.pending_record_event⟩

/-- 06.21.3; ORDER L67. P/E as in result_06_21_completed_branches_L67. The completed native record
is derived before decoding. Omission is at least one minus the whole bill, pre-completion
selection of 7 and the exact sufficient pair are at most the bill, and their strict comparison
follows below one half. Later 7 reports after done cannot undo the result. See Chapters/L67.md
for the exhaustive source and hypothesis inventory. -/
@[clause "06.21" 3]
theorem result_06_21_omission_probability_L67 :
    (type_of% @Logic.Reasoning.wason_completed_branches) :=
  @Logic.Reasoning.wason_completed_branches

/-- 06.21.5; ORDER L67. P: the printed held-target/read-offset comparison, branch and physical
ports. Both complete schedules exist in the original native schedule type; all activities are
carried through every switch and refractory interval. The targets are normalized with the
printed floor and subtraction. B and 7 stay below .01; the distinct .09/.12 release control
selects 7 by score. These are precisely the named comparison holds, not an admitted zero-noise
replacement; the full moving use is result_06_21_completed_branches_L67. See Chapters/L67.md
for the exhaustive source and hypothesis inventory. -/
@[clause "06.21" 5]
theorem result_06_21_numeric_cascades_L67 :
    (type_of% @Logic.Reasoning.wason_corner_exists) ∧
    (type_of% @Logic.Reasoning.wason_first_carried) ∧
    (type_of% @Logic.Reasoning.wason_second_carried) ∧
    (type_of% @Logic.Reasoning.wason_release_room) ∧
    (type_of% @Logic.Reasoning.wason_normalized) ∧
    (type_of% @Logic.Reasoning.wason_unmentioned_below) ∧
    (type_of% @Logic.Reasoning.already_eligible_seven) :=
  ⟨@Logic.Reasoning.wason_corner_exists,
    @Logic.Reasoning.wason_first_carried,
    @Logic.Reasoning.wason_second_carried,
    @Logic.Reasoning.wason_release_room,
    @Logic.Reasoning.wason_normalized,
    @Logic.Reasoning.wason_unmentioned_below,
    @Logic.Reasoning.already_eligible_seven⟩

/-- 06.23.5; ORDER L67. P: original loaded/unloaded experiments, arbitrary full moving references,
horizons and native outputs. E: complete source coefficient, start, stream, state-dependent
loading, input/focus, full-bank read and opposing margin tests. Both actual native answers and
their finite contrast are derived, with no scalar reference declared to be a mean path. See
Chapters/L67.md for the exhaustive source and hypothesis inventory. -/
theorem result_06_23_opposed_responses_L67 :
    (type_of% @Logic.Reasoning.opposed_responses) ∧
    (type_of% @Logic.Reasoning.moving_event) :=
  ⟨@Logic.Reasoning.opposed_responses,
    @Logic.Reasoning.moving_event⟩

/-- 06.23.6; ORDER L67. P: all eight original experiments on their common preparation law, every
bank, arbitrary positive activity rate and physical YES/NO ports. E: full
coefficient/loading/stream budgets, entering/target/value-offset enclosures, full-bank read
moduli and remaining rival exclusions. The eight printed source cells yield all native
windows, invalid false-endorsement reduction, both valid affirmative controls, four strict
latency costs and the complete joint bill. No additional Wason or suppression disappearance is
inferred. See Chapters/L67.md for the exhaustive source and hypothesis inventory. -/
theorem result_06_23_invalid_and_valid_L67 :
    (type_of% @Logic.Reasoning.belief_full) ∧
    (type_of% @ReasoningPreparations.belief_data) ∧
    (type_of% @ReasoningPreparations.belief_margins) :=
  ⟨@Logic.Reasoning.belief_full,
    @ReasoningPreparations.belief_data,
    @ReasoningPreparations.belief_margins⟩

end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 06.4 clause 1; L77. P: E is the admitted experiment, including its actual
ground, start, causal world, full native noise and run; H is the finite tested
horizon. X,B with their measurable spaces and measurable equality on B are
the classical encoding and verdict spaces. decode reads the actual pair of
timed native clocks; verdict, reference, operation, m and good specify the
supplied finite implementation. E: reference_step is the reference calculation;
initial and certified are its source-granted encoding certificate, with each
operation certified on its agreeing prefix and good event. hdecode and hverdict
are the terminal read's measurability. Finite induction proves all preserved
prefix states and the terminal verdict on the all-good event, up to the native
null set. Reliability of that event is quantified in clause 2. This includes
m=0 and does not assert construction of a computer or of the certificate. -/
theorem result_06_4_clause_1_L77 {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    [MeasurableEq B] (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X) (verdict : X → B)
    (reference : ℕ → X) (operation : ℕ → X → X) (m : ℕ) (good : ℕ → Set Ω)
    (reference_step : ∀ j < m, reference (j + 1) = operation j (reference j))
    (initial : ∀ᵐ ω ∂E.ground.μ,
      decode 0 (FiniteClassicalCoupling.nativeRecord E H ω) = reference 0)
    (certified : ∀ j < m, ∀ᵐ ω ∂E.ground.μ,
      ω ∈ FiniteClassicalCoupling.agreeingPrefix good j → ω ∈ good j →
      decode (j + 1) (FiniteClassicalCoupling.nativeRecord E H ω) =
        operation j (decode j (FiniteClassicalCoupling.nativeRecord E H ω)))
    (hdecode : Measurable (decode m)) (hverdict : Measurable verdict) :
    MeasurableSet {ω | verdict (decode m (FiniteClassicalCoupling.nativeRecord E H ω)) ≠
      verdict (reference m)} ∧
    (∀ᵐ ω ∂E.ground.μ, ∀ k ≤ m, ω ∈ FiniteClassicalCoupling.agreeingPrefix good k →
      decode k (FiniteClassicalCoupling.nativeRecord E H ω) = reference k) ∧
    (∀ᵐ ω ∂E.ground.μ, ω ∈ FiniteClassicalCoupling.agreeingPrefix good m →
      verdict (decode m (FiniteClassicalCoupling.nativeRecord E H ω)) =
        verdict (reference m)) := by
  have hp := FiniteClassicalCoupling.preserved_prefix_ae E H decode reference operation m
    good reference_step initial certified
  refine ⟨FiniteClassicalCoupling.terminal_measurable E H decode verdict reference m
    hdecode hverdict, hp, ?_⟩
  filter_upwards [hp] with ω hω
  exact fun hg ↦ congrArg verdict (hω m le_rfl hg)

/-- 06.4 clause 2; L77. P: E,H,X,B, their measurable spaces, measurable
equality on B, decode, verdict, reference, operation, m, good and ε specify the
same supplied finite implementation and native terminal read as clause 1.
E: reference_step, initial and certified are the encoding/operation certificate;
hgood,hdecode,hverdict make the tested events and verdict measurable;
nonnegative and conditional give each error allowance on the agreeing prefix.
conditional uses the first-failure mass divided by the positive prefix mass;
zero-mass prefixes contribute zero. The measurable, disjoint first failures
partition failure. Their sum bounds the terminal disagreement, including the
empty calculation. No independence or conditioning on a future success event
is assumed; all probabilities use the admitted mind's own complete run. -/
theorem result_06_4_clause_2_L77 {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    [MeasurableEq B] (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X) (verdict : X → B)
    (reference : ℕ → X) (operation : ℕ → X → X) (m : ℕ)
    (good : ℕ → Set Ω) (ε : ℕ → ℝ)
    (reference_step : ∀ j < m, reference (j + 1) = operation j (reference j))
    (initial : ∀ᵐ ω ∂E.ground.μ,
      decode 0 (FiniteClassicalCoupling.nativeRecord E H ω) = reference 0)
    (certified : ∀ j < m, ∀ᵐ ω ∂E.ground.μ,
      ω ∈ FiniteClassicalCoupling.agreeingPrefix good j → ω ∈ good j →
      decode (j + 1) (FiniteClassicalCoupling.nativeRecord E H ω) =
        operation j (decode j (FiniteClassicalCoupling.nativeRecord E H ω)))
    (hgood : ∀ j, MeasurableSet (good j))
    (hdecode : Measurable (decode m)) (hverdict : Measurable verdict)
    (nonnegative : ∀ j < m, 0 ≤ ε j)
    (conditional : ∀ j < m,
      0 < E.ground.μ.real (FiniteClassicalCoupling.agreeingPrefix good j) →
      E.ground.μ.real (FiniteClassicalCoupling.first good j) /
        E.ground.μ.real (FiniteClassicalCoupling.agreeingPrefix good j) ≤ ε j) :
    MeasurableSet {ω | verdict (decode m (FiniteClassicalCoupling.nativeRecord E H ω)) ≠
      verdict (reference m)} ∧
    (∀ j, MeasurableSet (FiniteClassicalCoupling.first good j)) ∧
    (∀ i j, i ≠ j → Disjoint (FiniteClassicalCoupling.first good i)
      (FiniteClassicalCoupling.first good j)) ∧
    (FiniteClassicalCoupling.agreeingPrefix good m)ᶜ =
      ⋃ j ∈ Finset.range m, FiniteClassicalCoupling.first good j ∧
    E.ground.μ.real {ω | verdict (decode m (FiniteClassicalCoupling.nativeRecord E H ω)) ≠
      verdict (reference m)} ≤ ∑ j ∈ Finset.range m, ε j := by
  exact ⟨FiniteClassicalCoupling.terminal_measurable E H decode verdict reference m
    hdecode hverdict, FiniteClassicalCoupling.first_measurable good hgood,
    fun _ _ h ↦ FiniteClassicalCoupling.first_disjoint good h,
    FiniteClassicalCoupling.first_failure good m,
    FiniteClassicalCoupling.terminal_bound_ae E H decode verdict reference operation m good ε
      reference_step initial certified nonnegative conditional⟩

/-- 06.4 clause 3; L77. P: E is the same complete admitted implementation,
H its finite horizon, X,B the encoding and verdict sets, decode the actual
timed native record decoder, verdict its reported answer, reference and
operation the finite benchmark and m its operation count. E: reference_step
is the benchmark recurrence, initial certifies its entering encoding and
exact_operation certifies each tested native operation almost surely. Finite
induction gives the exact terminal classical verdict almost surely, including
m=0. These source-granted implementation certificates do not claim a new
native NOR construction or supply a conclusion of an existential example. -/
theorem result_06_4_clause_3_L77 {X B : Type*} (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (decode : ℕ → (Bool → ℕ → ActionSlot (Fin N)) → X) (verdict : X → B)
    (reference : ℕ → X) (operation : ℕ → X → X) (m : ℕ)
    (reference_step : ∀ j < m, reference (j + 1) = operation j (reference j))
    (initial : ∀ᵐ ω ∂E.ground.μ,
      decode 0 (FiniteClassicalCoupling.nativeRecord E H ω) = reference 0)
    (exact_operation : ∀ j < m, ∀ᵐ ω ∂E.ground.μ,
      decode (j + 1) (FiniteClassicalCoupling.nativeRecord E H ω) =
        operation j (decode j (FiniteClassicalCoupling.nativeRecord E H ω))) :
    ∀ᵐ ω ∂E.ground.μ,
      verdict (decode m (FiniteClassicalCoupling.nativeRecord E H ω)) =
        verdict (reference m) :=
  FiniteClassicalCoupling.exact_terminal_ae E H decode verdict reference operation m
    reference_step initial exact_operation

end
end MindFormal


namespace MindFormal
noncomputable section

/-- 06.3 clause 2; L79. P: arbitrary measurable physical-profile, full-history
 and observation spaces, two probability profile laws and a common Markov
 history kernel. E: the same joint conditional history kernel under both
 alternatives and a measurable history observation. Event-supremum total
 variation contracts under that kernel and observation; the supremum over all
 measurable randomized binary readers has equal-prior accuracy at most
 (1+profile TV)/2. No attaining reader or final coupling mass is supplied. The
 compatible case uses any complete annotated StateExperiment, its whole
 continuous state and both native event histories at a nonnegative horizon, a
 measurable read and the actual ground probability. Its profile-independent
 kernel gives TV zero and optimal accuracy exactly 1/2 while retaining all
 physical dynamics. Marginal input/noise equality does not grant the common
 kernel; endogenous stream conditioning is outside that premise. -/
@[clause "06.3" 2]
theorem result_06_3_clause_2_L79 :
    (type_of% @Logic.L79.common_history_observation) ∧
    (type_of% @Logic.L79.actual_constant_profile_case) :=
  ⟨@Logic.L79.common_history_observation, @Logic.L79.actual_constant_profile_case⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 06.18 clause 11; L80, LM1.1. P: an admitted complete own-noise
experiment for each finite declared word, its initial law, causal world,
protocol and terminal horizon read. There is no additional E premise.
U: the actual full target, adapted weighted integral, minimal transformed
regulator, measurable terminal margin and D7 probability identity are derived.
The activity row bound is proved from admission; the II/III rows are not
restricted to constant or bounded amplitudes. The target retains the full
pool, both writers, native focus and returned input on the SAME history.
Z is entering activity plus nu times its exponential target integral plus
the true own weighted innovation; the regulator is -min(0,inf_[0,t] Z).
Every declared time uses that same joint history and original ground.
The terminal convention is activity >= alpha, so equality is on. This is
an exact finite terminal formula, with no first-passage or noisy infinite
settlement assertion and no supplied target-history expression. -/
@[clause "06.18" 11]
theorem result_06_18_clause_11_L80 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w,HorizonTime ((E w).horizon:ℝ)) (alpha : ℝ) :
    (∀ w i,∀ᵐ ω ∂(E w).ground.μ,∀ t : HorizonTime ((E w).horizon:ℝ),
      Logic.ownHistoryZ (E w) i ω t = mindActivity ((E w).start.state ω).val i+
        (E w).mind.activity.ν*(∫ s in (0:ℝ)..(t:ℝ),
          Real.exp ((E w).mind.activity.ν*s)*Logic.ownCompleteTarget (E w) i ω s)+
        Logic.ownWeightedActivity (E w) i (t:ℝ).toNNReal ω) ∧
    (∀ w i j,∀ᵐ ω ∂(E w).ground.μ,
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T (E w).horizon,
        (E w).ownRow (.inr (.inl i)) (Logic.activityRowBound_spec (E w) i) j (s,ω) =
          (E w).ownLoading ω s (.inr (.inl i)) j) ∧
    (∀ w i ω (t : HorizonTime ((E w).horizon:ℝ)),
      mindActivity ((Logic.ownGlobal (E w) ω).state t) i =
        Real.exp (-(E w).mind.activity.ν*t)*
          (Logic.ownHistoryZ (E w) i ω t+floorRegulator (Logic.ownHistoryZ (E w) i ω) t) ∧
      floorRegulator (Logic.ownHistoryZ (E w) i ω) t =
        -min 0 (sInf (Logic.ownHistoryZ (E w) i ω ''
          Icc ⟨0,le_rfl,(E w).horizon.coe_nonneg⟩ t))) ∧
    (∀ w i,Measurable (Logic.ownTerminalMargin (E w) i alpha (H w)) ∧
      MeasurableSet {ω | 0 ≤ Logic.ownTerminalMargin (E w) i alpha (H w) ω} ∧
      (∀ ω,alpha ≤ mindActivity ((Logic.ownGlobal (E w) ω).state (H w)) i ↔
        0 ≤ Logic.ownTerminalMargin (E w) i alpha (H w) ω) ∧
      Logic.verdictProbability E H alpha w i = (E w).own.data.toPhysicalNoiseData.μ.real
        {ω | 0 ≤ Logic.ownTerminalMargin (E w) i alpha (H w) ω}) := by
  refine ⟨fun w i ↦ Logic.own_history_Z_formula (E w) i,?_,?_,?_⟩
  · intro w i j
    exact (E w).ownRow_native (.inr (.inl i)) (Logic.activityRowBound_spec (E w) i) j
  · intro w i ω t
    exact ⟨Logic.own_history_activity (E w) i ω t,
      Logic.history_regulator_inf (E w).horizon.coe_nonneg (Logic.ownHistoryZ (E w) i ω) t⟩
  · intro w i
    have hm := Logic.own_terminal_margin_measurable (E w) i alpha (H w)
    exact ⟨hm,measurableSet_le measurable_const hm,Logic.own_terminal_event (E w) i alpha (H w),
      Logic.own_terminal_probability (E w) i alpha (H w)⟩

end
end MindFormal


namespace MindFormal
noncomputable section

/-- 06.22.7; ORDER L425. Source: 06.22 whole, especially NG1.6; S392's
post-zero residual, upheld by S423. P: held scalar forcing F<0, damping K>0
and entering coefficient w0>=0. E: exactly the named noise-free held comparison
F/K+(w0-F/K) exp(-Kt), retaining both II writers' contributions inside F,K.
It solves that scalar ODE, starts at w0, has the stated nonnegative finite
logarithmic zero, and is STRICTLY negative at every later real time, including
the zero-start endpoint w0=0. U: none for this corner. The holds fix gain,
drive, presences, activities and other predictors for this comparison only;
no constructed stochastic mind, native hitting law, mean, acquired negative
meaning, or whole-state stationary conclusion is asserted. Existing own-noise
writer identities remain separate. No compatible-case premise is supplied:
F=-1,K=1,w0=0 already satisfies the stated scalar domain. -/
@[clause "06.22" 7]
theorem result_06_22_held_link_complete_L425 (F K w₀ : ℝ)
    (hF : F < 0) (hK : 0 < K) (hw : 0 ≤ w₀) :
    (F / K + (w₀ - F / K) * Real.exp (-K * 0) = w₀) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ F / K + (w₀ - F / K) * Real.exp (-K * s))
      (F - K * (F / K + (w₀ - F / K) * Real.exp (-K * t))) t) ∧
    0 ≤ Real.log (1 + K * w₀ / (-F)) / K ∧
    (F / K + (w₀ - F / K) *
      Real.exp (-K * (Real.log (1 + K * w₀ / (-F)) / K)) = 0) ∧
    (∀ t : ℝ, Real.log (1 + K * w₀ / (-F)) / K < t →
      F / K + (w₀ - F / K) * Real.exp (-K * t) < 0) := by
  refine ⟨by simp, fun t ↦ Logic.held_link_solves F K w₀ t hK.ne', ?_,
    Logic.held_link_zero F K w₀ hF hK hw,
    Logic.held_link_negative_after_zero F K w₀ hF hK hw⟩
  apply div_nonneg _ hK.le
  apply Real.log_nonneg
  have : 0 ≤ K * w₀ / (-F) :=
    div_nonneg (mul_nonneg hK.le hw) (neg_pos.mpr hF).le
  linarith

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open Logic.ActivityDelay
attribute [local instance] Classical.propDecidable

/-- 06.17.6; ORDER L425. Source: 06.17 whole, LG1.9 and section 10's
LG1.23, with S392's exact residual upheld by S423. P: an admitted own-state-
noise experiment E (its independent ground, completion, world, physical L2
start, truncation and full I/II/III/D4), finite H<=E.horizon, complete verified
references R and their full refData. E: the explicitly named measurable stream
with mass bound, positive per-coordinate innovation allowances, entering error
d0, complete drift Lipschitz constant L, integrable full mismatch with EVERY
prefix integral<=delta, loading-row bounds throughout the physical enclosure,
and strict first-exit clearance; no state-distance, native event, success chance
or verdict is supplied. Input returns and actual pulse discrepancies enter the
complete drift inequality; gain, all writers, values and reflection remain.
Gamma>0 exceeds the DERIVED error 2(d0+norm allowance+delta)exp(2LH).
The conclusion contains the sharp DECAYING upper and lower actual-innovation
comparisons, both finite reference delays from any entering time a, the source
uniform rising logarithm, and every zero-wait branch (D<=gamma, including a
nonpositive numerator). The falling clock is precisely log-plus((X-alpha+
2gamma)/gamma)/nu with its explicit nonpositive branch. These apply in
LG1.9's 0<2gamma<alpha domain and the proved broader compatible cases.
A common measurable event has the displayed finite union-bound probability,
all original innovation bounds, complete reference error and first-exit removal;
on it, both delayed reference margins transfer to STRICT actual awareness
sides. No mean substitution or unassigned positive probability occurs. U: none
for this conditional clause. Certificates must be checked for each application;
this theorem supplies no new worked numerical experiment or general hitting law.
-/
@[clause "06.17" 6]
theorem result_06_17_full_activity_delay_L425
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    {refData : MindDriftData (Fin N) n T Λ}
    (R : Ω → LearningReference refData H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance : ℝ}
    (h_allowance : ∀ c, 0 < allowance c)
    (h_stream : MeasurableSet stream) {failure : ℝ}
    (h_mass : 1-failure ≤ E.ground.μ.real stream)
    (h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (h_d0 : 0 ≤ d0) (h_L : 0 ≤ L) (h_delta : 0 ≤ delta)
    (h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    {γ : ℝ} (hγ : 0 < γ)
    (hsmall : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < γ) :
    (∀ (ω : Ω) (i : Fin N) (t : HorizonTime (E.horizon : ℝ)) (θ δ : ℝ),
      0 ≤ θ → 0 ≤ δ →
      ((∀ s : HorizonTime (E.horizon : ℝ), s ≤ t →
          actualTarget E.own.data.toPhysicalNoiseData i ω s ≤ θ) →
        (∀ s, s ≤ t →
          |actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω s -
            actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω
              ⟨0, le_rfl, E.horizon.coe_nonneg⟩| ≤ δ) →
        actualScalarPath E.own.data.toPhysicalNoiseData E.horizon i ω t ≤
          θ + (mindActivity (E.start.state ω).val i - θ) *
            Real.exp (-E.mind.activity.ν * t) + 2 * δ) ∧
      ((∀ s : HorizonTime (E.horizon : ℝ), s ≤ t →
          θ ≤ actualTarget E.own.data.toPhysicalNoiseData i ω s) →
        (∀ s, s ≤ t →
          |actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω s -
            actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω
              ⟨0, le_rfl, E.horizon.coe_nonneg⟩| ≤ δ) →
        Real.exp (-E.mind.activity.ν * t) * mindActivity (E.start.state ω).val i +
          θ * (1 - Real.exp (-E.mind.activity.ν * t)) - 2 * δ ≤
            actualScalarPath E.own.data.toPhysicalNoiseData E.horizon i ω t)) ∧
    (∀ D : ℝ, 0 ≤ delay refData.activity.ν D γ ∧
      (D ≤ γ → delay refData.activity.ν D γ = 0) ∧
      delay refData.activity.ν D γ =
        if D ≤ 0 then 0 else max 0 (Real.log (D / γ)) / refData.activity.ν) ∧
    (∀ (ω : Ω) (i : Fin N) (a t : ℝ), 0 ≤ a → a ≤ t → t ≤ H → ∀ α X : ℝ,
      ((R ω).path.IccExtend H.coe_nonneg a (.inr (.inl i)) ≤ X →
        (∀ s ∈ Ioc a t, (R ω).target i s ≤ α-2*γ) →
        delay refData.activity.ν (X-α+2*γ) γ ≤ t-a →
        (R ω).path.IccExtend H.coe_nonneg t (.inr (.inl i)) ≤ α-γ) ∧
      ((∀ s ∈ Ioc a t, α+2*γ ≤ (R ω).target i s) →
        delay refData.activity.ν
          (α+2*γ-(R ω).path.IccExtend H.coe_nonneg a (.inr (.inl i))) γ ≤ t-a →
        α+γ ≤ (R ω).path.IccExtend H.coe_nonneg t (.inr (.inl i))) ∧
      (0 < α → (∀ s ∈ Ioc a t, α+2*γ ≤ (R ω).target i s) →
        Real.log ((α+2*γ)/γ) / refData.activity.ν ≤ t-a →
        α+γ ≤ (R ω).path.IccExtend H.coe_nonneg t (.inr (.inl i)))) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (E.own.data.toPhysicalNoiseData.Good ω ∧
          (∀ t : HorizonTime (H : ℝ),
            ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤
              2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) ∧
            ‖(E.supportHistory ω).state t-(R ω).path t‖ < clearance) ∧
          ∀ t : ℝ≥0, t ≤ H → ∀ c,
            |(E.supportHistory ω).driver t c| < allowance c) ∧
        ∀ (i : Fin N) (a : ℝ) (t : HorizonTime (H : ℝ)), 0 ≤ a → a ≤ t →
          ∀ α X : ℝ,
          ((R ω).path.IccExtend H.coe_nonneg a (.inr (.inl i)) ≤ X →
            (∀ s ∈ Ioc a (t : ℝ), (R ω).target i s ≤ α-2*γ) →
            delay refData.activity.ν (X-α+2*γ) γ ≤ (t : ℝ)-a →
            mindActivity ((E.supportHistory ω).state t) i < α) ∧
          ((∀ s ∈ Ioc a (t : ℝ), α+2*γ ≤ (R ω).target i s) →
            delay refData.activity.ν
              (α+2*γ-(R ω).path.IccExtend H.coe_nonneg a (.inr (.inl i))) γ ≤ (t : ℝ)-a →
            α < mindActivity ((E.supportHistory ω).state t) i) := by
  refine ⟨?_, ?_, ?_, source_delay_event E H hH R stream allowance loading mismatch
    h_allowance h_stream h_mass h_start h_d0 h_L h_delta h_mismatch h_budget
    h_drift h_loading h_clearance hγ hsmall⟩
  · intro ω i t θ δ hθ hδ
    exact ⟨fun henv hw ↦ activity_upper_comparison_sharp
      E.own.data.toPhysicalNoiseData E.horizon i ω hθ hδ t henv hw,
      fun henv hw ↦ Logic.own_activity_lower E i ω hθ hδ t henv hw⟩
  · intro D
    exact ⟨delay_nonneg refData.activity.ν_pos, fun hD ↦ delay_zero hγ hD, rfl⟩
  · intro ω i a t ha hat htH α X
    exact ⟨fun hx henv hd ↦ reference_falling (R ω) i ha hat htH hγ hx henv hd,
      fun henv hd ↦ reference_rising (R ω) i ha hat htH hγ henv hd,
      fun hα henv hd ↦ reference_rising_source (R ω) i ha hat htH hγ hα henv hd⟩

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
open Logic.ActivityDelay
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 06.17.6; ORDER L425, the pathwise envelope component of LG1.9.
P: any admitted own-state-noise experiment E, coordinate i, draw omega and
finite horizon time t. E: nonnegative comparison target theta and innovation
allowance delta; each implication explicitly requires the COMPLETE actual
target envelope and the ORIGINAL activity innovation bound through t.
U: none for these deterministic conditional comparisons. The upper envelope
keeps exponential decay from the actual initial activity, the lower envelope
keeps its initial activity, and both retain the floor's 2 delta price. All
writers, values, full pool, pulse and returned input remain in those actual
targets. The innovation event is not asserted certain or assigned a chance;
result_06_17_full_activity_delay_L425 supplies the complete separate transfer.
These comparisons require no reference, moment or noise-independence premise. -/
@[clause "06.17" 6]
theorem result_06_17_own_activity_decay_L425
    (E : StateExperiment Ω N n T Λ J) (i : Fin N) (ω : Ω)
    (θ δ : ℝ) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (t : HorizonTime (E.horizon : ℝ)) :
    ((∀ s : HorizonTime (E.horizon : ℝ), s ≤ t →
        actualTarget E.own.data.toPhysicalNoiseData i ω s ≤ θ) →
      (∀ s, s ≤ t → |actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω s -
        actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω
          ⟨0, le_rfl, E.horizon.coe_nonneg⟩| ≤ δ) →
      actualScalarPath E.own.data.toPhysicalNoiseData E.horizon i ω t ≤
        θ + (mindActivity (E.start.state ω).val i - θ) *
          Real.exp (-E.mind.activity.ν * t) + 2 * δ) ∧
    ((∀ s : HorizonTime (E.horizon : ℝ), s ≤ t →
        θ ≤ actualTarget E.own.data.toPhysicalNoiseData i ω s) →
      (∀ s, s ≤ t → |actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω s -
        actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω
          ⟨0, le_rfl, E.horizon.coe_nonneg⟩| ≤ δ) →
      Real.exp (-E.mind.activity.ν * t) * mindActivity (E.start.state ω).val i +
        θ * (1 - Real.exp (-E.mind.activity.ν * t)) - 2 * δ ≤
          actualScalarPath E.own.data.toPhysicalNoiseData E.horizon i ω t) := by
  exact ⟨fun henv hw ↦ activity_upper_comparison_sharp
    E.own.data.toPhysicalNoiseData E.horizon i ω hθ hδ t henv hw,
    fun henv hw ↦ Logic.own_activity_lower E i ω hθ hδ t henv hw⟩

end
end MindFormal
