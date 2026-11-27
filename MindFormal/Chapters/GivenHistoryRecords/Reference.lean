import MindFormal.Chapters.Ch07.ClauseProofs
import MindFormal.Run.GivenHistoryRecords.Reference
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The complete reference companions, with admission on the original source
bank. Only deterministic read/reference mathematics is transported here;
no noisy trajectory is replaced by the reference. -/
namespace MindFormal.GivenHistoryRecords
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {Ns ns : A → ℕ} {Vs Λs : A → Type*}
  [∀ a, Fintype (Vs a)] [∀ a, Fintype (Λs a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 11.12.4; L576 resumed by L585. P: a supplied complete native history E
on its original Brownian ground, with arbitrary original source bank J; a is
its member. H: exactly each companion's printed deterministic continuing
reference and rate/profile/piece hypotheses: need positive; each denominator
positive in its own branch; constant useful input/fading load or common-rate
support/load only in the named corners; piecewise AC world and binary focus,
all signed rates and both incoming/outgoing actual-event jump budgets retained.
C: the entire Restoration package, including rate-times-age enclosures,
D<U+L, restoration/nonrestoration clocks, isolated support/load diagnostics,
closed exponential clocks and every piece/event read. Gain, values, traces,
both writers and the complete pool continue in the reference. The theorem
makes no noisy-path equality or awareness claim. No supplied step. -/
@[clause "11.12" 4]
theorem result_11_12_4_L576
    (E : GivenCompleteHistory.History (A := A) (N := Ns) (n := ns)
      (V := Vs) (Λ := Λs) (hB := hB)) (a : A) :
    Restoration (E.observed.member a) := restoration_proved _ (E.admitted a)

/-- 11.13.6; L576 resumed by L585. P: the supplied complete native history,
its same original source bank and member a. H: exactly each companion's
continuation-family inputs, focus and complete states, need>0 and g+need<1
where log positivity needs it; deterministic continuing references on pieces
with AC nonnegative worlds, and positive useful input only in log branches;
all event-side values and jumps remain. The loss-clock branch has its own
finite nonempty cue family, AC reserves, a.e. negative-rate bounds and positive
lower loss rates. C: all signed/log reserve tests, exclusion over every declared
continuation/age, integral and event-jump accumulation including actual values
at events, largest-available-cue tests, and finite-family lower/upper loss
clocks. Every complete reference writer and pool coordinate remains. No
stochastic reference identification or permanent exclusion from finite data.
No supplied step. -/
@[clause "11.13" 6]
theorem result_11_13_6_L576
    (E : GivenCompleteHistory.History (A := A) (N := Ns) (n := ns)
      (V := Vs) (Λ := Λs) (hB := hB)) (a : A) :
    CueReserve (E.observed.member a) ∧
    (∀ {I : Type*} (s : Finset I) (hs : s.Nonempty)
      (reserve : I → ℝ → ℝ) (dlo dhi : I → ℝ) {H : ℝ},
      (∀ j ∈ s, AbsolutelyContinuousOnInterval (reserve j) 0 H) →
      (∀ j ∈ s, ∀ᵐ u, u ∈ Icc 0 H →
        -dhi j ≤ deriv (reserve j) u ∧ deriv (reserve j) u ≤ -dlo j) →
      (∀ j ∈ s, 0 < dlo j) →
      (∀ t ∈ Icc 0 H, t < s.sup' hs (fun j ↦ max (reserve j 0) 0 / dhi j) →
        ∃ j ∈ s, 0 < reserve j t) ∧
      (∀ t ∈ Icc 0 H, s.sup' hs (fun j ↦ max (reserve j 0) 0 / dlo j) ≤ t →
        ∀ j ∈ s, reserve j t ≤ 0)) :=
  ⟨cuereserve_proved _ (E.admitted a), ReferenceMath.reserve_family_loss_ac⟩


/-- 10.15.1; L576 resumed by L585. P: a supplied complete native history E
on the original source bank, its member a, and the printed deterministic
continuing reference of exactly that member's full drift. H: receiver i and
0≤t≤H; the reference retains its full physical start, input and binary mode,
both relation writers, values, traces and changing gain. C: the complete II
row identity, continuous propagator existence and uniqueness with its Volterra
identity, the row variation-of-constants formula, and every D4 trace
convolution. This is the named deterministic reference, with no equation or
successful event supplied as a new acquisition hypothesis. No supplied step. -/
@[clause "10.15" 1]
theorem result_10_15_1_L576
    (E : GivenCompleteHistory.History (A := A) (N := Ns) (n := ns)
      (V := Vs) (Λ := Λs) (hB := hB)) (a : A) {H : ℝ≥0}
    (R : LearningReference (E.observed.member a).drift H) (i : Fin (Ns a)) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    (∀ s k, assembledDrift (E.observed.member a).drift (R.input s) (R.mode s)
        (R.path.IccExtend H.coe_nonneg s) (.inl (i, k)) =
      R.rowForcing i s k - mvec (R.rowLoss i s) (R.row i s) k) ∧
    (∃ U : ℝ → Fin (Ns a) → Fin (Ns a) → ℝ, Continuous U ∧
      (∀ z ∈ Icc 0 t, ∀ a c, U z a c = idm a c - ∫ s in z..t, mmul (U s) (R.rowLoss i s) a c) ∧
      (∀ U' : ℝ → Fin (Ns a) → Fin (Ns a) → ℝ, ContinuousOn U' (Icc 0 t) →
        (∀ z ∈ Icc 0 t, ∀ a c,
          U' z a c = idm a c - ∫ s in z..t, mmul (U' s) (R.rowLoss i s) a c) →
        ∀ z ∈ Icc 0 t, U' z = U z) ∧
      ∀ k, R.row i t k =
        mvec (U 0) (R.row i 0) k + ∫ z in (0:ℝ)..t, mvec (U z) (R.rowForcing i z) k) ∧
    (∀ (j : Fin (Ns a)) (l : Λs a), mindTrace (R.path.IccExtend H.coe_nonneg t) j l =
      Real.exp (-(E.observed.member a).drift.rate l * t) *
          mindTrace (R.path.IccExtend H.coe_nonneg 0) j l +
        (E.observed.member a).drift.rate l * ∫ z in (0:ℝ)..t,
          Real.exp (-(E.observed.member a).drift.rate l * (t - z)) *
            mindActivity (R.path.IccExtend H.coe_nonneg z) j) :=
  ⟨fun s k ↦ R.row_drift i k s, R.row_formula (E.admitted a).physical_regular i ht0 htH,
    fun j l ↦ R.trace_convolution j l ht0 htH⟩

end
end MindFormal.GivenHistoryRecords
