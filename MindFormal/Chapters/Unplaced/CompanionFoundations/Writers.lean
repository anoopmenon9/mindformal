import MindFormal.Run.CompanionFoundations.Nonabsorption
import MindTag
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GivenCompleteHistory
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 02.7.1. Actual II/D4 increments (and, more generally, III) are the
integral of their full writer plus their original-row innovation. Native
windows exhaust every finite time; only activity has a normal push. All
coordinates, strict-past world input, both clocks and focus stay live. -/
@[clause "02.7" 1]
theorem result_02_7_1 (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (t : ℝ≥0), t ≤ (E.equations.window k).time ω →
      ∀ c, Unreflected c →
      E.observed.path a t ω c - E.observed.path a 0 ω c =
        (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal c) + innovation E k a c ω t :=
  native_increment E floor

/-- 02.7.3. At every original bounded equation stop, the actual increment's
covariance has drift covariance, expected full original loading cross
product, and both mixed covariances. Only second moments are required.
There is no conditioning on a noise corridor or independence hypothesis. -/
@[clause "02.7" 3]
theorem result_02_7_3 (floor : A674GeneralNoise.FloorOnly E) (k : ℕ)
    (a : A) (c d : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hc : Unreflected c) (hd : Unreflected d) {t : ℝ≥0} (ht : t ≤ k)
    (hIc : MemLp (stoppedDrift E k a c t) 2 μ)
    (hId : MemLp (stoppedDrift E k a d t) 2 μ) :
    cov[stoppedIncrement E k a c t, stoppedIncrement E k a d t; μ] =
      cov[stoppedDrift E k a c t, stoppedDrift E k a d t; μ] +
        (∫ ω, rowCovPath ((E.equations.window k).rows a c)
          ((E.equations.window k).rows a d) t ω ∂μ) +
        cov[stoppedDrift E k a c t,
          (fun ω ↦ rowCont hB k ((E.equations.window k).rows a d) t ω); μ] +
        cov[(fun ω ↦ rowCont hB k ((E.equations.window k).rows a c) t ω),
          stoppedDrift E k a d t; μ] :=
  native_covariance E floor k a c d hc hd ht hIc hId

/-- 02.7.4. Actual D4 traces have continuous finite variation and zero
quadratic variation on every finite horizon, even when random across runs.
The zero original trace loading follows from native admission. -/
@[clause "02.7" 4]
theorem result_02_7_4 :
    (∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (T : ℝ≥0),
      BoundedVariationOn (fun t ↦ mindTrace (E.observed.path a t ω) i l) (Icc 0 T)) ∧
    (∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (T : ℝ≥0),
      Tendsto (fun n ↦ BrownianFiltration.quadraticSum
        (fun t ω ↦ mindTrace (E.observed.path a t ω) i l) T n ω) atTop (𝓝 0)) :=
  ⟨native_trace_finiteVariation E, native_trace_zero_quadraticVariation E⟩

/-- 02.7.5. Nonzero C2 rows exclude an absorbing activity or relation;
the C2 value block excludes absorption of that whole block. A scalar value
requires its row to be nonzero, as the source specifies. The proof retains
signed normal pushes and every original Brownian source; no quiet path is
postulated at a zero target, zero activity or zero presence. -/
@[clause "02.7" 5]
theorem result_02_7_5 {H : ℝ≥0} (hH : 0 < H) :
    (∀ a (i : Fin (N a)),
      ¬ (∀ᵐ ω ∂μ, ∀ t ≤ H, mindActivity (E.observed.path a t ω) i =
        mindActivity (E.observed.path a 0 ω) i)) ∧
    (∀ a (i j : Fin (N a)),
      ¬ (∀ᵐ ω ∂μ, ∀ t ≤ H, mindRelation (E.observed.path a t ω) i j =
        mindRelation (E.observed.path a 0 ω) i j)) ∧
    (∀ a (i : Fin (N a)) (v : V a),
      ¬ (∀ᵐ ω ∂μ, ∀ t ≤ H, ∀ b : Fin (n a),
        mindValue (E.observed.path a t ω) i b v = mindValue (E.observed.path a 0 ω) i b v)) ∧
    ∀ a (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)),
      (∀ z ∈ instanceArgumentDomain, (E.observed.member a).amplitude z c ≠ 0) →
      ¬ (∀ᵐ ω ∂μ, ∀ t ≤ H, E.observed.path a t ω c = E.observed.path a 0 ω c) :=
  ⟨fun a i ↦ native_activity_nonconstant E a i hH,
    fun a i j ↦ native_relation_nonconstant E a i j hH,
    fun a i v ↦ native_value_block_nonconstant E a i v hH,
    fun a c hn ↦ native_nonconstant E a c hn hH⟩

/-- 04.3.3. Whole-history II/III write differences integrate the actual
writer difference and retain initial writes and both original innovations.
Gain/presence products are inside the actual integral, never replaced by
receiver error alone. Full native states, clocks and causal worlds remain. -/
@[clause "04.3" 3]
theorem result_04_3_3 (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ k l : ℕ, ∀ a (t : ℝ≥0),
      t ≤ (E.equations.window k).time ω → t ≤ (F.equations.window l).time ω →
      ∀ c, Unreflected c →
      E.observed.path a t ω c - F.observed.path a t ω c =
        (E.observed.path a 0 ω c - F.observed.path a 0 ω c) +
        (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal c - writer F a ω s.toNNReal c) +
        (innovation E k a c ω t - innovation F l a c ω t) :=
  native_write_difference E F floorE floorF

/-- 04.1.3. Later III effects follow the changed native histories: their
actual value-writer integral, changed innovations and initial values. The
instantaneous held-state attention comparison has zero direct III effect;
it does not constrain the ensuing state/input/presence/surprise histories. -/
@[clause "04.1" 3]
theorem result_04_1_3 (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ k l : ℕ, ∀ a (t : ℝ≥0),
      t ≤ (E.equations.window k).time ω → t ≤ (F.equations.window l).time ω →
      ∀ (i : Fin (N a)) (b : Fin (n a)) (v : V a),
      mindValue (E.observed.path a t ω) i b v - mindValue (F.observed.path a t ω) i b v =
        (mindValue (E.observed.path a 0 ω) i b v - mindValue (F.observed.path a 0 ω) i b v) +
        (∫ s in (0 : ℝ)..(t : ℝ),
          writer E a ω s.toNNReal (.inr (.inr (.inl (i,b,v)))) -
          writer F a ω s.toNNReal (.inr (.inr (.inl (i,b,v))))) +
        (innovation E k a (.inr (.inr (.inl (i,b,v)))) ω t -
          innovation F l a (.inr (.inr (.inl (i,b,v)))) ω t) := by
  filter_upwards [native_write_difference E F floorE floorF]
    with ω hw k l a t htE htF i b v
  exact hw k l a t htE htF (.inr (.inr (.inl (i,b,v)))) (by intro j; simp)
end
end MindFormal.CompanionFoundations
