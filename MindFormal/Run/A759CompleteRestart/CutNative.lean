import MindFormal.Run.A699Shared.CutWorld
import MindFormal.Run.A699Shared.CutReflection
import MindFormal.Tools.ReflectedProcess

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The native equations started at a finite stopping time.

`CutNative memb hσ X emit` says that the continuation `X`, carried by the
information after the cut `σ`, moves by the native equations of the minds
`memb` from its own entering state, both refractory clocks and live pulse,
with input given by the world response `emit` read at its own strict-past
acts. The I–III/D4 increments use the original sources and original
predictable rows after the cut, on the same samples; their loading is the
native amplitude at the continuation's own state, input and focus mode.
Only activity has a lower push, at zero, flat while activity is positive;
relations, values and traces have none. Nothing about the past before the
cut enters except through `X`'s entering data and through `emit`.

`actual_cutNative` proves that every complete native experiment satisfies
this relation after every finite stopping time, with the translated world
program `cutEmit` that reattaches the strict pre-cut acts, so that
every pending return is kept. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- A causal world response read at a finite record of each member's acts. -/
abbrev Emit (Ω A : Type*) (N : A → ℕ) :=
  ℝ≥0 → ((a : A) → FiniteActionHistory (Fin (N a))) → Ω → GroupInput A N

variable (hB : BrownianFiltration μ ℱ B)

/-- One stopped window of the native equations after the cut. -/
structure CutWindow {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (X : ObservedContinuation μ (cutFiltration hσ) A N n V Λ J) (k : ℕ) where
  time : Ω → ℝ≥0
  stopping : IsStoppingTime ℱ (fun ω ↦ (time ω : WithTop ℝ≥0))
  time_le : ∀ ω, time ω ≤ k
  rows : (a : A) → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → OriginalRow ℱ μ k J
  rows_native : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a i j,
    rows a i j (t, ω) = if σ ω < t ∧ t ≤ time ω then
      (X.member a).amplitude (X.path a (t - σ ω) ω, X.input (t - σ ω) ω a,
        X.rawMode (t - σ ω) ω a) i j else 0
  integrable : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), σ ω + t ≤ time ω → ∀ c,
    IntervalIntegrable (fun s : ℝ ↦ assembledDrift (X.member a).drift
      (X.input s.toNNReal ω a) (X.rawMode s.toNNReal ω a) (X.path a s.toNNReal ω) c)
      volume 0 t
  equation : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), σ ω + t ≤ time ω → ∀ c,
    X.path a t ω c = X.path a 0 ω c +
      (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift (X.member a).drift
        (X.input s.toNNReal ω a) (X.rawMode s.toNNReal ω a) (X.path a s.toNNReal ω) c) +
      X.push a t ω c + rowCont hB k (rows a c) (σ ω + t) ω

/-- The native equations of the minds `memb`, started at the finite cut `σ`
from the continuation's own entering state, clocks and pulse, with world
response `emit`. -/
structure CutNative (memb : (a : A) → EquationInstance (N a) (n a) (V a) (Λ a) J)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (X : ObservedContinuation μ (cutFiltration hσ) A N n V Λ J) (emit : Emit Ω A N) :
    Prop where
  member : X.member = memb
  equations : ∃ w : (k : ℕ) → CutWindow hB hσ X k,
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k, σ ω + T ≤ (w k).time ω
  floor : ∃ lower : (a : A) → ℝ≥0 → Ω → MindState (Fin (N a)) (n a) (V a) (Λ a),
    (∀ a, StronglyAdapted (cutFiltration hσ) (lower a)) ∧
    (∀ a ω, Continuous fun t ↦ lower a t ω) ∧
    (∀ a ω, lower a 0 ω = 0) ∧
    ∀ᵐ ω ∂μ, ∀ a, (∀ c, Monotone fun t ↦ lower a t ω c) ∧
      (∀ t i j, X.push a t ω (.inl (i, j)) = 0) ∧
      (∀ t i b v, X.push a t ω (.inr (.inr (.inl (i, b, v)))) = 0) ∧
      (∀ t i l, X.push a t ω (.inr (.inr (.inr (i, l)))) = 0) ∧
      (∀ t i, X.push a t ω (.inr (.inl i)) = lower a t ω (.inr (.inl i))) ∧
      (∀ i s t, s ≤ t → (∀ v ∈ Icc s t, 0 < X.path a v ω (.inr (.inl i))) →
        lower a s ω (.inr (.inl i)) = lower a t ω (.inr (.inl i)))
  receipts : ∀ t ω,
    X.input t ω = emit t (fun a ↦ actionPast t (X.records ⌈t⌉₊ ω a false).val) ω

/-- The after-cut original row in the iterated almost-everywhere form of the
native equations: zero through the cut, the native amplitude at the
continuation's own state, input and mode after it. -/
theorem after_rows_native (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V)
    (Λ := Λ) hB) {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a i j,
      afterOriginalRow k hτ ((E.equations.window k).rows a i) j (t, ω) =
        if τ ω < t ∧ t ≤ (E.equations.window k).time ω then
          ((cutObserved E.observed hτ).member a).amplitude
            ((cutObserved E.observed hτ).path a (t - τ ω) ω,
              (cutObserved E.observed hτ).input (t - τ ω) ω a,
              (cutObserved E.observed hτ).rawMode (t - τ ω) ω a) i j else 0 := by
  have hc : ∀ a i j, ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))),
      afterOriginalRow k hτ ((E.equations.window k).rows a i) j (t, ω) =
        if τ ω < (t : WithTop ℝ≥0) then (E.equations.window k).rows a i j (t, ω) else 0 := by
    intro a i j
    have hP : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω |
        afterOriginalRow k hτ ((E.equations.window k).rows a i) j z =
          if (τ z.2 : WithTop ℝ≥0) < (z.1 : WithTop ℝ≥0) then
            (E.equations.window k).rows a i j z else 0} := by
      have hs : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω |
          (τ z.2 : WithTop ℝ≥0) < (z.1 : WithTop ℝ≥0)} := by
        have h := (measurableSet_stopSet hτ).compl
        convert h using 1
        ext z
        simp only [stopSet, mem_ofPred_eq, mem_compl_iff, not_le]
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
        (Measurable.ite hs (Lp.stronglyMeasurable _).measurable measurable_const)
    exact ae_ae_of_ae_predMeasure hP (afterOriginalRow_coeff k hτ _ j)
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      hc a i j, (E.equations.window k).rows_native] with ω hω hn
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      hω a i j, hn] with t ht htn a i j
  rw [ht a i j, htn a i j]
  by_cases h1 : τ ω < t
  · have h1' : (τ ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr h1
    have hsub : τ ω + (t - τ ω) = t := add_tsub_cancel_of_le h1.le
    by_cases h2 : t ≤ (E.equations.window k).time ω
    · simp only [h1', h1, h2, and_self, ite_true]
      change (E.observed.member a).amplitude (E.observed.path a t ω, E.observed.input t ω a,
          E.observed.rawMode t ω a) i j = (E.observed.member a).amplitude
        (E.observed.path a (τ ω + (t - τ ω)) ω, E.observed.input (τ ω + (t - τ ω)) ω a,
          (cutObserved E.observed hτ).rawMode (t - τ ω) ω a) i j
      rw [cut_rawMode, hsub]
    · simp only [h1', h1, h2, and_false, ite_true, ite_false]
  · have h1' : ¬ (τ ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := fun h ↦
      h1 (WithTop.coe_lt_coe.mp h)
    simp only [h1', h1, false_and, ite_false]

/-- Every complete native experiment satisfies the native equations started
at every finite stopping time, with its translated world program. -/
theorem actual_cutNative (E : CompleteExperiment (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB) (floor : A674GeneralNoise.FloorOnly E)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    CutNative hB E.observed.member hτ (cutObserved E.observed hτ)
      (cutEmit E.observed E.receipts τ) := by
  refine ⟨rfl, ?_, ?_, fun t ω ↦ cut_world_actual E.observed E.receipts hτ t ω⟩
  · let w : (k : ℕ) → CutWindow hB hτ (cutObserved E.observed hτ) k := fun k ↦
      { time := (E.equations.window k).time
        stopping := (E.equations.window k).stopping
        time_le := (E.equations.window k).time_le
        rows := fun a i ↦ afterOriginalRow k hτ ((E.equations.window k).rows a i)
        rows_native := after_rows_native hB E hτ k
        integrable := by
          filter_upwards [GivenCompleteHistory.coordinate_dynamics E] with ω he a t ht c
          have hint := (he k a (τ ω + t) ht c).1
          have hsub := hint.mono_set (show uIcc ((τ ω : ℝ)) ((τ ω : ℝ) + t) ⊆
              uIcc 0 ((τ ω + t : ℝ≥0) : ℝ) by
            rw [uIcc_of_le (by linarith [t.coe_nonneg]), uIcc_of_le (by positivity)]
            exact Icc_subset_Icc (τ ω).coe_nonneg (by simp))
          have hshift := hsub.comp_add_right (τ ω : ℝ)
          simp only [sub_self, add_sub_cancel_left] at hshift
          refine hshift.congr ?_
          rw [uIoc_of_le t.coe_nonneg]
          intro s hs
          change GivenCompleteHistory.writer E a ω (s + (τ ω : ℝ)).toNNReal c =
            assembledDrift ((cutObserved E.observed hτ).member a).drift
              ((cutObserved E.observed hτ).input s.toNNReal ω a)
              ((cutObserved E.observed hτ).rawMode s.toNNReal ω a)
              ((cutObserved E.observed hτ).path a s.toNNReal ω) c
          rw [cut_assembledDrift, Real.toNNReal_add (le_of_lt hs.1) (τ ω).coe_nonneg,
            Real.toNNReal_coe, add_comm]
          rfl
        equation := by
          filter_upwards [native_cut_writer E hτ] with ω he a t ht c
          have h := he k a t ht c
          have hI : (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift
              ((cutObserved E.observed hτ).member a).drift
              ((cutObserved E.observed hτ).input s.toNNReal ω a)
              ((cutObserved E.observed hτ).rawMode s.toNNReal ω a)
              ((cutObserved E.observed hτ).path a s.toNNReal ω) c) =
              ∫ s in (0 : ℝ)..(t : ℝ),
                GivenCompleteHistory.writer E a ω ((τ ω : ℝ) + s).toNNReal c := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le t.coe_nonneg] at hs
            rw [cut_assembledDrift, Real.toNNReal_add (τ ω).coe_nonneg hs.1, Real.toNNReal_coe]
            rfl
          have h0 : (cutObserved E.observed hτ).path a 0 ω = E.observed.path a (τ ω) ω :=
            congrArg (fun s ↦ E.observed.path a s ω) (add_zero (τ ω))
          rw [hI, h0]
          exact h }
    refine ⟨w, ?_⟩
    filter_upwards [E.equations.coverage] with ω hω T
    exact hω (τ ω + T)
  · refine ⟨cutLower E τ, fun a ↦ ?_, fun a ω ↦ cutLower_continuous E τ a ω,
      fun a ω ↦ cutLower_zero E τ a ω, ?_⟩
    · have hp := cut_adapted (E.normal.lower_adapted a) (E.normal.lower_continuous a) hτ
      intro t
      have h0 := (hp 0).mono ((cutFiltration hτ).mono (zero_le (a := t)))
      simp only [add_zero] at h0
      exact (hp t).sub h0
    · filter_upwards [cutLower_monotone E τ, native_cut_floor E floor τ] with ω hm hf a
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf a
      exact ⟨hm a, h1, h2, h3, h4, h5⟩

end
end MindFormal.A759CompleteRestart
