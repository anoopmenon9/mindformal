import MindFormal.Tools.CountableContinuationRepair.Corridor
import MindFormal.Run.CountableScopeRepair.CompleteVariation
import MindFormal.Run.GivenCompleteHistory.Native
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

def onHorizon {I : Type*} {H : ℝ≥0} (x : C(ℝ≥0, I → ℝ)) :
    C(HorizonTime H, I → ℝ) :=
  ⟨fun t ↦ x ⟨t, t.property.1⟩, by fun_prop⟩

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

abbrev Coord (a : A) := CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)

def nativePath (a : A) (ω : Ω) : C(ℝ≥0, MindState (Fin (N a)) (n a) (V a) (Λ a)) :=
  ⟨fun t ↦ E.observed.path a t ω, E.observed.continuous a ω⟩

def nativeWriter (a : A) (ω : Ω) (t : ℝ) :=
  CountableScopeRepair.CompleteProjection.writer E a t.toNNReal ω

/-- A verified noiseless full-writer reference. Both II and III are the
same assembled writers as in the supplied native experiment. The reference
may depend on entering information; it has its stated input and mode. -/
structure Reference (a : A) (H : ℝ≥0) where
  path : Ω → C(ℝ≥0, MindState (Fin (N a)) (n a) (V a) (Λ a))
  adapted : StronglyAdapted ℱ (fun t ω ↦ path ω t)
  input : ℝ≥0 → Ω → Fin (N a) → ℝ
  mode : ℝ≥0 → Ω → Fin (N a) → ℝ
  normal : ∀ ω, NormalPath H.coe_nonneg (E.normal.range a).lower
    (E.normal.range a).upper (onHorizon (H := H) (path ω))
  integrable : ∀ ω, IntervalIntegrable (fun t : ℝ ↦
    assembledDrift (E.observed.member a).drift (input t.toNNReal ω) (mode t.toNNReal ω)
      (path ω t.toNNReal)) volume 0 H
  equation : ∀ ω (t : HorizonTime H), path ω ⟨t, t.property.1⟩ = path ω 0 +
    (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift (E.observed.member a).drift
      (input s.toNNReal ω) (mode s.toNNReal ω) (path ω s.toNNReal)) +
    (normal ω).correction t

variable {E} in
def Reference.writer {a : A} {H : ℝ≥0} (R : Reference E a H) (ω : Ω) (t : ℝ) :=
  assembledDrift (E.observed.member a).drift (R.input t.toNNReal ω) (R.mode t.toNNReal ω)
    (R.path ω t.toNNReal)

omit [Countable J] in
/-- The complete native equations yield a continuous original innovation
and its literal normal push on every finite horizon. No finite J is used. -/
theorem native_representation (a : A) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∃ (hf : IntervalIntegrable (nativeWriter E a ω) volume 0 H)
      (w : C(HorizonTime H, Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ))
      (p : NormalPath H.coe_nonneg (E.normal.range a).lower (E.normal.range a).upper
        (onHorizon (H := H) (nativePath E a ω))),
      (∀ t c, w t c = CountableScopeRepair.CompleteProjection.coordinateInnovation E a c
        ⟨t, t.property.1⟩ ω) ∧
      (∀ t, onHorizon (H := H) (nativePath E a ω) t =
        forcingInput H.coe_nonneg (nativeWriter E a ω) hf
          (E.observed.path a 0 ω) w t + p.correction t) := by
  filter_upwards [GivenCompleteHistory.finite_horizon_dynamics E,
    GivenCompleteHistory.innovation_continuous E,
    ae_all_iff.mpr (CountableScopeRepair.CompleteProjection.window_innovation E),
    E.normal.lower_monotone, E.normal.upper_monotone, E.normal.zero,
    E.normal.net, E.normal.physical_range, E.normal.lower_absent, E.normal.upper_absent,
    E.normal.lower_support, E.normal.upper_support] with ω hd hc hw hl hu hz hn hr hla hua hls hus
  obtain ⟨k, hk, he⟩ := hd H
  have hi := GivenCompleteHistory.intervalIntegrable_of_time (he a).1
  change IntervalIntegrable (nativeWriter E a ω) volume 0 H at hi
  let x := onHorizon (H := H) (nativePath E a ω)
  let lp : C(HorizonTime H, Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ) :=
    onHorizon ⟨fun t ↦ E.normal.lower a t ω, E.normal.lower_continuous a ω⟩
  let up : C(HorizonTime H, Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ) :=
    onHorizon ⟨fun t ↦ E.normal.upper a t ω, E.normal.upper_continuous a ω⟩
  let p : NormalPath H.coe_nonneg (E.normal.range a).lower (E.normal.range a).upper x := {
    lower := lp
    upper := up
    lower_mono := fun i s t hst ↦ hl a i (by exact_mod_cast hst)
    upper_mono := fun i s t hst ↦ hu a i (by exact_mod_cast hst)
    lower_zero := (hz a).1
    upper_zero := (hz a).2
    lower_range := fun i b hb t ↦ (hr a ⟨t, t.property.1⟩ i).1 b hb
    upper_range := fun i b hb t ↦ (hr a ⟨t, t.property.1⟩ i).2 b hb
    lower_absent := fun i hb t ↦ hla a i hb ⟨t, t.property.1⟩
    upper_absent := fun i hb t ↦ hua a i hb ⟨t, t.property.1⟩
    lower_support := by
      intro i b hb s t hst hp
      apply hls a i b hb ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ (by exact_mod_cast hst)
      intro v hv
      exact hp ⟨v, v.coe_nonneg, by exact_mod_cast hv.2.trans t.property.2⟩ hv
    upper_support := by
      intro i b hb s t hst hp
      apply hus a i b hb ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ (by exact_mod_cast hst)
      intro v hv
      exact hp ⟨v, v.coe_nonneg, by exact_mod_cast hv.2.trans t.property.2⟩ hv }
  let w : C(HorizonTime H, Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ) :=
    ⟨fun t i ↦ GivenCompleteHistory.innovation E k a i ω t,
      continuous_pi fun i ↦ (hc k a i).comp continuous_subtype_val⟩
  refine ⟨hi, w, p, ?_, ?_⟩
  · intro t c
    have htk : (⟨t, t.property.1⟩ : ℝ≥0) ≤ k :=
      (show (⟨t, t.property.1⟩ : ℝ≥0) ≤ H from t.property.2).trans
        (hk.trans ((E.equations.window k).time_le ω))
    have hh := hw k a ⟨t, t.property.1⟩ htk c
    have htmin : min (⟨t, t.property.1⟩ : ℝ≥0) ((E.equations.window k).time ω) =
        ⟨t, t.property.1⟩ := min_eq_left
      ((show (⟨t, t.property.1⟩ : ℝ≥0) ≤ H from t.property.2).trans hk)
    have hid := (congrArg (fun s ↦
      CountableScopeRepair.CompleteProjection.coordinateInnovation E a c s ω) htmin.symm).trans hh
    change rowCont hB k ((E.equations.window k).rows a c) (t : ℝ).toNNReal ω = _
    have ht : (t : ℝ).toNNReal = (⟨t, t.property.1⟩ : ℝ≥0) := by
      ext
      exact Real.coe_toNNReal _ t.property.1
    rw [ht]
    exact hid.symm
  · intro t
    have hh := (he a).2 ⟨t, t.property.1⟩ t.property.2
    have hp : p.correction t = E.observed.push a ⟨t, t.property.1⟩ ω := (hn a _).symm
    change E.observed.path a ⟨t, t.property.1⟩ ω =
      E.observed.path a 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), nativeWriter E a ω s) + w t + _
    rw [hp]
    change E.observed.path a ⟨t, t.property.1⟩ ω =
      E.observed.path a 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), nativeWriter E a ω s) +
        E.observed.push a ⟨t, t.property.1⟩ ω + w t at hh
    rw [hh]
    abel

end
end MindFormal.CountableContinuationRepair
