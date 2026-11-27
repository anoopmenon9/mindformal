import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.CountableContinuationRepair.Native
import MindFormal.Tools.A678NativeEncounter.ProductReflection

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair A674GeneralNoise
open scoped NNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem floor_representation (floor : FloorOnly E) (a : A) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∃ (hf : IntervalIntegrable (nativeWriter E a ω) volume 0 H)
      (w : C(HorizonTime H, Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ))
      (p : NormalPath H.coe_nonneg (fun c ↦ if mindFloor c then some 0 else none) (fun _ ↦ none)
        (onHorizon (H := H) (nativePath E a ω))),
      (∀ t c, w t c = CountableScopeRepair.CompleteProjection.coordinateInnovation E a c
        ⟨t, t.property.1⟩ ω) ∧
      (∀ t, onHorizon (H := H) (nativePath E a ω) t =
        forcingInput H.coe_nonneg (nativeWriter E a ω) hf
          (E.observed.path a 0 ω) w t + p.correction t) ∧
      (∀ t, p.correction t = E.observed.push a ⟨t, t.property.1⟩ ω) := by
  filter_upwards [GivenCompleteHistory.finite_horizon_dynamics E,
    GivenCompleteHistory.innovation_continuous E,
    ae_all_iff.mpr (CountableScopeRepair.CompleteProjection.window_innovation E),
    E.normal.lower_monotone, E.normal.upper_monotone, E.normal.zero,
    E.normal.net, E.normal.physical_range, E.normal.lower_absent, E.normal.upper_absent,
    E.normal.lower_support, E.normal.upper_support, floor_only_push E floor] with
      ω hd hc hw hl hu hz hn hr hla hua hls hus hfp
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
  let q := canonicalNormal p mindFloor (by
    intro c hc
    rcases c with c | i | c | c
    · simp [mindFloor] at hc
    · exact floor.activity a i
    · simp [mindFloor] at hc
    · simp [mindFloor] at hc) (floor.upper a) (by
    intro t c hc
    have hp : p.correction t = E.observed.push a ⟨t, t.property.1⟩ ω := (hn a _).symm
    rw [hp]
    rcases c with c | i | c | c
    · exact (hfp a _).1 c.1 c.2
    · simp [mindFloor] at hc
    · exact (hfp a _).2.1 c.1 c.2.1 c.2.2
    · exact (hfp a _).2.2.1 c.1 c.2)
  refine ⟨hi, w, q, ?_, ?_, ?_⟩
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
      E.observed.path a 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), nativeWriter E a ω s) + w t + p.correction t
    rw [hp]
    change E.observed.path a ⟨t, t.property.1⟩ ω =
      E.observed.path a 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), nativeWriter E a ω s) +
        E.observed.push a ⟨t, t.property.1⟩ ω + w t at hh
    rw [hh]
    abel
  · intro t
    exact (hn a _).symm

abbrev GroupCoordinate := (a : A) × CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)

def groupState (t : ℝ≥0) (ω : Ω) :
    GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ :=
  flatten (fun a ↦ E.observed.path a t ω)

def groupWriter (ω : Ω) (t : ℝ) := flatten (fun a ↦ nativeWriter E a ω t)

def groupInnovation (t : ℝ≥0) (ω : Ω) :=
  flatten (fun a c ↦ CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω)

def groupPath (H : ℝ≥0) (ω : Ω) :=
  productPath (fun a ↦ onHorizon (H := H) (nativePath E a ω))

theorem group_representation (floor : FloorOnly E) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∃ (hf : IntervalIntegrable (groupWriter E ω) volume 0 H)
      (w : C(HorizonTime H, GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ))
      (p : NormalPath H.coe_nonneg
        (fun c ↦ if mindFloor c.2 then some 0 else none) (fun _ ↦ none) (groupPath E H ω)),
      (∀ t, w t = groupInnovation E ⟨t, t.property.1⟩ ω) ∧
      ∀ t, groupPath E H ω t = forcingInput H.coe_nonneg (groupWriter E ω) hf
        (groupState E 0 ω) w t + p.correction t := by
  filter_upwards [ae_all_iff.mpr (fun a ↦ floor_representation E floor a H)] with ω hr
  choose hf w p hwi he hp using hr
  exact ⟨product_integrable (fun a ↦ nativeWriter E a ω) hf, productPath w,
    productNormal p, fun t ↦ funext fun c ↦ hwi c.1 t c.2,
    product_equation H.coe_nonneg _ _ _ hf _ w _ p he⟩

/-- The deterministic whole-state part of OM1.8, with a stochastic or
noise-free reference on the same ordinary activity-floor domain. The writer
norm includes all members and every II/III/trace/activity coordinate. -/
theorem group_corridor
    (F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floorE : FloorOnly E) (floorF : FloorOnly F) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∀ d0 b L Δ R : ℝ, 0 ≤ d0 → 0 ≤ b → 0 ≤ L → 0 ≤ Δ →
    ‖groupState E 0 ω - groupState F 0 ω‖ ≤ d0 →
    ∀ m : ℝ → ℝ, IntervalIntegrable m volume 0 H →
    (∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ), m s) ≤ Δ) →
    (∀ t : HorizonTime H, ‖groupState E ⟨t, t.property.1⟩ ω -
        groupState F ⟨t, t.property.1⟩ ω‖ ≤ R →
      ‖groupWriter E ω t - groupWriter F ω t‖ ≤
        L * ‖groupState E ⟨t, t.property.1⟩ ω - groupState F ⟨t, t.property.1⟩ ω‖ + m t) →
    (∀ T : HorizonTime H, (∀ s : HorizonTime H, s ≤ T →
      ‖groupState E ⟨s, s.property.1⟩ ω - groupState F ⟨s, s.property.1⟩ ω‖ ≤ R) →
      ∀ s : HorizonTime H, s ≤ T →
        ‖groupInnovation E ⟨s, s.property.1⟩ ω -
          groupInnovation F ⟨s, s.property.1⟩ ω‖ ≤ b) →
    2 * (d0 + b + Δ) * Real.exp (2 * L * H) < R →
    ∀ t : ℝ≥0, t ≤ H →
      ‖groupState E t ω - groupState F t ω‖ ≤ 2 * (d0 + b + Δ) * Real.exp (2 * L * H) ∧
      ‖groupState E t ω - groupState F t ω‖ < R := by
  filter_upwards [group_representation E floorE H, group_representation F floorF H]
    with ω hE hF d0 b L Δ R hd0 hb hL hΔ hstart m hm hbudget hlocal hdriver hclose
  obtain ⟨hf, w, p, hw, hx⟩ := hE
  obtain ⟨hg, v, q, hv, hy⟩ := hF
  have hzero : ‖groupPath E H ω ⟨0, le_rfl, H.coe_nonneg⟩-
      groupPath F H ω ⟨0, le_rfl, H.coe_nonneg⟩‖ < R := by
    have he : 1 ≤ Real.exp (2 * L * H) := Real.one_le_exp (by positivity)
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * (d0 + b + Δ) by positivity)
    change ‖groupState E 0 ω - groupState F 0 ω‖ < R
    exact hstart.trans_lt (by nlinarith)
  have hc := normal_corridor_closed H.coe_nonneg _ _ _ _ hf hg
    (groupState E 0 ω) (groupState F 0 ω) w v (groupPath E H ω) (groupPath F H ω)
    p q hx hy hd0 hb hL hΔ hstart (by
      intro T hp s hs
      rw [hw, hv]
      exact hdriver T hp s hs) m hm hbudget hlocal hzero hclose
  intro t ht
  exact hc ⟨t, t.coe_nonneg, ht⟩

end
end MindFormal.A678NativeEncounter
