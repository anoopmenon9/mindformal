import MindFormal.Run.CountableContinuationRepair.Rows
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

def horizonNNReal {H : ℝ≥0} (t : HorizonTime H) : ℝ≥0 := ⟨t, t.property.1⟩

def corridorError (H : ℝ≥0) (d0 dw L Δ : ℝ) : ℝ :=
  2 * (d0 + dw + Δ) * Real.exp (2 * L * (H : ℝ))

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

variable {E} in
def Reference.displacement {a : A} {H : ℝ≥0} (R : Reference E a H) (t : ℝ≥0) (ω : Ω) :=
  E.observed.path a t ω - R.path ω t

/-- Coefficients to original-row brackets, a measurable native event,
first-exit exclusion, and the complete continuing-learning corridor. Both
writers, all values and traces, native focus and causal returns stay in E. -/
theorem corridor_event (a : A) (H : ℝ≥0) (R : Reference E a H)
    (r : ℝ≥0) (b G : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)
    (hb : ∀ c, 0 < b c) {d0 L Δ ε : ℝ} (hd0 : 0 ≤ d0) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (m : Ω → ℝ → ℝ)
    (hmint : ∀ ω ∈ enclosure, IntervalIntegrable (m ω) volume 0 H)
    (hbudget : ∀ ω ∈ enclosure, ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ), m ω s) ≤ Δ)
    (hstart : ∀ ω ∈ enclosure, ‖E.observed.path a 0 ω - R.path ω 0‖ ≤ d0)
    (hlocal : ∀ ω ∈ enclosure, ∀ t : HorizonTime H,
      ‖R.displacement ⟨(t : ℝ), t.property.1⟩ ω‖ ≤ r →
      ‖nativeWriter E a ω t - R.writer ω t‖ ≤ L * ‖R.displacement ⟨(t : ℝ), t.property.1⟩ ω‖ + m ω t)
    (hrow : ∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H, ‖R.displacement t ω‖ ≤ r → ∀ c,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G c ^ 2))
    (hclose : corridorError H d0 ‖b‖ L Δ < r) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice (b c) (G c ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good,
        (H : WithTop ℝ≥0) < exitTime R.displacement r ω ∧
        ∀ t ≤ H, ‖E.observed.path a t ω - R.path ω t‖ ≤ corridorError H d0 ‖b‖ L Δ ∧
          ∀ c, |E.observed.path a t ω c - R.path ω t c| ≤ corridorError H d0 ‖b‖ L Δ := by
  have had : StronglyAdapted ℱ R.displacement := E.observed.adapted a |>.sub R.adapted
  have hc (ω : Ω) : Continuous fun t ↦ R.displacement t ω :=
    (E.observed.continuous a ω).sub (R.path ω).continuous
  obtain ⟨good, hgm, hge, hmass, hg⟩ := local_battery E a H R.displacement had hc r b G hb
    enclosure hm he hrow (native_representation E a H)
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω
  obtain ⟨⟨hf, w, p, hw, hx⟩, hnoise⟩ := hg ω hω
  let x := onHorizon (H := H) (nativePath E a ω)
  let y := onHorizon (H := H) (R.path ω)
  let τ := exitTime R.displacement r ω
  have hinit := hstart ω (hge hω)
  have hzero : ‖E.observed.path a 0 ω - R.path ω 0‖ < r := by
    have hex : 1 ≤ Real.exp (2 * L * (H : ℝ)) := Real.one_le_exp (by positivity)
    have hh := mul_le_mul_of_nonneg_left hex (show 0 ≤ 2 * (d0 + ‖b‖ + Δ) by positivity)
    unfold corridorError at hclose
    exact hinit.trans_lt (by nlinarith [norm_nonneg b])
  have hprefix (T : HorizonTime H) (hT : (horizonNNReal T : WithTop ℝ≥0) ≤ τ) :
      ‖x T - y T‖ ≤ corridorError H d0 ‖b‖ L Δ := by
    have hinside (s : HorizonTime H) (hs : s ≤ T) : ‖R.displacement (⟨(s : ℝ), s.property.1⟩ : ℝ≥0) ω‖ ≤ r := by
      by_cases hz : (⟨(s : ℝ), s.property.1⟩ : ℝ≥0) = 0
      · rw [hz]
        exact hzero.le
      · exact norm_le_of_le_exitTime (hc ω) (pos_iff_ne_zero.mpr hz)
          ((WithTop.coe_le_coe.mpr (by exact_mod_cast hs)).trans hT)
    have hwbound (s : HorizonTime H) (hs : s ≤ T) : ‖w s - (0 : C(HorizonTime H,
        Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)) s‖ ≤ ‖b‖ := by
      rw [ContinuousMap.zero_apply, sub_zero]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg b)).mpr
      intro c
      have ht : (horizonNNReal s : WithTop ℝ≥0) ≤ τ :=
        (WithTop.coe_le_coe.mpr (by exact_mod_cast hs)).trans hT
      have hn := hnoise c (⟨(s : ℝ), s.property.1⟩ : ℝ≥0) (by exact_mod_cast s.property.2)
      change |CompleteProjection.coordinateInnovation E a c (stopTime τ (horizonNNReal s)) ω| < b c at hn
      rw [stopTime_of_le ht] at hn
      rw [hw]
      exact hn.le.trans ((le_abs_self (b c)).trans (norm_le_pi_norm b c))
    have hh := normal_corridor_prefix H.coe_nonneg (E.normal.range a).lower
      (E.normal.range a).upper (nativeWriter E a ω) (R.writer ω) hf (R.integrable ω)
      (E.observed.path a 0 ω) (R.path ω 0) w 0 x y p (R.normal ω) hx
      (fun t ↦ by simpa [forcingInput, horizonPrimitive, y, onHorizon, Reference.writer] using R.equation ω t)
      hd0 (norm_nonneg b) hL hΔ hinit T hwbound (m ω) (hmint ω (hge hω))
      (hbudget ω (hge hω)) (fun s hs ↦ by
        simpa only [x, y, Reference.displacement, onHorizon, nativePath, ContinuousMap.coe_mk] using hlocal ω (hge hω) s (hinside s hs)) T le_rfl
    apply hh.trans
    unfold corridorError
    gcongr
    exact T.property.2
  have hnoexit : (H : WithTop ℝ≥0) < τ := by
    apply lt_of_not_ge
    intro hex
    cases hτ : τ with
    | top => exact (WithTop.coe_lt_top H).not_ge (hτ ▸ hex)
    | coe u =>
      have huH : u ≤ H := WithTop.coe_le_coe.mp (by simpa only [hτ] using hex)
      have huτ : (u : WithTop ℝ≥0) ≤ exitTime R.displacement r ω := by
        change (u : WithTop ℝ≥0) ≤ τ
        rw [hτ]
      obtain ⟨s, hsu, hsR⟩ := (exitTime_le_iff (hc ω) u).mp (show τ ≤ (u : WithTop ℝ≥0) by rw [hτ])
      have hus : u ≤ s := by
        have hh := (exitTime_le_iff (hc ω) s).mpr ⟨s, le_rfl, hsR⟩
        change τ ≤ (s : WithTop ℝ≥0) at hh
        exact WithTop.coe_le_coe.mp (by simpa only [hτ] using hh)
      have hsu' : s = u := le_antisymm hsu hus
      subst s
      let T : HorizonTime H := ⟨u, u.coe_nonneg, by exact_mod_cast huH⟩
      have hTu : horizonNNReal T = u := rfl
      have hh := hprefix T (by rw [hTu, hτ])
      change ‖E.observed.path a ⟨u, u.coe_nonneg⟩ ω - R.path ω ⟨u, u.coe_nonneg⟩‖ ≤ _ at hh
      exact (not_lt_of_ge hsR) (hh.trans_lt hclose)
  refine ⟨hnoexit, ?_⟩
  intro t ht
  let T : HorizonTime H := ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩
  have hT : horizonNNReal T = t := rfl
  have hh := hprefix T (by rw [hT]; exact (WithTop.coe_le_coe.mpr ht).trans hnoexit.le)
  refine ⟨hh, fun c ↦ (norm_le_pi_norm (E.observed.path a t ω - R.path ω t) c).trans hh⟩

end
end MindFormal.CountableContinuationRepair
