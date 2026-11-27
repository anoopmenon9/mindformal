import MindFormal.Run.CountableContinuationRepair.Conditions
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

structure NativeRealization (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (ω : Ω) where
  integrable : IntervalIntegrable (nativeWriter E a ω) volume 0 H
  driver : C(HorizonTime H, Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)
  normal : NormalPath H.coe_nonneg (E.normal.range a).lower (E.normal.range a).upper
    (onHorizon (H := H) (nativePath E a ω))
  innovation : ∀ t c, driver t c = CompleteProjection.coordinateInnovation E a c ⟨t, t.property.1⟩ ω
  equation : ∀ t, onHorizon (H := H) (nativePath E a ω) t =
    forcingInput H.coe_nonneg (nativeWriter E a ω) integrable
      (E.observed.path a 0 ω) driver t + normal.correction t

theorem native_realization : ∀ᵐ ω ∂μ, Nonempty (NativeRealization E a H ω) := by
  filter_upwards [native_representation E a H] with ω ⟨hf, w, p, hw, hx⟩
  exact ⟨⟨hf, w, p, hw, hx⟩⟩

/-- Pathwise closure extracted for a single shared enclosure bill. The
stopped innovations are supplied by the original-row battery below. -/
theorem CorridorControl.tube_on_noise (C : CorridorControl E a H) (ω : Ω)
    (hω : ω ∈ C.enclosure) (P : NativeRealization E a H ω)
    (hnoise : ∀ c (t : ℝ≥0), t ≤ H →
      |CompleteProjection.coordinateInnovation E a c
        (stopTime (exitTime C.reference.displacement C.radius ω) t) ω| < C.allowance c) :
    C.Tube ω := by
  let R := C.reference
  let r := C.radius
  let b := C.allowance
  let d0 := C.d0
  let L := C.L
  let Δ := C.mismatch
  let m := C.forcing
  have hd0 := C.d0_nonneg
  have hL := C.L_nonneg
  have hΔ := C.mismatch_nonneg
  have hclose := C.close
  have hstart := C.start
  have hmint := C.forcing_integrable
  have hbudget := C.forcing_budget
  have hlocal := C.writer
  have hf := P.integrable
  let w := P.driver
  let p := P.normal
  have hw := P.innovation
  have hx := P.equation
  have hc (v : Ω) : Continuous fun t ↦ R.displacement t v :=
    (E.observed.continuous a v).sub (R.path v).continuous
  let x := onHorizon (H := H) (nativePath E a ω)
  let y := onHorizon (H := H) (R.path ω)
  let τ := exitTime R.displacement r ω
  have hinit := hstart ω (hω)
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
      hd0 (norm_nonneg b) hL hΔ hinit T hwbound (m ω) (hmint ω (hω))
      (hbudget ω (hω)) (fun s hs ↦ by
        simpa only [x, y, Reference.displacement, onHorizon, nativePath, ContinuousMap.coe_mk] using hlocal ω (hω) s (hinside s hs)) T le_rfl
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
  have hpoint (t : ℝ≥0) (ht : t ≤ H) :
      ‖E.observed.path a t ω - R.path ω t‖ ≤ C.error := by
    let T : HorizonTime H := ⟨t, t.coe_nonneg, by exact_mod_cast ht⟩
    have hT : horizonNNReal T = t := rfl
    exact hprefix T (by rw [hT]; exact (WithTop.coe_le_coe.mpr ht).trans hnoexit.le)
  exact ⟨hnoexit, hpoint, fun t ht c ↦
    (norm_le_pi_norm (E.observed.path a t ω - R.path ω t) c).trans (hpoint t ht)⟩

/-- One preparation/input enclosure bill for any finite family, plus every
original coordinate price. No independence between cases is needed. -/
theorem finite_native_common [Countable J] {Case : Type*} [Fintype Case]
    (E : Case → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (member : Case → A) (H : ℝ≥0) (C : ∀ k, CorridorControl (E k) (member k) H)
    (cap : Set Ω) (hm : MeasurableSet cap) {ε : ℝ} (hp : 1 - ε ≤ μ.real cap)
    (hcap : ∀ k, cap ⊆ (C k).enclosure) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (ε + ∑ k, ∑ c, rowPrice ((C k).allowance c)
        ((C k).rowBound c ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, ω ∈ (C k).enclosure ∧ (C k).Tube ω ∧
        ∀ α, (C k).Protected ω α := by
  let K := (k : Case) × Coord (N := N) (n := n) (V := V) (Λ := Λ) (member k)
  let τ (k : Case) := exitTime (C k).reference.displacement (C k).radius
  have hτ (k : Case) : IsStoppingTime ℱ (τ k) :=
    isStoppingTime_exitTime ((E k).observed.adapted (member k) |>.sub (C k).reference.adapted)
      (fun ω ↦ ((E k).observed.continuous (member k) ω).sub ((C k).reference.path ω).continuous) _
  have hrep : ∀ᵐ ω ∂μ, ∀ k, Nonempty (NativeRealization (E k) (member k) H ω) :=
    ae_all_iff.mpr fun _ ↦ native_realization
  let bad (z : K) := {ω | (∃ t ≤ H, (C z.1).allowance z.2 ≤
    |CompleteProjection.stoppedInnovation (E z.1) (member z.1) (coordinateWeight z.2) (τ z.1) t ω|) ∧
    CompleteProjection.stoppedBracket (E z.1) (member z.1) (coordinateWeight z.2) H (τ z.1) ω ≤
      ENNReal.ofReal ((C z.1).rowBound z.2 ^ 2 * (H : ℝ))}
  let price (z : K) := rowPrice ((C z.1).allowance z.2) ((C z.1).rowBound z.2 ^ 2 * (H : ℝ))
  have hb (z : K) : μ.real (bad z) ≤ price z :=
    CompleteProjection.stopped_tail (E z.1) (member z.1) (coordinateWeight z.2) H (τ z.1) (hτ z.1)
      (mul_nonneg (sq_nonneg _) H.coe_nonneg) ((C z.1).allowance_pos z.2)
  obtain ⟨good, hgm, hgc, hg, hmass⟩ := finite_certificate_event μ cap hm hp bad price hb hrep
  refine ⟨good, hgm, hgc, ?_, ?_⟩
  · simpa only [price, K, Fintype.sum_sigma] using hmass
  · intro ω hω k
    have he : ω ∈ (C k).enclosure := hcap k (hgc hω)
    have hn : ∀ c (t : ℝ≥0), t ≤ H →
        |CompleteProjection.coordinateInnovation (E k) (member k) c (stopTime (τ k ω) t) ω| <
          (C k).allowance c := by
      intro c t ht
      by_contra hbad
      apply (hg ω hω).2 ⟨k,c⟩
      refine ⟨⟨t, ht, ?_⟩, ?_⟩
      · simpa only [CompleteProjection.stoppedInnovation, coordinate_innovation] using le_of_not_gt hbad
      · exact local_bracket (E k) (member k) H (C k).reference.displacement
          (fun v ↦ ((E k).observed.continuous (member k) v).sub ((C k).reference.path v).continuous)
          (C k).radius ω c ((C k).rowBound c) fun s hs hinside ↦ (C k).row ω he s hs hinside c
    have ht := (C k).tube_on_noise ω he (Classical.choice ((hg ω hω).1 k)) hn
    exact ⟨he, ht, ht.protected⟩

end
end MindFormal.CountableContinuationRepair
