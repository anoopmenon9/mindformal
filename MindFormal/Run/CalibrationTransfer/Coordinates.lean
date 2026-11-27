import MindFormal.Run.CountableScopeRepair.CompleteVariation
import MindFormal.Run.GivenHistoryDynamics.Trace
import MindFormal.Tools.CalibrationTransfer.Envelope
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set Filter
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The literal coordinate at the original time, restricted to a horizon. -/
def nativeCoordinate (a : A) (H : ℝ≥0) (ω : Ω)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : C(HorizonTime (H : ℝ), ℝ) :=
  ⟨fun t ↦ E.observed.path a t.val.toNNReal ω c,
    ((continuous_apply c).comp (E.observed.continuous a ω)).comp
      (continuous_real_toNNReal.comp continuous_subtype_val)⟩

/-- These are derived properties of the complete history, including both
normal pushes. They will be placed on the common event by a null-set removal. -/
structure NativeGeometry (a : A) (H : ℝ≥0) (ω : Ω) where
  noise : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → C(HorizonTime (H : ℝ), ℝ)
  noise_actual : ∀ c t, noise c t =
    CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t.val.toNNReal ω
  noise_zero : ∀ c, noise c ⟨0, le_rfl, H.coe_nonneg⟩ = 0
  dynamics : ∀ c, NormalDynamics H.coe_nonneg ((E.normal.range a).lower c)
    ((E.normal.range a).upper c) (nativeCoordinate E a H ω c) (noise c)
      (fun s ↦ writer E a ω s.toNNReal c)
  physical : ∀ t, PhysicalMindState (E.observed.path a t ω)
  traces : ∀ j l (t : ℝ≥0),
    mindTrace (E.observed.path a t ω) j l =
      Real.exp (-(E.observed.member a).rate l * t) * mindTrace (E.observed.path a 0 ω) j l +
      (E.observed.member a).rate l * ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(E.observed.member a).rate l * ((t : ℝ) - s)) *
          mindActivity (state E.observed a ω s) j

/-- Normal geometry and the original coordinate martingale are extracted
from the supplied native equations. No finite original-source restriction,
new native solver, successful event or enclosure is supplied. -/
theorem native_geometry [Countable J] (a : A) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, Nonempty (NativeGeometry E a H ω) := by
  filter_upwards [coordinate_dynamics E, E.equations.coverage, innovation_continuous E,
    ae_all_iff.mpr (CountableScopeRepair.CompleteProjection.window_innovation E),
    E.normal.zero, E.normal.net,
    E.normal.lower_monotone, E.normal.upper_monotone, E.normal.physical_range,
    E.normal.lower_absent, E.normal.upper_absent, E.normal.lower_support,
    E.normal.upper_support, E.observed.physical, GivenHistoryDynamics.trace_convolution E]
      with ω he hc hi hw hz hn hl hu hr hla hua hls hus hp htr
  obtain ⟨k, hk⟩ := hc H
  let w := fun c ↦ (⟨fun t : HorizonTime (H : ℝ) ↦ innovation E k a c ω t,
    (hi k a c).comp continuous_subtype_val⟩ : C(HorizonTime (H : ℝ), ℝ))
  have hwa (c) (t : HorizonTime (H : ℝ)) :
      w c t = CountableScopeRepair.CompleteProjection.coordinateInnovation
        E a c t.val.toNNReal ω := by
    have htH : t.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr t.property.2
    have htK := htH.trans (hk.trans ((E.equations.window k).time_le ω))
    have hh := hw k a t.val.toNNReal htK c
    rw [min_eq_left (htH.trans hk)] at hh
    simpa only [w, innovation, ContinuousMap.coe_mk] using hh.symm
  have hp0 : E.observed.push a 0 ω = 0 := by
    rw [hn a 0, (hz a).1, (hz a).2, sub_self]
  have hw0 (c) : w c ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    rw [hwa]
    simp [CountableScopeRepair.CompleteProjection.coordinateInnovation, hp0]
  refine ⟨⟨w, hwa, hw0, ?_, hp a, htr a⟩⟩
  intro c
  let lp : C(HorizonTime (H : ℝ), ℝ) :=
    ⟨fun t ↦ E.normal.lower a t.val.toNNReal ω c,
      ((continuous_apply c).comp (E.normal.lower_continuous a ω)).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  let up : C(HorizonTime (H : ℝ), ℝ) :=
    ⟨fun t ↦ E.normal.upper a t.val.toNNReal ω c,
      ((continuous_apply c).comp (E.normal.upper_continuous a ω)).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  refine ⟨lp, up, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (he k a H hk c).1, ?_⟩
  · intro s t hst
    exact hl a c (Real.toNNReal_mono hst)
  · intro s t hst
    exact hu a c (Real.toNNReal_mono hst)
  · intro b hb t
    exact (hr a t.val.toNNReal c).1 b hb
  · intro b hb t
    exact (hr a t.val.toNNReal c).2 b hb
  · intro h
    ext t
    exact hla a c h _
  · intro h
    ext t
    exact hua a c h _
  · intro b hb s t hst hab
    apply hls a c b hb s.val.toNNReal t.val.toNNReal (Real.toNNReal_mono hst)
    intro u hu
    let uH : HorizonTime (H : ℝ) :=
      ⟨u, u.coe_nonneg, (show (u : ℝ) ≤ t.val.toNNReal from hu.2).trans
        ((Real.coe_toNNReal _ t.property.1).le.trans t.property.2)⟩
    have hs : s ≤ uH := by
      change (s : ℝ) ≤ u
      have h : (s.val.toNNReal : ℝ) ≤ u := by exact_mod_cast hu.1
      simpa only [Real.coe_toNNReal _ s.property.1] using h
    have ht : uH ≤ t := by
      change (u : ℝ) ≤ t
      have h : (u : ℝ) ≤ t.val.toNNReal := by exact_mod_cast hu.2
      simpa only [Real.coe_toNNReal _ t.property.1] using h
    simpa only [uH, nativeCoordinate, ContinuousMap.coe_mk, Real.toNNReal_coe] using hab uH ⟨hs, ht⟩
  · intro b hb s t hst hab
    apply hus a c b hb s.val.toNNReal t.val.toNNReal (Real.toNNReal_mono hst)
    intro u hu
    let uH : HorizonTime (H : ℝ) :=
      ⟨u, u.coe_nonneg, (show (u : ℝ) ≤ t.val.toNNReal from hu.2).trans
        ((Real.coe_toNNReal _ t.property.1).le.trans t.property.2)⟩
    have hs : s ≤ uH := by
      change (s : ℝ) ≤ u
      have h : (s.val.toNNReal : ℝ) ≤ u := by exact_mod_cast hu.1
      simpa only [Real.coe_toNNReal _ s.property.1] using h
    have ht : uH ≤ t := by
      change (u : ℝ) ≤ t
      have h : (u : ℝ) ≤ t.val.toNNReal := by exact_mod_cast hu.2
      simpa only [Real.coe_toNNReal _ t.property.1] using h
    simpa only [uH, nativeCoordinate, ContinuousMap.coe_mk, Real.toNNReal_coe] using hab uH ⟨hs, ht⟩
  · intro t
    have htH : t.val.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr t.property.2
    have hh := (he k a H hk c).2 t.val.toNNReal htH
    rw [hn a t.val.toNNReal] at hh
    rw [Real.coe_toNNReal _ t.property.1] at hh
    simpa only [nativeCoordinate, ContinuousMap.coe_mk, w, lp, up, Real.toNNReal_zero,
      hw0, sub_zero, Pi.sub_apply, add_right_comm] using hh

/-- The one-sided activity estimate used to close the proposed box. All
normal faces remain present in the derived dynamics. -/
theorem NativeGeometry.activity_upper {a : A} {H : ℝ≥0} {ω : Ω}
    (G : NativeGeometry E a H ω) (i : Fin (N a)) {b : ℝ} (hb : 0 ≤ b)
    (t : HorizonTime (H : ℝ))
    (hw : ∀ s, s ≤ t → |G.noise (.inr (.inl i)) s| ≤ b) :
    activity E.observed a t.val.toNNReal ω i ≤
      max (activity E.observed a 0 ω i) (1 - (E.observed.member a).activity.g) + 2 * b := by
  let M := max (activity E.observed a 0 ω i) (1 - (E.observed.member a).activity.g)
  apply normal_activity_upper H.coe_nonneg (G.dynamics (.inr (.inl i))) hb
    (by
      simp [nativeCoordinate, activity, mindActivity]) t
    (by simpa only [G.noise_zero, sub_zero] using hw)
  intro s _ hMs
  have htarget := (assembledTarget_bounds (E.observed.member a).drift
    (E.observed.input s.val.toNNReal ω a) (E.observed.rawMode s.val.toNNReal ω a)
      (E.observed.path a s.val.toNNReal ω) i).2
  have hmax : 1 - (E.observed.member a).activity.g ≤ M := le_max_right _ _
  change (E.observed.member a).activity.ν *
    (target E.observed a s.val.toNNReal ω i -
      activity E.observed a s.val.toNNReal ω i) ≤ 0
  apply mul_nonpos_of_nonneg_of_nonpos (E.observed.member a).activity.ν_pos.le
  change M ≤ activity E.observed a s.val.toNNReal ω i at hMs
  change target E.observed a s.val.toNNReal ω i <
    1 - (E.observed.member a).activity.g at htarget
  linarith

/-- D4 bounds every trace by its entering bound and the activity envelope.
Trace control is derived from its actual convolution, not a new exit premise. -/
theorem NativeGeometry.trace_upper {a : A} {H : ℝ≥0} {ω : Ω}
    (G : NativeGeometry E a H ω) (j : Fin (N a)) (l : Λ a) (t : ℝ≥0)
    {R : ℝ} (hstart : mindTrace (E.observed.path a 0 ω) j l ≤ R)
    (hx : ∀ s ≤ t, activity E.observed a s ω j ≤ R) :
    mindTrace (E.observed.path a t ω) j l ≤ R := by
  let x : ℝ → ℝ := fun s ↦ activity E.observed a s.toNNReal ω j
  have hxc : Continuous x := (activity_continuous E.observed a ω j).comp continuous_real_toNNReal
  have hb := (expConv_bounds ((E.admitted a).rate_positive l) t.coe_nonneg
    ((G.physical 0).2 j l) (hxc.intervalIntegrable 0 t)
    (fun s _ ↦ (G.physical s.toNNReal).1 j)
    (fun s hs ↦ hx s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2))).2
  rw [max_eq_right hstart] at hb
  have he : mindTrace (E.observed.path a t ω) j l =
      expConv ((E.observed.member a).rate l) (mindTrace (E.observed.path a 0 ω) j l) x t := by
    rw [G.traces j l t, expConv_eq]
    rfl
  rwa [← he] at hb

end
end MindFormal.CalibrationTransfer
