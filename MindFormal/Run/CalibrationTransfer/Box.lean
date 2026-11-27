import MindFormal.Run.CalibrationTransfer.Coordinates
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set Filter ItoFiltration
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

abbrev WriterIndex (C : Type*) (n : ℕ) (V Λ : Type*) := CoordinateIndex C n V Λ

def IsLive {C V Λ : Type*} {n : ℕ} : CoordinateIndex C n V Λ → Prop
  | .inr (.inr (.inr _)) => False
  | _ => True

def IsWriter {C V Λ : Type*} {n : ℕ} : CoordinateIndex C n V Λ → Prop
  | .inl _ => True
  | .inr (.inr (.inl _)) => True
  | _ => False

def boxScale {C V Λ : Type*} {n : ℕ} (X W v : ℝ) : CoordinateIndex C n V Λ → ℝ
  | .inl _ => W
  | .inr (.inl _) => X
  | .inr (.inr (.inl _)) => v
  | .inr (.inr (.inr _)) => 1

def InCertificateBox {C V Λ : Type*} {n : ℕ} (X W v R : ℝ)
    (s : MindState C n V Λ) : Prop :=
  (∀ i, mindActivity s i ≤ X) ∧ (∀ i j, |s (.inl (i, j))| ≤ W) ∧
    (∀ i b τ, |s (.inr (.inr (.inl (i, b, τ))))| ≤ v) ∧
      ∀ i l, mindTrace s i l ≤ R

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Traces are controlled by D4, so they are not extra stopped noisy writers. -/
def boxController (a : A) (X W v : ℝ) (t : ℝ≥0) (ω : Ω)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : ℝ :=
  if IsLive c then E.observed.path a t ω c / boxScale X W v c else 0

/-- Only primitive input, coefficient, stopped-energy and entering-bank data
are fields. The successful event, state enclosure and first-exit exclusion
are conclusions in Event.lean. Bounds quantify over all admitted focus modes. -/
structure CertificateData (a : A) (H : ℝ≥0) where
  (X W v R : ℝ)
  X_pos : 0 < X
  W_pos : 0 < W
  v_pos : 0 < v
  trace_cap : X ≤ R
  (allowance cap drift : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
  allowance_pos : ∀ c, 0 < allowance c
  cap_nonneg : ∀ c, 0 ≤ cap c
  trace_cap_zero : ∀ i l, cap (.inr (.inr (.inr (i, l)))) = 0
  drift_nonneg : ∀ c, IsWriter c → 0 ≤ drift c
  energy : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ≥0 → ℝ≥0∞
  energy_budget : ∀ c, (∫⁻ t in Ioc 0 H, energy c t
    ∂MathFin.ItoIntegralL2.timeMeasure) ≤ ENNReal.ofReal (cap c)
  inputs : ℝ≥0 → Set (Fin (N a) → ℝ)
  stream : Set Ω
  stream_measurable : MeasurableSet stream
  failure : ℝ
  stream_mass : 1 - failure ≤ μ.real stream
  input_envelope : ∀ ω ∈ stream, ∀ t ≤ H, E.observed.input t ω a ∈ inputs t
  trace_start : ∀ ω ∈ stream, ∀ i l, mindTrace (E.observed.path a 0 ω) i l ≤ R
  activity_close : ∀ ω ∈ stream, ∀ i,
    max (activity E.observed a 0 ω i) (1 - (E.observed.member a).activity.g) +
      4 * allowance (.inr (.inl i)) < X
  writer_close : ∀ ω ∈ stream, ∀ c, IsWriter c →
    |E.observed.path a 0 ω c| + reflectionFactor ((E.normal.range a).lower c)
      ((E.normal.range a).upper c) * ((H : ℝ) * drift c + allowance c) < boxScale X W v c
  drift_bound : ∀ t ≤ H, ∀ s, PhysicalMindState s → InCertificateBox X W v R s →
    ∀ u ∈ inputs t, 0 ≤ u → ∀ q : Fin (N a) → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ c, IsWriter c → |assembledDrift (E.observed.member a).drift u q s c| ≤ drift c
  energy_bound : ∀ t ≤ H, ∀ s, PhysicalMindState s → InCertificateBox X W v R s →
    ∀ u ∈ inputs t, 0 ≤ u → ∀ q : Fin (N a) → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ c, ∑' j, ‖(E.observed.member a).amplitude (s, u, q) c j‖ₑ ^ 2 ≤ energy c t

namespace CertificateData
variable {E} {a : A} {H : ℝ≥0} (C : CertificateData E a H)

def controller := boxController E a C.X C.W C.v

def stop : Ω → WithTop ℝ≥0 := exitTime C.controller 1

theorem scale_pos (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    0 < boxScale C.X C.W C.v c := by
  rcases c with ij | i | ibτ | il
  · exact C.W_pos
  · exact C.X_pos
  · exact C.v_pos
  · norm_num [boxScale]

theorem controller_continuous (ω : Ω) : Continuous fun t ↦ C.controller t ω := by
  apply continuous_pi
  intro c
  by_cases hc : IsLive c
  · exact (((continuous_apply c).comp (E.observed.continuous a ω)).div_const
      (boxScale C.X C.W C.v c)).congr (fun t ↦ by simp [controller, boxController, hc])
  · simpa only [controller, boxController, hc, ite_false] using
      (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ))

theorem stop_stopping : IsStoppingTime ℱ C.stop := by
  apply isStoppingTime_exitTime
  · intro t
    have hm (c) : Measurable[ℱ t] (fun ω ↦ C.controller t ω c) := by
      by_cases hc : IsLive c
      · simpa only [controller, boxController, hc, ite_true, Function.comp_def] using
          (((measurable_pi_apply c).comp (E.observed.adapted a t).measurable).div_const
            (boxScale C.X C.W C.v c))
      · simp only [controller, boxController, hc, ite_false]
        exact measurable_const
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_pi_iff.mpr hm).stronglyMeasurable
  · exact C.controller_continuous

theorem initial_live {ω : Ω} (hω : ω ∈ C.stream) (G : NativeGeometry E a H ω)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (hc : IsLive c) :
    |E.observed.path a 0 ω c| < boxScale C.X C.W C.v c := by
  have hw (c) (h : IsWriter c) := C.writer_close ω hω c h
  have hn (c) (h : IsWriter c) : 0 ≤ reflectionFactor ((E.normal.range a).lower c)
      ((E.normal.range a).upper c) * ((H : ℝ) * C.drift c + C.allowance c) :=
    mul_nonneg (reflectionFactor_nonneg _ _)
      (add_nonneg (mul_nonneg H.coe_nonneg (C.drift_nonneg c h)) (C.allowance_pos c).le)
  rcases c with ij | i | ibτ | il
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (hn (.inl ij) trivial))
      (hw (.inl ij) trivial)
  · change |activity E.observed a 0 ω i| < C.X
    have hx0 : 0 ≤ activity E.observed a 0 ω i := (G.physical 0).1 i
    rw [abs_of_nonneg hx0]
    have h := C.activity_close ω hω i
    have hmax := le_max_left (activity E.observed a 0 ω i)
      (1 - (E.observed.member a).activity.g)
    linarith [C.allowance_pos (.inr (.inl i))]
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (hn (.inr (.inr (.inl ibτ))) trivial))
      (hw (.inr (.inr (.inl ibτ))) trivial)
  · exact hc.elim

theorem initial_norm {ω : Ω} (hω : ω ∈ C.stream) (G : NativeGeometry E a H ω) :
    ‖C.controller 0 ω‖ < 1 := by
  apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
  intro c
  by_cases hc : IsLive c
  · simpa only [controller, boxController, hc, ite_true, Real.norm_eq_abs, abs_div,
      abs_of_pos (C.scale_pos c)] using (div_lt_one (C.scale_pos c)).mpr (C.initial_live hω G c hc)
  · simp [controller, boxController, hc]

theorem live_before_stop {ω : Ω} (hω : ω ∈ C.stream) (G : NativeGeometry E a H ω)
    {t : ℝ≥0} (ht : t ≤ stopTime (C.stop ω) H)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (hc : IsLive c) :
    |E.observed.path a t ω c| ≤ boxScale C.X C.W C.v c := by
  have hn := norm_le_before_boundedExit (R := 1) (H := H)
    (C.controller_continuous ω) (C.initial_norm hω G).le ht
  have hh := (norm_le_pi_norm (C.controller t ω) c).trans hn
  change |C.controller t ω c| ≤ 1 at hh
  simpa only [controller, boxController, hc, ite_true, abs_div, abs_of_pos (C.scale_pos c),
    div_le_one (C.scale_pos c)] using hh

theorem box_before_stop {ω : Ω} (hω : ω ∈ C.stream) (G : NativeGeometry E a H ω)
    {t : ℝ≥0} (ht : t ≤ stopTime (C.stop ω) H) :
    InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (le_abs_self _).trans (C.live_before_stop hω G ht (.inr (.inl i)) trivial)
  · intro i j
    exact C.live_before_stop hω G ht (.inl (i, j)) trivial
  · intro i b τ
    exact C.live_before_stop hω G ht (.inr (.inr (.inl (i, b, τ)))) trivial
  · intro i l
    apply G.trace_upper E i l t (C.trace_start ω hω i l)
    intro s hs
    exact ((le_abs_self _).trans
      (C.live_before_stop hω G (hs.trans ht) (.inr (.inl i)) trivial)).trans C.trace_cap

end CertificateData
end
end MindFormal.CalibrationTransfer
