/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.Coefficients
import MindFormal.Run.CalibrationTransfer.Coordinates
import MindFormal.Tools.StoppedNeighbourhood

/-! Artificial probe boxes retain signed links and impose no physical activity cap. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open ItoFiltration
open scoped NNReal BigOperators ENNReal

abbrev ProbeIndex (C : Type*) := (C × C) ⊕ C

def probeIndex {C V Λ : Type*} {n : ℕ} : ProbeIndex C → CoordinateIndex C n V Λ
  | .inl ij => .inl ij
  | .inr i => .inr (.inl i)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Only source coefficients, entering-bank data, proposed faces and original
loading bounds are supplied. No state corridor, raw-input enclosure, successful
noise event or awareness probability is a field. -/
structure ProbeData (a : A) (H : ℝ≥0) where
  coefficients : RecallCoefficients (E.observed.member a).drift
  Wstar : Fin (N a) → Fin (N a) → ℝ
  xstar : Fin (N a) → ℝ
  rstar : Fin (N a) → Λ a → ℝ
  drive : Fin (N a) → ℝ
  xstar_nonneg : ∀ i, 0 ≤ xstar i
  rstar_nonneg : ∀ i l, 0 ≤ rstar i l
  input : ∀ t ≤ H, ∀ ω, E.observed.input t ω a = drive
  attention : ∀ z, (E.observed.member a).reads.attention z = 0
  output : ∀ z, (E.observed.member a).reads.output z = 0
  attentionBar : 0 < (E.observed.member a).reads.attentionBar
  actionBar : 0 < (E.observed.member a).reads.actionBar
  emptyPulse : ∀ ω i, E.observed.pulseRemaining a ω i = 0
  lower : ∀ c, (E.normal.range a).lower c =
    if mindFloor c then some 0 else none
  upper : ∀ c, (E.normal.range a).upper c = none
  (δ₀ X RW : ℝ)
  δ₀_nonneg : 0 ≤ δ₀
  X_pos : 0 < X
  RW_pos : 0 < RW
  varpi : ProbeIndex (Fin (N a)) → ℝ
  varpi_pos : ∀ c, 0 < varpi c
  cap : ProbeIndex (Fin (N a)) → ℝ
  cap_nonneg : ∀ c, 0 ≤ cap c
  energy : ProbeIndex (Fin (N a)) → ℝ≥0 → ℝ≥0∞
  energy_budget : ∀ c, (∫⁻ t in Ioc 0 H, energy c t
    ∂MathFin.ItoIntegralL2.timeMeasure) ≤ ENNReal.ofReal (cap c)
  entry : Set Ω
  entry_measurable : MeasurableSet entry
  εentry : ℝ
  entry_mass : 1 - εentry ≤ μ.real entry
  initial_x : ∀ ω ∈ entry, ∀ i, |activity E.observed a 0 ω i - xstar i| ≤ δ₀
  initial_W : ∀ ω ∈ entry, ∀ i j,
    |mindRelation (E.observed.path a 0 ω) i j - Wstar i j| ≤ δ₀
  initial_r : ∀ ω ∈ entry, ∀ i l,
    |mindTrace (E.observed.path a 0 ω) i l - rstar i l| ≤ δ₀
  activity_close : ∀ i, max (xstar i + δ₀) (1 - (E.observed.member a).activity.g) +
    2 * varpi (.inr i) < X
  writer_close : ∀ i j,
    let R := fun l ↦ max X (‖fun k ↦ rstar k l‖ + δ₀)
    let W := ‖fun p : Fin (N a) × Fin (N a) ↦ Wstar p.1 p.2‖ + RW
    let P := ∑ l, coefficients.presenceWeight l * R l
    let KW := coefficients.M * ((1 - (E.observed.member a).drift.β) * P *
      (‖drive‖ + N a * W * X) + (E.observed.member a).drift.β * X * (P + W))
    δ₀ + KW * H + varpi (.inl (i,j)) < RW
  energy_bound : ∀ t ≤ H, ∀ s, PhysicalMindState s →
    (∀ i, mindActivity s i ≤ X) →
    (∀ i j, |mindRelation s i j - Wstar i j| ≤ RW) →
    (∀ i l, mindTrace s i l ≤ max X (‖fun k ↦ rstar k l‖ + δ₀)) →
    ∀ c, ∑' j, ‖(E.observed.member a).amplitude (s, drive, 0) (probeIndex c) j‖ₑ ^ 2 ≤ energy c t

namespace ProbeData
variable {E} {a : A} {H : ℝ≥0} (C : ProbeData E a H)

def R (l : Λ a) : ℝ := max C.X (‖fun k ↦ C.rstar k l‖ + C.δ₀)
def Wmax : ℝ := ‖fun p : Fin (N a) × Fin (N a) ↦ C.Wstar p.1 p.2‖ + C.RW
def presenceCap : ℝ := ∑ l, C.coefficients.presenceWeight l * C.R l
def KW : ℝ := C.coefficients.M * ((1 - (E.observed.member a).drift.β) * C.presenceCap *
  (‖C.drive‖ + N a * C.Wmax * C.X) +
  (E.observed.member a).drift.β * C.X * (C.presenceCap + C.Wmax))

def InBox (s : MindState (Fin (N a)) (n a) (V a) (Λ a)) : Prop :=
  (∀ i, mindActivity s i ≤ C.X) ∧
  (∀ i j, |mindRelation s i j - C.Wstar i j| ≤ C.RW) ∧
  ∀ i l, mindTrace s i l ≤ C.R l

def controller (t : ℝ≥0) (ω : Ω) : ProbeIndex (Fin (N a)) → ℝ
  | .inl ij => (mindRelation (E.observed.path a t ω) ij.1 ij.2 - C.Wstar ij.1 ij.2) / C.RW
  | .inr i => activity E.observed a t ω i / C.X

def stop : Ω → WithTop ℝ≥0 := exitTime C.controller 1

theorem R_nonneg (l : Λ a) : 0 ≤ C.R l := C.X_pos.le.trans (le_max_left _ _)

theorem KW_nonneg : 0 ≤ C.KW := by
  have hβ := C.coefficients.beta_nonneg
  have hβ1 := C.coefficients.beta_le_one
  have hM := C.coefficients.M_pos
  have hX := C.X_pos
  have hW : 0 ≤ C.Wmax := add_nonneg (norm_nonneg _) C.RW_pos.le
  have hP : 0 ≤ C.presenceCap := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (C.coefficients.presence_nonneg l) (C.R_nonneg l)
  unfold KW
  positivity

include C in
theorem mode_zero (t : ℝ≥0) (ω : Ω) : E.observed.rawMode t ω a = 0 :=
  native_zero_mode E a C.attention C.output C.attentionBar C.actionBar C.emptyPulse t ω

theorem drift_bound (s : MindState (Fin (N a)) (n a) (V a) (Λ a))
    (hp : PhysicalMindState s) (hs : C.InBox s) (i j : Fin (N a)) :
    |assembledDrift (E.observed.member a).drift C.drive 0 s (.inl (i,j))| ≤ C.KW := by
  have hW (k l : Fin (N a)) : |mindRelation s k l| ≤ C.Wmax := by
    have hh := abs_add_le (mindRelation s k l - C.Wstar k l) (C.Wstar k l)
    rw [sub_add_cancel] at hh
    exact hh.trans (by
      have hn := norm_le_pi_norm (fun p : Fin (N a) × Fin (N a) ↦ C.Wstar p.1 p.2) (k,l)
      change |C.Wstar k l| ≤ _ at hn
      dsimp only [Wmax]
      linarith [hs.2.1 k l])
  have hh := C.coefficients.writer_bound (W := C.Wmax) s C.drive C.X_pos.le
    (add_nonneg (norm_nonneg _) C.RW_pos.le) C.R C.R_nonneg
    (fun k ↦ by rw [abs_of_nonneg (hp.1 k)]; exact hs.1 k)
    hW (fun k l ↦ ⟨hp.2 k l, hs.2.2 k l⟩)
    (fun k ↦ norm_le_pi_norm C.drive k) i j
  simpa only [Fintype.card_fin, KW, presenceCap] using hh

theorem controller_continuous (ω : Ω) : Continuous fun t ↦ C.controller t ω := by
  apply continuous_pi
  intro c
  cases c with
  | inl ij => exact (((continuous_apply (.inl ij)).comp (E.observed.continuous a ω)).sub
      continuous_const).div_const C.RW
  | inr i => exact (((continuous_apply (.inr (.inl i))).comp
      (E.observed.continuous a ω)).div_const C.X)

theorem stop_stopping : IsStoppingTime ℱ C.stop := by
  apply isStoppingTime_exitTime
  · intro t
    have hm (c) : Measurable[ℱ t] (fun ω ↦ C.controller t ω c) := by
      cases c with
      | inl ij => exact ((((measurable_pi_apply (.inl ij)).comp
          (E.observed.adapted a t).measurable).sub measurable_const).div_const C.RW)
      | inr i => exact (((measurable_pi_apply (.inr (.inl i))).comp
          (E.observed.adapted a t).measurable).div_const C.X)
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_pi_iff.mpr hm).stronglyMeasurable
  · exact C.controller_continuous

theorem initial_norm {ω : Ω} (hω : ω ∈ C.entry)
    (G : NativeGeometry E a H ω) : ‖C.controller 0 ω‖ < 1 := by
  apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
  intro c
  cases c with
  | inl ij =>
    change |(mindRelation (E.observed.path a 0 ω) ij.1 ij.2 - C.Wstar ij.1 ij.2) / C.RW| < 1
    rw [abs_div, abs_of_pos C.RW_pos, div_lt_one C.RW_pos]
    have hh := C.writer_close ij.1 ij.2
    change C.δ₀ + C.KW * H + C.varpi (.inl ij) < C.RW at hh
    exact (C.initial_W ω hω ij.1 ij.2).trans_lt (by
      linarith [mul_nonneg C.KW_nonneg H.coe_nonneg, C.varpi_pos (.inl ij)])
  | inr i =>
    change |activity E.observed a 0 ω i / C.X| < 1
    have hx0 : 0 ≤ activity E.observed a 0 ω i := (G.physical 0).1 i
    rw [abs_div, abs_of_pos C.X_pos, abs_of_nonneg hx0, div_lt_one C.X_pos]
    have hi := (abs_le.mp (C.initial_x ω hω i)).2
    have hm := le_max_left (C.xstar i + C.δ₀) (1 - (E.observed.member a).activity.g)
    linarith [C.activity_close i, C.varpi_pos (.inr i)]

theorem box_before_stop {ω : Ω} (hω : ω ∈ C.entry) (G : NativeGeometry E a H ω)
    {t : ℝ≥0} (ht : t ≤ stopTime (C.stop ω) H) :
    C.InBox (E.observed.path a t ω) := by
  have hb (s : ℝ≥0) (hs : s ≤ t) : ‖C.controller s ω‖ ≤ 1 :=
    norm_le_before_boundedExit (R := 1) (H := H)
      (C.controller_continuous ω) (C.initial_norm hω G).le (hs.trans ht)
  have hx (s : ℝ≥0) (hs : s ≤ t) (i : Fin (N a)) : activity E.observed a s ω i ≤ C.X := by
    have hh := (norm_le_pi_norm (C.controller s ω) (.inr i)).trans (hb s hs)
    change |activity E.observed a s ω i / C.X| ≤ 1 at hh
    rw [abs_div, abs_of_pos C.X_pos, div_le_one C.X_pos] at hh
    exact (le_abs_self _).trans hh
  refine ⟨hx t le_rfl, ?_, ?_⟩
  · intro i j
    have hh := (norm_le_pi_norm (C.controller t ω) (.inl (i,j))).trans (hb t le_rfl)
    change |(mindRelation (E.observed.path a t ω) i j - C.Wstar i j) / C.RW| ≤ 1 at hh
    rwa [abs_div, abs_of_pos C.RW_pos, div_le_one C.RW_pos] at hh
  · intro i l
    apply G.trace_upper E i l t ?_ (fun s hs ↦ (hx s hs i).trans (le_max_left _ _))
    have hi := (abs_le.mp (C.initial_r ω hω i l)).2
    have hn := norm_le_pi_norm (fun k ↦ C.rstar k l) i
    change |C.rstar i l| ≤ _ at hn
    exact le_trans (by linarith [le_abs_self (C.rstar i l)]) (le_max_right _ _)

end ProbeData
end
end MindFormal.A716RecallConsumers
