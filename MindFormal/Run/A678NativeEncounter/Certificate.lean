import MindFormal.Run.A678NativeEncounter.Group
import MindFormal.Run.A678NativeEncounter.Difference
import MindFormal.Run.CountableContinuationRepair.Rows

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair OriginalWindows
open scoped NNReal ENNReal Topology BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

local notation "G" => GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ)

/-- A specified comparison is checked as an integral path on the ordinary
activity-floor domain. Its drift may contain frozen pieces: their entire
discrepancy is charged below. Its noise is represented on the original
finite Brownian ground, including a zero row or retained Gaussian row.
There is no bound on its distance from the actual state in this object. -/
structure CheckedReference (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) where
  path : Ω → C(HorizonTime H, G → ℝ)
  initial : Ω → G → ℝ
  writer : Ω → ℝ → G → ℝ
  integrable : ∀ ω, IntervalIntegrable (writer ω) volume 0 H
  innovation : ℝ≥0 → Ω → G → ℝ
  continuous : ∀ ω, Continuous (fun t : HorizonTime H ↦ innovation ⟨t, t.property.1⟩ ω)
  normal : ∀ ω, NormalPath H.coe_nonneg
    (fun c ↦ if mindFloor c.2 then some 0 else none) (fun _ ↦ none) (path ω)
  equation : ∀ ω t, path ω t = forcingInput H.coe_nonneg (writer ω) (integrable ω)
    (initial ω) ⟨fun t ↦ innovation ⟨t, t.property.1⟩ ω, continuous ω⟩ t + (normal ω).correction t
  loading : ℝ≥0 × Ω → G → J → ℝ
  window : ∀ c : G, ℕ → Window hB H (fun t ω ↦ innovation t ω c) (fun z j ↦ loading z c j)
  covers : ∀ c, ∀ᵐ ω ∂μ, ∃ k, (window c k).time ω = H

variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)

def referenceDifference (t : ℝ≥0) (ω : Ω) (c : G) :=
  groupInnovation E t ω c - R.innovation t ω c

def referenceDifferenceLoading (z : ℝ≥0 × Ω) (c : G) (j : J) :=
  CompleteProjection.loading E c.1 (coordinateWeight c.2) z j - R.loading z c j

def referenceDifferenceWindow (c : G) (k : ℕ) :
    Window hB H (fun t ω ↦ referenceDifference E R t ω c)
      (fun z j ↦ referenceDifferenceLoading E R z c j) := by
  let w := differenceWindow
    (CompleteProjection.window E c.1 (coordinateWeight c.2) H (Nat.unpair k).1)
    (R.window c (Nat.unpair k).2)
  exact {
    time := w.time
    time_le := w.time_le
    stopping := w.stopping
    row := w.row
    row_native := w.row_native
    path_native := by
      filter_upwards [w.path_native] with ω hw t ht
      simpa only [referenceDifference, groupInnovation, flatten, coordinate_innovation]
        using hw t ht }

theorem referenceDifference_covers (c : G) :
    ∀ᵐ ω ∂μ, ∃ k, (referenceDifferenceWindow E R c k).time ω = H := by
  filter_upwards [CompleteProjection.window_covers E c.1 (coordinateWeight c.2) H,
    R.covers c] with ω ⟨k, hk⟩ ⟨l, hl⟩
  refine ⟨Nat.pair k l, ?_⟩
  simp only [referenceDifferenceWindow, Nat.unpair_pair, differenceWindow, hk, hl, min_self]

def referenceDifferenceBracket (τ : Ω → WithTop ℝ≥0) (ω : Ω) (c : G) :=
  bracket H (fun z j ↦ (stopSet τ).indicator
    (fun z ↦ referenceDifferenceLoading E R z c j) z) ω

theorem referenceDifference_tail (c : G) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {b cap : ℝ} (hc : 0 ≤ cap) (hb : 0 < b) :
    μ.real {ω | (∃ t ≤ H, b ≤ |referenceDifference E R (stopTime (τ ω) t) ω c|) ∧
      referenceDifferenceBracket E R τ ω c ≤ ENNReal.ofReal cap} ≤ rowPrice b cap :=
  OriginalWindows.tail_le (fun k ↦ (referenceDifferenceWindow E R c k).stop τ hτ)
    (referenceDifference_covers E R c) hc hb

/-- The original difference rows are subtracted before squaring. This is
the quadratic variation used in the complete-state failure bill. -/
theorem referenceDifference_qv (c : G) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    TendstoInMeasure μ (BrownianFiltration.quadraticSum
      (fun t ω ↦ referenceDifference E R (stopTime (τ ω) t) ω c) H)
      Filter.atTop (fun ω ↦ (referenceDifferenceBracket E R τ ω c).toReal) :=
  OriginalWindows.quadraticSum_bracket
    (fun k ↦ (referenceDifferenceWindow E R c k).stop τ hτ) (referenceDifference_covers E R c)

/-- All deterministic interface costs are charged in `m`, including every
actual moving writer and every pulse/returned-input timing discrepancy.
`stop` is a prefix property of the chosen localization time, not a
successful-path premise. Initial, cap and reference-margin failures are
paid together, once, by the measurable `enclosure`. -/
structure TransferBudget (τ : Ω → WithTop ℝ≥0) (ω : Ω) (d0 b L Δ radius : ℝ)
    (cap : G → ℝ) where
  initial : ‖groupState E 0 ω - R.initial ω‖ ≤ d0
  m : ℝ → ℝ
  integrable : IntervalIntegrable m volume 0 H
  cumulative : ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ), m s) ≤ Δ
  writerBound : ∀ t : HorizonTime H, ‖groupPath E H ω t - R.path ω t‖ ≤ radius →
    ‖groupWriter E ω t - R.writer ω t‖ ≤ L * ‖groupPath E H ω t - R.path ω t‖ + m t
  stop : ∀ T : HorizonTime H, (∀ s : HorizonTime H, s ≤ T →
    ‖groupPath E H ω s - R.path ω s‖ ≤ radius) →
    ∀ s : HorizonTime H, s ≤ T → (⟨s, s.property.1⟩ : ℝ≥0) ≤ stopTime (τ ω) ⟨s, s.property.1⟩
  bracket : ∀ c, referenceDifferenceBracket E R τ ω c ≤ ENNReal.ofReal (cap c)

theorem complete_transfer (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : G → ℝ) (hc : ∀ c, 0 ≤ cap c)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice b (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖groupPath E H ω t - R.path ω t‖ ≤ 2 * (d0 + b + Δ) * Real.exp (2 * L * H) ∧
        ‖groupPath E H ω t - R.path ω t‖ < radius := by
  obtain ⟨good, hgm, hge, hg, hmass⟩ := finite_certificate_event μ enclosure hm he
    (fun c : G ↦ {ω | (∃ t ≤ H, b ≤ |referenceDifference E R (stopTime (τ ω) t) ω c|) ∧
      referenceDifferenceBracket E R τ ω c ≤ ENNReal.ofReal (cap c)})
    (fun c ↦ rowPrice b (cap c)) (fun c ↦ referenceDifference_tail E R c τ hτ (hc c) hb)
    (group_representation E floor H)
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω
  obtain ⟨hf, w, p, hw, hx⟩ := (hg ω hω).1
  let D := budget ω (hge hω)
  have hd : ∀ T : HorizonTime H, (∀ s : HorizonTime H, s ≤ T →
      ‖groupPath E H ω s - R.path ω s‖ ≤ radius) → ∀ s, s ≤ T →
      ‖w s - R.innovation ⟨s, s.property.1⟩ ω‖ ≤ b := by
    intro T hpre s hs
    rw [hw]
    apply (pi_norm_le_iff_of_nonneg hb.le).mpr
    intro c
    have hstop := le_antisymm (stopTime_le _ _) (D.stop T hpre s hs)
    by_contra hn
    apply (hg ω hω).2 c
    refine ⟨⟨⟨s, s.property.1⟩, s.property.2, ?_⟩, D.bracket c⟩
    simpa only [referenceDifference, hstop, Real.norm_eq_abs, Pi.sub_apply] using le_of_not_ge hn
  have hz : ‖groupPath E H ω ⟨0, le_rfl, H.coe_nonneg⟩-
      R.path ω ⟨0, le_rfl, H.coe_nonneg⟩‖ < radius := by
    have hw0 := hx ⟨0, le_rfl, H.coe_nonneg⟩
    have hy0 := R.equation ω ⟨0, le_rfl, H.coe_nonneg⟩
    have he1 : 1 ≤ Real.exp (2 * L * H) := Real.one_le_exp (by positivity)
    have hbound : ‖groupPath E H ω ⟨0, le_rfl, H.coe_nonneg⟩-
        R.path ω ⟨0, le_rfl, H.coe_nonneg⟩‖ ≤ d0 + b := by
      rw [hw0, hy0]
      change ‖(groupState E 0 ω + (∫ s in (0 : ℝ)..0, groupWriter E ω s) +
        w ⟨0, le_rfl, H.coe_nonneg⟩ + (p.lower ⟨0, le_rfl, H.coe_nonneg⟩-
          p.upper ⟨0, le_rfl, H.coe_nonneg⟩)) -
        (R.initial ω + (∫ s in (0 : ℝ)..0, R.writer ω s) + R.innovation 0 ω +
          ((R.normal ω).lower ⟨0, le_rfl, H.coe_nonneg⟩-
            (R.normal ω).upper ⟨0, le_rfl, H.coe_nonneg⟩))‖ ≤ d0 + b
      simp only [intervalIntegral.integral_same, add_zero, p.lower_zero, p.upper_zero,
        (R.normal ω).lower_zero, (R.normal ω).upper_zero, sub_self, add_zero]
      have hv0 : ‖w ⟨0, le_rfl, H.coe_nonneg⟩-R.innovation 0 ω‖ ≤ b := by
        rw [hw]
        apply (pi_norm_le_iff_of_nonneg hb.le).mpr
        intro c
        change |groupInnovation E 0 ω c - R.innovation 0 ω c| ≤ b
        by_contra hn
        apply (hg ω hω).2 c
        have hs0 : stopTime (τ ω) 0 = 0 := le_antisymm (stopTime_le _ _) bot_le
        exact ⟨⟨0, bot_le, by
          simpa only [referenceDifference, hs0] using le_of_not_ge hn⟩, D.bracket c⟩
      calc
        _ = ‖(groupState E 0 ω - R.initial ω) +
          (w ⟨0, le_rfl, H.coe_nonneg⟩-R.innovation 0 ω)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add D.initial hv0)
    have hh := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 2 * (d0 + b + Δ) by positivity)
    exact hbound.trans_lt (by nlinarith)
  exact normal_corridor_closed H.coe_nonneg _ _ _ _ hf (R.integrable ω)
    (groupState E 0 ω) (R.initial ω) w
    ⟨fun t ↦ R.innovation ⟨t, t.property.1⟩ ω, R.continuous ω⟩
    (groupPath E H ω) (R.path ω) p (R.normal ω) hx (R.equation ω)
    hd0 hb.le hL hΔ D.initial hd D.m D.integrable D.cumulative D.writerBound hz close

end
end MindFormal.A678NativeEncounter
