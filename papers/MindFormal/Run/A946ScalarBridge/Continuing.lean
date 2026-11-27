/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A678NativeEncounter.Certificate
import MindFormal.Run.A630NativeMargins.Margins

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A946ScalarBridge
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open A678NativeEncounter A674GeneralNoise CountableContinuationRepair
open CountableScopeRepair OriginalWindows
open scoped NNReal ENNReal Topology BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

local notation "G" => GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ)
variable (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)

/-- (8) on the original finite Brownian ground, with a separate excursion
allowance for every scalar coordinate and arbitrary original correlations.
Only activities have a regulator. Both II writers, III and D4 stay in the
complete writer; enclosure is established by strict reference clearance. -/
theorem continuing_coordinate_bridge (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (levels cap : G → ℝ) (hlevels : ∀ c, 0 < levels c)
    (hmax : ∀ c, levels c ≤ b) (hc : ∀ c, 0 ≤ cap c)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice (levels c) (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖groupPath E H ω t - R.path ω t‖ ≤ 2 * (d0 + b + Δ) * Real.exp (2 * L * H) ∧
        ‖groupPath E H ω t - R.path ω t‖ < radius := by
  obtain ⟨good, hgm, hge, hg, hmass⟩ := finite_certificate_event μ enclosure hm he
    (fun c : G ↦ {ω | (∃ t ≤ H, levels c ≤ |referenceDifference E R (stopTime (τ ω) t) ω c|) ∧
      referenceDifferenceBracket E R τ ω c ≤ ENNReal.ofReal (cap c)})
    (fun c ↦ rowPrice (levels c) (cap c))
    (fun c ↦ referenceDifference_tail E R c τ hτ (hc c) (hlevels c))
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
    simpa only [referenceDifference, hstop, Real.norm_eq_abs, Pi.sub_apply]
      using (hmax c).trans (le_of_not_ge hn)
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
          simpa only [referenceDifference, hs0]
            using (hmax c).trans (le_of_not_ge hn)⟩, D.bracket c⟩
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
/-- The printed same-start (8), with exactly the finite original-coordinate
failure sum (1). The bracket bound is a bound on the original difference
row before squaring; it does not assume independent coordinates. -/
theorem continuing_original_bridge (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (hH : 0 < H)
    {b L Δ radius ε : ℝ} (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (levels Gd : G → ℝ) (hlevels : ∀ c, 0 < levels c)
    (hmax : ∀ c, levels c ≤ b)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure,
      TransferBudget E R τ ω 0 b L Δ radius (fun c ↦ Gd c ^ 2 * H))
    (close : 2 * (b + Δ) * Real.exp (2 * L * H) < radius) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(levels c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖groupPath E H ω t - R.path ω t‖ ≤ 2 * (b + Δ) * Real.exp (2 * L * H) ∧
        ‖groupPath E H ω t - R.path ω t‖ < radius := by
  have hs : (∑ c, rowPrice (levels c) (Gd c ^ 2 * H)) =
      ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(levels c ^ 2 / (2 * Gd c ^ 2 * H))) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hg : Gd c = 0
    · simp only [hg, ne_eq, not_true_eq_false, ↓reduceIte, rowPrice, zero_pow
        (by decide : 2 ≠ 0), zero_mul]
    · have hn : Gd c ^ 2 * (H : ℝ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hg) (by exact_mod_cast hH.ne')
      simp only [rowPrice, ite_eq_right hn, ite_eq_left hg]
      congr 3
      ring
  have result := continuing_coordinate_bridge E R floor τ hτ (d0 := 0)
    (by rfl) hb hL hΔ levels (fun c ↦ Gd c ^ 2 * H) hlevels hmax
    (fun c ↦ mul_nonneg (sq_nonneg _) H.coe_nonneg) enclosure hm he budget
    (by simpa only [zero_add] using close)
  simpa only [zero_add, hs] using result

/-- Splitting at the same reference state derives the full writer
discrepancy used by (8). Both vector fields are evaluated on that state
for the input/mode charge; no actual error bound is a premise. -/
theorem same_state_writer_bound {S : Type*} [NormedAddCommGroup S]
    (actual reference : S → S) (x y : S) {L m : ℝ}
    (lip : ‖actual x - actual y‖ ≤ L * ‖x - y‖)
    (mismatch : ‖actual y - reference y‖ ≤ m) :
    ‖actual x - reference y‖ ≤ L * ‖x - y‖ + m := by
  calc
    _ = ‖(actual x - actual y) + (actual y - reference y)‖ := by congr 1; abel
    _ ≤ ‖actual x - actual y‖ + ‖actual y - reference y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add lip mismatch

end
end MindFormal.A946ScalarBridge
