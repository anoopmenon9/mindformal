import MindFormal.Example.A617Settling.Excitation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The complete ST9 damping process, with its endogenous surprise gain,
on the original settling run. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def traceLevel : ℝ := 1 - Real.exp (-1)
def presenceLevel : ℝ := traceLevel / (1 + traceLevel)

theorem traceLevel_pos : 0 < traceLevel := by
  unfold traceLevel
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))

theorem presenceLevel_pos : 0 < presenceLevel := by
  unfold presenceLevel
  exact div_pos traceLevel_pos (by linarith [traceLevel_pos])

theorem presence_of_trace_lower (s : Physical) (hr : traceLevel ≤ trace s.val) :
    presenceLevel ≤ presence s.val := by
  have hr0 : 0 ≤ trace s.val := s.property.2 0 ()
  unfold presenceLevel presence
  apply (div_le_div_iff₀ (by linarith [traceLevel_pos])
    (by linarith only [hr0])).mpr
  nlinarith

theorem activity_continuous : Continuous (fun s : Physical ↦ activity s.val) := by
  change Continuous (fun s : Physical ↦ s.val (.inr (.inl (0 : Fin 1))))
  exact (continuous_apply _).comp continuous_subtype_val

theorem trace_continuous : Continuous (fun s : Physical ↦ trace s.val) := by
  change Continuous (fun s : Physical ↦ s.val (.inr (.inr (.inr ((0 : Fin 1), ())))))
  exact (continuous_apply _).comp continuous_subtype_val

theorem value_continuous (b : Fin 2) : Continuous (fun s : Physical ↦ value s.val b) := by
  change Continuous (fun s : Physical ↦ s.val (.inr (.inr (.inl ((0 : Fin 1), b, ())))))
  exact (continuous_apply _).comp continuous_subtype_val

theorem presence_continuous : Continuous (fun s : Physical ↦ presence s.val) := by
  exact trace_continuous.div (continuous_const.add trace_continuous)
    (fun s ↦ by have hr : 0 ≤ trace s.val := s.property.2 0 (); positivity)

theorem presenceRate_continuous : Continuous (fun s : Physical ↦ presenceRate s.val) := by
  exact (activity_continuous.sub trace_continuous).div
    ((continuous_const.add trace_continuous).pow 2)
    (fun s ↦ by have hr : 0 ≤ trace s.val := s.property.2 0 (); positivity)

theorem gainAt_formula (ε : ℝ) (u : Fin 1 → ℝ) (s : Physical) :
    gainAt ε u s.val = 1 + (1 / 4 : ℝ) * ∑ b : Fin 2,
      (u 0 + (presenceRate s.val - presence s.val) * value s.val b) ^ 2 /
        (1 + (u 0 + (presenceRate s.val - presence s.val) * value s.val b) ^ 2) := by
  change 1 + (1 / 4 : ℝ) * ∑ b : Fin 2,
    |assembledResidual (coefficients ε) u s.val () b| ^ 2 /
      (1 + |assembledResidual (coefficients ε) u s.val () b| ^ 2) = _
  congr 2
  apply Finset.sum_congr rfl
  intro b _
  rw [residual_formula]
  simp only [sq_abs]

theorem gainAt_continuous (ε : ℝ) :
    Continuous (fun p : (Fin 1 → ℝ) × Physical ↦ gainAt ε p.1 p.2.val) := by
  have he : (fun p : (Fin 1 → ℝ) × Physical ↦ gainAt ε p.1 p.2.val) =
      (fun p ↦ 1 + (1 / 4 : ℝ) * ∑ b : Fin 2,
        (p.1 0 + (presenceRate p.2.val - presence p.2.val) * value p.2.val b) ^ 2 /
          (1 + (p.1 0 + (presenceRate p.2.val - presence p.2.val) * value p.2.val b) ^ 2)) := by
    funext p
    exact gainAt_formula ε p.1 p.2
  rw [he]
  have hu : Continuous (fun p : (Fin 1 → ℝ) × Physical ↦ p.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have hd (b : Fin 2) : Continuous (fun p : (Fin 1 → ℝ) × Physical ↦
      p.1 0 + (presenceRate p.2.val - presence p.2.val) * value p.2.val b) :=
    hu.add (((presenceRate_continuous.comp continuous_snd).sub
      (presence_continuous.comp continuous_snd)).mul (value_continuous b |>.comp continuous_snd))
  apply Continuous.add continuous_const
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro b _
  exact ((hd b).pow 2).div (continuous_const.add ((hd b).pow 2)) (fun p ↦ by positivity)

theorem relationDamping_continuous (ε : ℝ) :
    Continuous (fun p : (Fin 1 → ℝ) × Physical ↦ relationDamping ε p.1 p.2.val) := by
  unfold relationDamping
  apply Continuous.div_const
  apply Continuous.mul
  · exact (gainAt_continuous ε).mul (activity_continuous.comp continuous_snd)
  · exact continuous_const.add (presence_continuous.comp continuous_snd)

theorem relationDamping_envelope (ε : ℝ) (u : Fin 1 → ℝ) (s : Physical) :
    0 ≤ relationDamping ε u s.val ∧ relationDamping ε u s.val ≤ (3 / 2) * activity s.val := by
  have hx := s.property.1 0
  change 0 ≤ activity s.val at hx
  have hM := gainAt_bounds ε u s.val
  have hC := presence_bounds s
  rcases hM with ⟨hM1, hM2⟩
  rcases hC with ⟨hC0, hC1⟩
  have hM0 : 0 ≤ gainAt ε u s.val := by linarith only [hM1]
  unfold relationDamping
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg hM0 hx) (by linarith only [hC0]))
      (by norm_num)
  · nlinarith only [mul_le_mul_of_nonneg_left hC1.le (mul_nonneg hM0 hx),
      mul_le_mul_of_nonneg_right hM2.le hx]

/-- Finite-block integrability for a continuous physical path and a
measurable input, without a bounded-input or moment hypothesis. -/
theorem relationDamping_path_integrable (ε : ℝ) (u : ℝ → Fin 1 → ℝ)
    (hu : Measurable u) (y : C(ℝ, Physical)) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ relationDamping ε (u t) (y t).val) volume a b := by
  have hm0 : Measurable (fun t : ℝ ↦ ((u t, y t) : (Fin 1 → ℝ) × Physical)) :=
    hu.prodMk y.continuous.measurable
  have hm : Measurable (fun t : ℝ ↦ relationDamping ε (u t) (y t).val) := by
    change Measurable ((fun p : (Fin 1 → ℝ) × Physical ↦
      relationDamping ε p.1 p.2.val) ∘ (fun t : ℝ ↦ (u t, y t)))
    exact (relationDamping_continuous ε).measurable.comp hm0
  have hi : IntervalIntegrable (fun t ↦ (3 / 2 : ℝ) * activity (y t).val) volume a b :=
    ((activity_continuous.comp y.continuous).const_mul (3 / 2 : ℝ)).intervalIntegrable _ _
  apply hi.mono_fun' hm.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have hd := relationDamping_envelope ε (u t) (y t)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hd.1] using hd.2

/-- Merely measurable native input suffices for finite-block integrability
of the full ST9 damping. The envelope uses the actual continuous activity
and the proved uniform gain/presence bounds; no moment assumption is used. -/
theorem relationDamping_integrable (ε : ℝ) (R : PhysicalGlobalData 1 2 Unit Unit)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ relationDamping ε (R.input t) (R.state t)) volume a b := by
  let H : ℝ≥0 := ⟨b, ha.trans hab⟩
  let D : PhysicalCouplingData (H : ℝ) 1 2 Unit Unit := R.toFinite H
  let u : ℝ → Fin 1 → ℝ := D.world.input (D.coupledHistory false).val
  have hu : Measurable u := D.world.measurable _ (D.coupledHistory false).property
  have hbound := relationDamping_path_integrable ε u hu R.realPath a b
  apply hbound.congr
  intro t ht
  rw [uIoc_of_le hab] at ht
  have ht' : t ∈ Icc 0 (H : ℝ) := ⟨ha.trans ht.1.le, ht.2⟩
  dsimp only
  rw [physicalGlobal_input_eq R H t ht']
  rfl

end
end MindFormal.A617Settling
