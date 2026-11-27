import MindFormal.Example.A640SharedReports.ComparisonValues
import MindFormal.Tools.Corridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set MeasureTheory A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {floor:Bool} {H:ℝ≥0} (R:LearningReference (comparisonData floor) H)

def refV (t:ℝ):Fin 3×Fin 2→ℝ:=fun p ↦ mindValue (refState R t) p.1 p.2 ()

theorem refV_continuous:Continuous (refV R):=by
  apply continuous_pi
  intro p
  change Continuous (fun t:ℝ ↦ R.path.IccExtend H.coe_nonneg t (.inr (.inr (.inl (p.1,p.2,())))))
  exact (continuous_apply (.inr (.inr (.inl (p.1,p.2,()))):Coord)).comp (R.path.IccExtend H.coe_nonneg).continuous

/-- The complete III rows with zero delivery and zero entering values have
zero solution. This is derived from their integral equation by Gronwall. -/
theorem comparison_values_zero (hstart:R.start.val=0) {t:ℝ} (ht:t∈Icc (0:ℝ) H):
    refV R t=0:=by
  let f:ℝ→(Fin 3×Fin 2→ℝ):=fun s p ↦
    valueWriter (if p.2=0 then 1 else 2) 1000000 1 0 (refX R s) (refR R s)
      (fun i b ↦ refV R s (i,b)) p.1 p.2
  have hxc:=refX_continuous R
  have hrc:=refR_continuous R
  have hvc:=refV_continuous R
  have hfc:Continuous f:=by dsimp [f,valueWriter,valueCoefficient];fun_prop
  have he:∀ s∈Icc (0:ℝ) H,refV R s=∫ u in 0..s,f u:=by
    intro s hs
    ext p
    let proj:(Fin 3×Fin 2→ℝ)→L[ℝ] ℝ:=ContinuousLinearMap.proj p
    have hp:=proj.intervalIntegral_comp_comm (hfc.intervalIntegrable (μ:=volume) 0 s)
    change (∫ u in 0..s,f u p)=(∫ u in 0..s,f u) p at hp
    rw [←hp]
    have hh:=ref_signed R hstart hs (.inr (.inr (.inl (p.1,p.2,())))) rfl
    change refV R s p=_ at hh
    rw [hh]
    apply intervalIntegral.integral_congr
    intro u _
    exact comparison_value_row floor (R.input u) (R.mode u) (refState R u) (R.realPath u).property p.1 p.2
  have hb:∀ s∈Icc (0:ℝ) H,‖f s‖≤12000006*‖refV R s‖:=by
    intro s hs
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro ⟨i,b⟩
    rw [Real.norm_eq_abs]
    have hh:=blank_value_bound (η:=if b=0 then 1 else 2) (lr:=1000000) (τ:=1)
      (X:=1) (R:=1) (V:=‖refV R s‖) (by split_ifs <;> norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (norm_nonneg _)
      (refX R s) (refR R s) (fun i b ↦ refV R s (i,b))
      (fun i ↦ ref_activity_unit R hstart hs i) (fun i ↦ ref_trace_unit R hstart hs i)
      (fun i b ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (refV R s) (i,b)) i b
    dsimp only [f]
    apply hh.trans
    simp only [Fintype.card_fin,Nat.cast_ofNat]
    split_ifs <;> nlinarith [norm_nonneg (refV R s)]
  have hpre:∀ s∈Icc (0:ℝ) H,‖refV R s‖≤0+12000006*(∫ u in 0..s,‖refV R u‖):=by
    intro s hs
    rw [he s hs]
    apply (intervalIntegral.norm_integral_le_integral_norm (μ:=volume) hs.1).trans
    calc
      _ ≤ ∫ u in 0..s,12000006*‖refV R u‖:=
        intervalIntegral.integral_mono_on hs.1 (hfc.norm.intervalIntegrable 0 s)
          ((hvc.norm.const_mul _).intervalIntegrable 0 s)
          (fun u hu ↦ hb u ⟨hu.1,hu.2.trans hs.2⟩)
      _ = _:=by rw [intervalIntegral.integral_const_mul];simp only [zero_add]
  have hg:=pathwise_integral_gronwall (le_rfl : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤12000006)
    (fun s ↦ ‖refV R s‖) hvc.norm (fun _ _ ↦ norm_nonneg _) hpre
  exact norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hg t ht) (norm_nonneg _))

end
end MindFormal.A640SharedReports.Source
