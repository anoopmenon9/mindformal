import MindFormal.Example.A595Carried.OmissionDose
import MindFormal.Example.A595Carried.OmissionTargets
import MindFormal.Tools.A595Carried.OmissionFilters

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
open OmissionLeading

variable {N : ℕ} (P : Parameters) (D : Display N)

theorem reference_activity_conv {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    mindActivity ((reference P D).state t) i=expConv 1 0 ((reference P D).target i) t := by
  rw [reference_activity P D t ht]
  unfold PhysicalGlobalData.targetConv
  rw [reference_initial]
  rfl

theorem reference_trace_conv {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    mindTrace ((reference P D).state t) i ()=
      expConv 1 0 (fun s ↦ mindActivity ((reference P D).state s) i) t := by
  rw [actual_trace_convolution (reference P D) i () ht,reference_initial,expConv_eq]
  have hr : (reference P D).data.rate ()=1 := by
    norm_num [reference,InputProgram.nativeReference,canonicalPresenceData,EquationInstance.drift,
      mind,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData,base]
  rw [hr]
  rfl

theorem acquisition_activity_lower {t K : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hK : 0 ≤ K) (hsmall : N ^ 2 * K + P.m ^ 2 ≤ 1 / 12)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K)
    (j : Fin N)
    (hbase : ∀ s ∈ Icc (0 : ℝ) 1, (1 : ℝ) / 3 ≤ normalizedTarget 1 0 (D.input s) j) :
    Z0 t/4 ≤ mindActivity ((reference P D).state t) j := by
  have hq (s : ℝ) (hs : s ∈ Icc 0 t) : (1:ℝ)/4 ≤ (reference P D).target j s := by
    have h := abs_le.mp (reference_target_perturb P D hs.1 hK
      (hw s ⟨hs.1,hs.2.trans ht.2⟩) j)
    linarith [hbase s ⟨hs.1,hs.2.trans ht.2⟩]
  have hc := expConv_mono (x₀ := 0) (x₀' := 0) (by norm_num : (0:ℝ)<1) ht.1 le_rfl
    (T := fun _ ↦ (1:ℝ)/4) intervalIntegrable_const
    ((reference P D).target_integrable j ht.1) hq
  rw [reference_activity_conv P D ht.1]
  simpa [conv_const,div_eq_mul_inv,mul_comm] using hc

theorem acquisition_trace_lower {t K : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hK : 0 ≤ K) (hsmall : N ^ 2 * K + P.m ^ 2 ≤ 1 / 12)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K)
    (j : Fin N)
    (hbase : ∀ s ∈ Icc (0 : ℝ) 1, (1 : ℝ) / 3 ≤ normalizedTarget 1 0 (D.input s) j) :
    Z1 t/4 ≤ mindTrace ((reference P D).state t) j () := by
  have h0 : Continuous (fun s : ℝ ↦ Z0 s/4) := by unfold Z0; fun_prop
  have hx : Continuous (fun s ↦ mindActivity ((reference P D).state s) j) :=
    (continuous_apply _).comp (reference P D).state.continuous
  have hh := expConv_mono (x₀ := 0) (x₀' := 0) (by norm_num : (0:ℝ)<1) ht.1 le_rfl
    (h0.intervalIntegrable 0 t) (hx.intervalIntegrable 0 t)
    (fun s hs ↦ acquisition_activity_lower P D ⟨hs.1,hs.2.trans ht.2⟩
      hK hsmall hw j hbase)
  rw [reference_trace_conv P D ht.1]
  have he : (fun s : ℝ ↦ Z0 s/4)=(fun s ↦ (1/4)*Z0 s) := by funext; ring
  rw [he,conv_Z0] at hh
  simpa [mul_comm,div_eq_mul_inv] using hh

def acquisitionConstant (β : ℝ) : ℝ := (1-β)*(∫ s in (0:ℝ)..1,Z1 s/4)

theorem acquisitionConstant_pos : 0 < acquisitionConstant P.β :=
  mul_pos (sub_pos.mpr P.β_lt_one) integral_Z1_pos

/-- A positive acquired row is derived from the actual training dose.
Its complete prediction and binding losses stay in the error term across
the entire tail; this is not an assigned entering relation. -/
theorem acquisition_relation_lower {t K : ℝ} (ht : 1 ≤ t)
    (hK : 0 ≤ K) (hsmall : N ^ 2 * K + P.m ^ 2 ≤ 1 / 12)
    (hw : ∀ s ∈ Icc (0 : ℝ) t, ∀ i j,
      |mindRelation ((reference P D).state s) i j| ≤ K)
    (i j : Fin N) (hinput : ∀ s ∈ Icc (0 : ℝ) 1, D.input s i = 1)
    (hbase : ∀ s ∈ Icc (0 : ℝ) 1, (1 : ℝ) / 3 ≤ normalizedTarget 1 0 (D.input s) j) :
    P.m*acquisitionConstant P.β-P.m*(N+1)*K*t ≤
      mindRelation ((reference P D).state t) i j := by
  have ht0 : 0 ≤ t := by linarith
  have hd0 := dose_integrable P D i j (by norm_num : (0:ℝ)≤1) ht
  have hd1 := dose_integrable P D i j le_rfl (by norm_num : (0:ℝ)≤1)
  have hC : Continuous (fun s : ℝ ↦ P.m*(1-P.β)*(Z1 s/4)) := by unfold Z1; fun_prop
  have hlow : P.m*acquisitionConstant P.β ≤ ∫ s in (0:ℝ)..1,dose P D i j s := by
    have hm := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (0:ℝ)≤1) (hC.intervalIntegrable 0 1) hd1 (by
        intro s hs
        have hr := acquisition_trace_lower P D hs hK hsmall
          (fun z hz ↦ hw z ⟨hz.1,hz.2.trans ht⟩) j hbase
        have hx := ((reference_caps P D s hs.1).1 i).1
        have hr0 := ((reference_caps P D s hs.1).2 j).1
        dsimp only [dose]
        rw [hinput s hs]
        have hmul := mul_le_mul_of_nonneg_left hr
          (mul_nonneg P.m_pos.le (sub_nonneg.mpr P.β_lt_one.le))
        have hpos := mul_nonneg (mul_nonneg P.m_pos.le hr0)
          (mul_nonneg P.β_pos.le hx)
        nlinarith)
    rw [intervalIntegral.integral_const_mul] at hm
    simpa only [acquisitionConstant,mul_assoc] using hm
  have htail : 0 ≤ ∫ s in (1:ℝ)..t,dose P D i j s :=
    intervalIntegral.integral_nonneg ht (fun s hs ↦ dose_nonnegative P D i j (by linarith [hs.1]))
  have hs := intervalIntegral.integral_add_adjacent_intervals hd1 hd0
  have he := (abs_le.mp (dose_error P D ht0 hK hw i j)).1
  nlinarith

end
end MindFormal.A595Carried.Omission
