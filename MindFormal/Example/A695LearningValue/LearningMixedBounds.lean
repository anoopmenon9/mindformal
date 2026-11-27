import MindFormal.Example.A695LearningValue.LearningMixedFields

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission A595Carried.OmissionLeading
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0) (z : Ω)

local notation "G" => (StateExperiment.supportHistory (mixedExperiment P D s hs B hB H) z)

variable {b : ℝ} (hb : b < 1 / 2)
  (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ i : Fin N,
    |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
      (.inr (.inl i))| ≤ b)
  (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)

include hb hnoise hg

/-- A strict numeric enclosure closes the full moving relation bank on
the actual original innovations. No structural cap is imposed on the run. -/
theorem mixed_relation_cap {K w : ℝ} (hK : 0 ≤ K)
    (hsmall : (4 * (N : ℝ) + 2) * K ≤ 2) (hmargin : 8 * P.m * (H : ℝ) + w < K)
    (hwn : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j : Fin N,
      |(G).driver t.toNNReal (.inl (i,j))| ≤ w) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |mindRelation ((G).state t) i j| < K := by
  have hm := P.m_pos.le
  have hc := continuous_prefix_barrier
    (T := H) (fun t : ℝ≥0 ↦ fun ij : Fin N × Fin N ↦
      |mindRelation ((G).state t) ij.1 ij.2|) (fun _ ↦ K)
    (fun ij ↦ by
      change Continuous fun t : ℝ≥0 ↦ |((G).state t) (.inl ij)|
      exact ((continuous_apply (.inl ij)).comp
        ((G).state.continuous.comp NNReal.continuous_coe)).abs)
    (fun ij ↦ by rw [NNReal.coe_zero,mixed_initial]; simpa [mindRelation] using hK) ?_
  · intro t ht i j
    simpa only [Real.coe_toNNReal t ht.1] using
      hc t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) (i,j)
  intro T hT hprefix u hu ij
  have huH : (u : ℝ) ≤ H := by exact_mod_cast hu.trans hT
  have hfield (v : ℝ) (hv : v ∈ Ioo 0 (u : ℝ)) :
      |assembledDrift (G).data ((G).input v) ((G).pulse v) ((G).state v)
        (.inl ij)| ≤ 8*P.m := by
    have hh := mixed_field_bound P D s hs B hB H z hb hnoise hg
      ⟨hv.1.le,hv.2.le.trans huH⟩ hK
      (fun i j ↦ by
        simpa only [Real.coe_toNNReal v hv.1.le] using hprefix v.toNNReal
          ((Real.toNNReal_le_iff_le_coe.mpr hv.2.le).trans hu) (i,j)) ij.1 ij.2
    exact hh.trans (by nlinarith)
  have he := (G).coord_bound (.inl ij) rfl u.coe_nonneg hfield
  rw [mixed_initial] at he
  change |mindRelation ((G).state u) ij.1 ij.2-0| ≤ _ at he
  simp only [sub_zero,Real.toNNReal_coe] at he
  have hn := hwn u ⟨u.coe_nonneg,huH⟩ ij.1 ij.2
  simp only [Real.toNNReal_coe] at hn
  have htime := mul_le_mul_of_nonneg_left huH (by positivity : 0 ≤ 8*P.m)
  linarith

theorem mixed_activity_error {K t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hK : 0 ≤ K)
    (hw : ∀ u ∈ Icc 0 t, ∀ i j,
      |mindRelation ((G).state u) i j| ≤ K) (i : Fin N) :
    |mindActivity ((G).state t) i-baseX D i t| ≤ 2*N^2*K+P.m^2+2*b := by
  have he := (G).activity_near_targetConv i
    (fun u hu ↦ hnoise u hu i) t ht
  have hconv := conv_uniform_error (d := 0) (e := 2*N^2*K+P.m^2)
    ht.1 (by positivity) ((G).target_integrable i ht.1)
    (baseTarget_integrable D i 0 t) (by norm_num : |(0 : ℝ)-0| ≤ 0)
    (fun u hu ↦ mixed_target_perturb P D s hs B hB H z hb hnoise hg
      ⟨hu.1,hu.2.trans ht.2⟩ hK (hw u hu) i)
  have htc : (G).targetConv i t=expConv 1 0 ((G).target i) t := by
    unfold PhysicalGlobalData.targetConv
    rw [mixed_initial,mixed_data]
    rfl
  rw [htc] at he
  have hsum := (abs_sub_le (mindActivity ((G).state t) i)
    (expConv 1 0 ((G).target i) t) (baseX D i t)).trans (add_le_add he hconv)
  simpa only [baseX,zero_add,add_comm] using hsum

omit hb hnoise hg in
theorem mixed_trace_conv {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    mindTrace ((G).state t) i ()=
      expConv 1 0 (fun u ↦ mindActivity ((G).state u) i) t := by
  rw [actual_trace_convolution (G) i () ht,mixed_initial,expConv_eq]
  have hr : (G).data.rate ()=1 := by
    rw [mixed_data]
    norm_num [neutralData,canonicalPresenceData,EquationInstance.drift,mind,
      CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData,base]
  rw [hr]
  rfl

theorem mixed_trace_error {K t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hK : 0 ≤ K)
    (hw : ∀ u ∈ Icc 0 t, ∀ i j,
      |mindRelation ((G).state u) i j| ≤ K) (i : Fin N) :
    |mindTrace ((G).state t) i ()-baseR D i t| ≤ 2*N^2*K+P.m^2+2*b := by
  have hb0 : 0 ≤ b := by
    have hh := hnoise 0 ⟨le_rfl,H.coe_nonneg⟩ i
    simpa only [Real.toNNReal_zero,(G).driver_zero,Pi.zero_apply,abs_zero] using hh
  rw [mixed_trace_conv P D s hs B hB H z ht.1 i]
  have hxc : Continuous (fun u ↦ mindActivity ((G).state u) i) :=
    (continuous_apply _).comp (G).state.continuous
  simpa only [baseR,zero_add] using conv_uniform_error (d := 0)
    (e := 2*N^2*K+P.m^2+2*b) ht.1 (by positivity)
    (hxc.intervalIntegrable 0 t) (baseX_integrable D i ht.1)
    (by norm_num : |(0 : ℝ)-0| ≤ 0)
    (fun u hu ↦ mixed_activity_error P D s hs B hB H z hb hnoise hg
      ⟨hu.1,hu.2.trans ht.2⟩ hK
      (fun v hv ↦ hw v ⟨hv.1,hv.2.trans hu.2⟩) i)

end
end MindFormal.A695LearningValue.LearningLeading
