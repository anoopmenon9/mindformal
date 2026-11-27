import MindFormal.Example.A695LearningValue.LearningMixedBounds
import MindFormal.Run.A695LearningValue.LearningRemainder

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

variable {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
  (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ i : Fin N,
    |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
      (.inr (.inl i))| ≤ b)
  (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)

include hb0 hb hnoise hg

theorem mixed_density_error {K t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hK : 0 ≤ K)
    (hw : ∀ u ∈ Icc 0 t, ∀ i j,
      |mindRelation ((G).state u) i j| ≤ K) (i j : Fin N) :
    |assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) (.inl (i,j))-
      P.m*(baseR D j t*((1-P.β)*D.input t i+P.β*baseX D i t))| ≤
      P.m*(3*(2*N^2*K+P.m^2+2*b)+(4*N+2)*K) := by
  rw [mixed_relation_field P D s hs B hB H z hb hnoise hg ht]
  have hc := mixed_caps P D s hs B hB H z hb hnoise ht
  exact neutral_write_remainder ((G).state t) (D.input t)
    (fun l ↦ baseX D l t) (fun l ↦ baseR D l t)
    P.m_pos.le P.β_pos.le P.β_lt_one.le hK (by positivity)
    (fun l ↦ by rw [abs_of_nonneg (D.bounds t l).1]; exact (D.bounds t l).2)
    (fun l ↦ by rw [abs_of_nonneg (hc.1 l).1]; exact (hc.1 l).2)
    (fun l ↦ by rw [abs_of_nonneg (hc.2 l).1]; exact (hc.2 l).2)
    (fun l ↦ by
      rw [abs_of_nonneg (base_bounds D l ht.1).2.1]
      exact (base_bounds D l ht.1).2.2)
    (fun l ↦ mixed_activity_error P D s hs B hB H z hb hnoise hg ht hK hw l)
    (fun l ↦ mixed_trace_error P D s hs B hB H z hb hnoise hg ht hK hw l)
    (hw t ⟨ht.1,le_rfl⟩) i j

/-- A finite-horizon expansion on the actual noisy learning run. Its
structural innovation is retained separately from all drift remainders. -/
theorem mixed_relation_error {K t w : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hK : 0 ≤ K)
    (hw : ∀ u ∈ Icc 0 t, ∀ i j,
      |mindRelation ((G).state u) i j| ≤ K) (i j : Fin N)
    (hwn : |(G).driver t.toNNReal (.inl (i, j))| ≤ w) :
    |mindRelation ((G).state t) i j-P.m*coefficient P D i j t| ≤
      P.m*(3*(2*N^2*K+P.m^2+2*b)+(4*N+2)*K)*t+w := by
  have hd := physicalGlobal_drift_coordinate_integrable (G) (.inl (i,j)) le_rfl ht.1
  have hc := (coefficient_integrable P D i j ht.1).const_mul P.m
  have he := constant_integral_error_Ioo ht.1 (hd.sub hc) (c := 0)
    (E := P.m*(3*(2*N^2*K+P.m^2+2*b)+(4*N+2)*K)) (fun u hu ↦ by
      simpa only [sub_zero] using mixed_density_error P D s hs B hB H z hb0 hb
        hnoise hg ⟨hu.1.le,hu.2.le.trans ht.2⟩ hK
        (fun v hv ↦ hw v ⟨hv.1,hv.2.trans hu.2.le⟩) i j)
  rw [intervalIntegral.integral_sub hd hc,intervalIntegral.integral_const_mul] at he
  simp only [sub_zero,mul_zero] at he
  have hi := physicalGlobal_increment (G) (.inl (i,j)) rfl le_rfl ht.1
  rw [mixed_initial] at hi
  simp only [Pi.zero_apply,sub_zero,Real.toNNReal_zero,(G).driver_zero] at hi
  change mindRelation ((G).state t) i j = _ at hi
  have hn : |mindRelation ((G).state t) i j-
      ∫ u in (0 : ℝ)..t,
        assembledDrift (G).data ((G).input u) ((G).pulse u) ((G).state u) (.inl (i,j))| ≤ w := by
    rw [hi]
    simpa only [add_sub_cancel_left,Pi.zero_apply,sub_zero] using hwn
  have hh := (abs_sub_le (mindRelation ((G).state t) i j)
    (∫ u in (0 : ℝ)..t,
      assembledDrift (G).data ((G).input u) ((G).pulse u) ((G).state u) (.inl (i,j)))
    (P.m*coefficient P D i j t)).trans (add_le_add hn he)
  simpa only [coefficient,add_comm] using hh

end
end MindFormal.A695LearningValue.LearningLeading
