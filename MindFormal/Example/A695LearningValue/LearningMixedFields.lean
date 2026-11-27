import MindFormal.Example.A695LearningValue.LearningMixedNoise
import MindFormal.Example.A695LearningValue.LearningLeading
import MindFormal.Example.A595Carried.OmissionBinding
import MindFormal.Run.A695LearningValue.LearningBounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal BigOperators

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0) (z : Ω)

local notation "G" => (StateExperiment.supportHistory (mixedExperiment P D s hs B hB H) z)

theorem mixed_data : (G).data=neutralData N P := rfl

variable {b : ℝ} (hb : b < 1 / 2)
  (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ i : Fin N,
    |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
      (.inr (.inl i))| ≤ b)

include hb hnoise

theorem mixed_caps {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    (∀ i,0 ≤ mindActivity ((G).state t) i ∧ mindActivity ((G).state t) i ≤ 2) ∧
    (∀ i,0 ≤ mindTrace ((G).state t) i () ∧ mindTrace ((G).state t) i () ≤ 2) := by
  have hx (u : ℝ) (hu : u ∈ Icc (0 : ℝ) H) (i : Fin N) :
      mindActivity ((G).state u) i ≤ 2 := by
    have he := mixed_activity_cap P D s hs B hB H z hnoise hu i
    nlinarith [sq_nonneg P.m]
  refine ⟨fun i ↦ ⟨((G).realPath t).property.1 i,hx t ht i⟩,?_⟩
  intro i
  refine ⟨((G).realPath t).property.2 i (),?_⟩
  exact (G).trace_le ht.1 (X := 2) (Xr := 2) le_rfl
    (fun j l ↦ by rw [mixed_initial P D s hs B hB H z]; norm_num [mindTrace])
    (fun u hu j ↦ hx u ⟨hu.1,hu.2.trans ht.2⟩ j) i ()

theorem mixed_relation_field
    (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i j : Fin N) :
    assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) (.inl (i,j))=
      P.m*((1-P.β)*mindTrace ((G).state t) j ()*
        (D.input t i-∑ l,mindRelation ((G).state t) i l*mindActivity ((G).state t) l)+
      P.β*mindActivity ((G).state t) i*
        (mindTrace ((G).state t) j ()-mindRelation ((G).state t) i j)) := by
  rw [mixed_data,mixed_input P D s hs B hB H z hg ht.1,
    mixed_pulse P D s hs B hB H z hb hnoise ht]
  exact neutral_relation N P ((G).state t) (D.input t) i j

theorem mixed_field_bound
    (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)
    {t K : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hK : 0 ≤ K)
    (hw : ∀ i j, |mindRelation ((G).state t) i j| ≤ K) (i j : Fin N) :
    |assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) (.inl (i,j))| ≤
      P.m*(6+(4*N+2)*K) := by
  rw [mixed_relation_field P D s hs B hB H z hb hnoise hg ht]
  have hc := mixed_caps P D s hs B hB H z hb hnoise ht
  have hh := neutral_write_bound_general ((G).state t) (D.input t)
    P.m_pos.le P.β_pos.le P.β_lt_one.le hK (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 2)
    (fun i ↦ by rw [abs_of_nonneg (D.bounds t i).1]; exact (D.bounds t i).2)
    (fun i ↦ by rw [abs_of_nonneg (hc.1 i).1]; exact (hc.1 i).2)
    (fun i ↦ by rw [abs_of_nonneg (hc.2 i).1]; exact (hc.2 i).2) hw i j
  convert hh using 1
  ring

theorem mixed_target
    (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) :
    (G).target i t=normalizedTarget 1 (P.m^2) (neutralInputs (D.input t) ((G).state t)) i := by
  unfold PhysicalGlobalData.target
  rw [mixed_input P D s hs B hB H z hg ht.1,mixed_pulse P D s hs B hB H z hb hnoise ht]
  have hi : assembledInputs (G).data (D.input t) 0 ((G).state t)=
      neutralInputs (D.input t) ((G).state t) := by
    funext l
    unfold MindFormal.assembledInputs MindFormal.rawInput neutralInputs
    simp [mixed_data,neutralData,canonicalPresenceData,EquationInstance.drift,mind,
      CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData,
      positivePartTransform,oneContentDriftData]
  rw [hi]
  rfl

theorem mixed_target_perturb
    (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)
    {t K : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (hK : 0 ≤ K)
    (hw : ∀ i j, |mindRelation ((G).state t) i j| ≤ K) (i : Fin N) :
    |(G).target i t-baseTarget D i t| ≤ 2*N^2*K+P.m^2 := by
  rw [mixed_target P D s hs B hB H z hb hnoise hg ht]
  have hc := (mixed_caps P D s hs B hB H z hb hnoise ht).1
  have hh := neutral_target_perturb_general (D.input t) ((G).state t) hK
    (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg P.m) (fun j ↦ (D.bounds t j).1)
    (fun j ↦ by rw [abs_of_nonneg (hc j).1]; exact (hc j).2) hw i
  dsimp only [baseTarget]
  convert hh using 1
  ring

end
end MindFormal.A695LearningValue.LearningLeading
