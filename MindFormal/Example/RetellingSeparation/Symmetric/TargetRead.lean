import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.ActivityTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

def actualRaw (t : ℝ) (i : Contents) : ℝ :=
  drive ((ℛ).input t i) ((ℛ).pulse t i) (mindValue ((ℛ).state t) i)-1+
    ∑ j, (ℛ).W t i j*(ℛ).x t j

theorem inputs_read (t : ℝ) (i : Contents) :
    assembledInputs (ℛ).data ((ℛ).input t) ((ℛ).pulse t) ((ℛ).state t) i =
      max (actualRaw s hs G hG use sourceQuery high ω t i) 0 := by
  rfl

theorem zero_target_of_raw_nonpos (t : ℝ) (i : Contents)
    (hraw : actualRaw s hs G hG use sourceQuery high ω t i ≤ 0) :
    (ℛ).target i t=0 := by
  unfold PhysicalGlobalData.target normalizedTarget
  rw [inputs_read,max_eq_right hraw,zero_div,zero_sub]
  exact max_eq_right (neg_nonpos.mpr (ℛ).data.activity.g_pos.le)

theorem activity_sharp_cap
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    (ℛ).x t i ≤ 999/1000+2*innovationAllowance := by
  have he := (ℛ).activity_near_targetConv i (fun u hu ↦
    hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2)) _) t ⟨ht.1,le_rfl⟩
  have hm := (ℛ).targetConv_le i ht.1
  rw [experiment_initial] at hm
  have hg : (ℛ).data.activity.g=(1/1000:ℝ) := by
    change ((1/1000:ℚ):ℝ)=(1/1000:ℝ)
    norm_num
  rw [hg] at hm
  change (ℛ).targetConv i t ≤ max (initialActivity i) (1-(1/1000:ℝ)) at hm
  have hmax : max (initialActivity i) (1-(1/1000:ℝ)) ≤ 999/1000 :=
    max_le (by linarith [initialActivity_le i]) (by norm_num)
  change |(ℛ).x t i-(ℛ).targetConv i t| ≤ 2*innovationAllowance at he
  linarith [(abs_le.mp he).2]

end
end MindFormal.RetellingSeparation.Symmetric
