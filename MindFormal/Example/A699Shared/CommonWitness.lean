import MindFormal.Example.A699Shared.CommonHeld
import MindFormal.Example.A699Shared.CommonValueFirst
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

/-- One compatible family: all three required noise amplitudes stay one;
learning, residue, attended drive, trace and value rates are positive. The
constant input and zero relation/trace preparation give a positive held pool
target. Only the two initial values vary in the strict-margin sequence. -/
def settings : Parameters where
  activity := ⟨1, 1, 1/8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  γD := 1
  γR := 1
  γW := 1
  η := 1
  τ := 1
  rate := 1
  G := 1
  σR := 1
  σV := 1
  β := 1/2
  γD_pos := by norm_num
  γR_pos := by norm_num
  γW_pos := by norm_num
  η_pos := by norm_num
  τ_pos := by norm_num
  rate_pos := by norm_num
  G_pos := by norm_num
  σR_pos := by norm_num
  σV_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  input := fun _ ↦ 1
  input_measurable := measurable_const
  input_nonnegative := fun _ _ ↦ by norm_num
  input_bounded := fun _ _ ↦ ⟨1, by norm_num, fun _ _ ↦ by norm_num⟩
  r₀ := 0
  W₀ := 0
  v₀ := 0
  r₀_nonnegative := le_rfl
  level := 1/16
  level_pos := by norm_num
  pause := fun _ ↦ 1
  pause_pos := fun _ ↦ by norm_num

def valueWeight : ℝ≥0 := 1/64

theorem settings_target : heldTarget settings = 5/24 := by
  rw [heldTarget, held_target_formula settings rfl]
  norm_num [settings]

theorem settings_holds : (0 : ℝ≥0) < valueWeight ∧
    (valueWeight : ℝ) < settings.level ∧
    settings.level + valueWeight < heldTarget settings := by
  rw [settings_target]
  norm_num [settings, valueWeight]

/-- Public G02 construction/check interface. For every completed original
Brownian ground, the explicit symmetric full-learning native family has a
positive finite held first hit with zero label gap and a certain positive
finite actual first label. Its whole global state and original innovations
are constructed by `data`/`global`; the source admission and run proofs are
`admission` and `common_complete_run`. -/
theorem symmetric_witness (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    InstanceAdmission (mind settings) ∧
    (data settings G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
    0 < passageTime settings.activity.ν (heldTarget settings) 0 settings.level ∧
    (∀ t : ℝ, settings.level ≤ referenceActivity settings.activity.ν
        (heldTarget settings) 0 t ↔
      passageTime settings.activity.ν (heldTarget settings) 0 settings.level ≤ t) ∧
    (∀ᵐ ω ∂G.μ, ∃ t : ℝ, 0 < t ∧ (global settings G hG ω).event false 0 = some (t, 0)) := by
  have hh := held_positive_hit settings (by
    rw [settings_target]
    norm_num [settings])
  exact ⟨admission settings, common_complete_run settings G hG,
    hh.1, hh.2, ae_first_act settings G hG⟩

/-- Public G02 strict variant. At fixed positive noise, every requested
positive tolerance admits a strictly positive, smaller held arrival gap,
while the actual native first label is certain at a positive finite time.
Sol may instantiate the explicit settings or use the general family lemmas.
All value and relation writes continue; no desired probability is an input. -/
theorem arbitrarily_thin_witness (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      InstanceAdmission (valueMind settings valueWeight) ∧
      (valueData settings valueWeight δ G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
      0 < heldTime settings valueWeight δ 0 ∧
      0 < heldTime settings valueWeight δ 1 - heldTime settings valueWeight δ 0 ∧
      heldTime settings valueWeight δ 1 - heldTime settings valueWeight δ 0 < ε ∧
      (∀ᵐ ω ∂G.μ, ∃ t : ℝ, 0 < t ∧
        (valueGlobal settings valueWeight δ G hG ω).event false 0 = some (t, 0)) := by
  have hh := settings_holds
  have ht := held_gap_tendsto_zero settings valueWeight hh.2.1 hh.2.2
  have hs : ∀ᶠ δ : ℝ in 𝓝 0,
      heldTime settings valueWeight δ 1 - heldTime settings valueWeight δ 0 < ε :=
    (tendsto_order.mp ht).2 ε hε
  have hs' := hs.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hsmall⟩ := (hpos.and hs').exists
  have hgap := held_strict_gap settings hh.1 hh.2.1 hh.2.2 hδ
  exact ⟨δ, hδ, valueMind_admission settings valueWeight,
    value_complete_run settings valueWeight δ G hG, hgap.1, hgap.2, hsmall,
    ae_strict_first_act settings hh.1 hh.2.1 hδ G hG⟩

end
end MindFormal.A699Shared.CommonNoise
