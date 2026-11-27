import MindFormal.Chapters.Ch11.RoleBlank
set_option linter.style.header false

/-! The copy is perceived by the same physical state and awareness read. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

local notation "E" => experimentWorld P B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

/-- A presented literal rises above the copy bound with the original
innovation. The relation cap and input hold here are auxiliary and are
discharged by the query/copy closure and the interface's presentation hold. -/
theorem role_presented_activity_lower (literal : Fin N) {a t X Q bx b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hbx : 0 ≤ bx) (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * bx ≤ X) (hTo : 0 ≤ roleCueTarget P X Q)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hrestart : ∀ s ∈ Icc a t, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i)) - (G).driver a.toNNReal (.inr (.inl i))| ≤ b)
    (hcap : ∀ s ∈ Ioc a t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Q)
    (hinput : ∀ s ∈ Ioc a t, ∀ i,
      |(G).input s i - roleCueInput P literal i| ≤ P.a) :
    roleCueTarget P X Q*(1-Real.exp (-P.activity.ν*(t-a)))-4*b ≤
      mindActivity ((G).state t) literal := by
  have hcaps := role_activity_trace_caps P B hB H W ω hbx hX hnoise
  have hT : ∀ s ∈ Ioc a t, roleCueTarget P X Q ≤ (G).target literal s := by
    intro s hs
    exact role_cue_target_lower P ((G).state s) ((G).input s) ((G).pulse s) literal
      ((G).realPath s).property (fun j ↦ (hcaps s ⟨ha.trans hs.1.le,hs.2⟩ j).1.2)
      (fun j ↦ (hcaps s ⟨ha.trans hs.1.le,hs.2⟩ j).2.2) (hcap s hs)
      ((G).input_nonneg s) (hinput s hs) ((G).pulse_mem s)
  have hu : 0 ≤ max (roleCueTarget P X Q) (1-P.activity.g) :=
    hTo.trans (le_max_left _ _)
  have he := ((G).activity_from_bounds literal ha hat hTo hu (le_max_left _ _) hb
    (fun s hs ↦ ⟨hT s hs, ((G).target_bounds literal s).2.le.trans (le_max_right _ _)⟩)
    (fun s hs ↦ hrestart s hs literal)).1
  have hstart : 0 ≤ mindActivity ((G).state a) literal := ((G).realPath a).property.1 literal
  change referenceActivity P.activity.ν (roleCueTarget P X Q)
    (mindActivity ((G).state a) literal) (t-a)-2*b ≤ _ at he
  unfold referenceActivity at he
  nlinarith [mul_nonneg hstart (Real.exp_pos (-P.activity.ν*(t-a))).le]

end
end MindFormal.Page
