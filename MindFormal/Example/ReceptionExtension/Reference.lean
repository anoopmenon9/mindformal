import MindFormal.Example.ReceptionExtension.Arithmetic
import MindFormal.Example.LearningReferenceBuilder
import MindFormal.Run.ReferenceEnclosure

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

def calendar (h t : ℝ) : Fin 2 → ℝ := if t<h then inputBefore else inputAfter

theorem calendar_measurable (h : ℝ) : Measurable (calendar h) :=
  measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const

theorem calendar_bounds (h t : ℝ) : 0 ≤ calendar h t ∧ ‖calendar h t‖ ≤ 3 := by
  constructor
  · intro i
    fin_cases i <;> unfold calendar <;> split_ifs <;> norm_num [inputBefore,inputAfter]
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr
    intro i
    fin_cases i <;> unfold calendar <;> split_ifs <;> norm_num [inputBefore,inputAfter]

theorem focus_binary (i : Fin 2) : firstFocus i ∈ ({0,1}:Set ℝ) := by
  simp only [firstFocus]
  split_ifs <;> simp

/-- The complete physical regularity used by the reference solver. -/
theorem physical_regular {γ ε h : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) :
    PhysicalCoefficientRegularity (mind γ ε h).drift :=
  canonicalPresence_regular_of_primitives _ (regular hγ hε)
    (admitted hγ hε (show 0 < (1:ℝ) by norm_num)).presence_derivative_lipschitz

/-- Full zero-innovation comparison path at the exact two-interval
calendar. Both writers and D4 are solved by the existing global solver. -/
def reference (γ ε h : ℝ) (hγ : 0 ≤ γ) (hε : 0 < ε) (hh : 0 < h) :
    LearningReference (mind γ ε h).drift ⟨2*h,by positivity⟩ := by
  let H : ℝ≥0 := ⟨2*h,by positivity⟩
  have hr : ∀ l, 0 ≤ (mind γ ε h).drift.rate l := by
    intro l
    norm_num [mind,EquationInstance.drift,data,RationalMind.toInstance]
  have he := physicalDrift_nonexplosion (mind γ ε h).drift (physical_regular hγ hε) hr
    H.coe_nonneg (by norm_num : (0:ℝ) ≤ 3) (calendar h) (fun _ ↦ firstFocus)
    (calendar_measurable h) measurable_const (fun t _ ↦ (calendar_bounds h t).2)
    (fun t _ ↦ (calendar_bounds h t).1) (fun _ _ ↦ focus_binary)
    start.val start.property 0 rfl (fun _ _ _ ↦ rfl)
  exact {
    start := start
    input := calendar h
    mode := fun _ ↦ firstFocus
    input_measurable := calendar_measurable h
    mode_measurable := measurable_const
    input_nonnegative := fun t _ ↦ (calendar_bounds h t).1
    mode_binary := fun _ _ ↦ focus_binary
    path := he.choose
    physical := he.choose_spec.1.2.1
    integrable := he.choose_spec.1.2.2.choose
    equation := he.choose_spec.1.2.2.choose_spec }

/-- The verified comparison is the ordinary full integral equation.
The reference's floor inactivity follows from the existing target theorem. -/
theorem reference_integral {d : MindDriftData (Fin 2) 2 Unit Unit} {H : ℝ≥0}
    (R : LearningReference d H) (t : HorizonTime (H:ℝ)) :
    R.path t=R.start.val+∫ s in (0:ℝ)..(t:ℝ),
      learningForcing d H.coe_nonneg R.input R.mode R.path s := by
  have he := congrArg (fun p : C(HorizonTime (H:ℝ), MindState (Fin 2) 2 Unit Unit) ↦ p t)
    (learningReference_floor_inactive R)
  change R.path t=R.start.val+(∫ s in (0:ℝ)..(t:ℝ),
    learningForcing d H.coe_nonneg R.input R.mode R.path s)+0 at he
  simpa only [add_zero] using he

/-- A source coefficient ball closes by first exit. The state displacement
is derived from the complete field bound, not supplied as a certificate. -/
theorem reference_displacement {d : MindDriftData (Fin 2) 2 Unit Unit} {H : ℝ≥0}
    (R : LearningReference d H) {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (room : b*H < r)
    (field : ∀ t : HorizonTime (H:ℝ), ∀ s : MindState (Fin 2) 2 Unit Unit,
      PhysicalMindState s → ‖s-R.start.val‖ ≤ r →
      ‖assembledDrift d (R.input t) (R.mode t) s‖ ≤ b) :
    ∀ t : HorizonTime (H:ℝ), ‖R.path t-R.start.val‖ ≤ b*(t:ℝ) := by
  let x : C(HorizonTime (H:ℝ), MindState (Fin 2) 2 Unit Unit) :=
    R.path-ContinuousMap.const _ R.start.val
  have hzero : x ⟨0,le_rfl,H.coe_nonneg⟩=0 := by
    change R.path _-R.start.val=0
    rw [learningReference_initial]
    exact sub_self _
  have hprefix (T : HorizonTime (H:ℝ)) (hT : ∀ t, t ≤ T → ‖x t‖ ≤ r) :
      ∀ t, t ≤ T → ‖x t‖ ≤ b*(t:ℝ) := by
    intro t ht
    change ‖R.path t-R.start.val‖ ≤ _
    rw [reference_integral,add_sub_cancel_left]
    suffices hbound : ∀ s ∈ uIoc (0:ℝ) (t:ℝ),
        ‖learningForcing d H.coe_nonneg R.input R.mode R.path s‖ ≤ b by
      simpa only [sub_zero,abs_of_nonneg t.property.1] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    intro s hs
    have hsH : s ∈ Icc 0 (H:ℝ) := by
      rw [uIoc_of_le t.property.1] at hs
      exact ⟨hs.1.le,hs.2.trans t.property.2⟩
    have hst : s ≤ (t:ℝ) := by
      rw [uIoc_of_le t.property.1] at hs
      exact hs.2
    change ‖assembledDrift d (R.input s) (R.mode s)
      (R.path.IccExtend H.coe_nonneg s)‖ ≤ b
    rw [show R.path.IccExtend H.coe_nonneg s=R.path ⟨s,hsH⟩ from Set.IccExtend_of_mem _ _ hsH]
    exact field ⟨s,hsH⟩ _ (R.physical _) (hT _ (hst.trans ht))
  have closed : ∀ t, ‖x t‖ < r := by
    by_contra hn
    push Not at hn
    obtain ⟨T,hT,hex,hpre⟩ := continuousPath_first_exit H.coe_nonneg x
      (by rw [hzero,norm_zero]; exact hr) hn
    have hp := hprefix T hpre T le_rfl
    have hh := mul_le_mul_of_nonneg_left T.property.2 hb
    rw [hex] at hp
    linarith
  exact fun t ↦ hprefix t (fun s _ ↦ (closed s).le) t le_rfl

end
end MindFormal.ReceptionExtension
