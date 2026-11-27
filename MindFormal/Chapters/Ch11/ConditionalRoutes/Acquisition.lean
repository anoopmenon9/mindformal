import MindFormal.Example.ConditionalRoutes.AcquiredDisplay
import MindFormal.Example.ConditionalRoutes.QueryBounds
import MindFormal.Chapters.Ch11.RoleLearned

set_option linter.style.header false
set_option linter.style.longLine false

/-! The complete learned rows follow from the ordinary finite preparation.
The comparison dose retains the original path's actual moving gain. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory PageFamily Page Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def AcquiredAt (negative : Bool) (z : MindState Content 2 Unit Unit) : Prop :=
  learned-acquisitionError ≤ mindRelation z endorse (premise negative) ∧
  (∀ i j, -acquisitionError ≤ mindRelation z i j) ∧
  (∀ j ∈ queryMask (!negative), |mindRelation z endorse j| ≤ acquisitionError) ∧
  (∀ j, |mindRelation z decline j| ≤ acquisitionError) ∧
  (∀ i j, |mindRelation z i j| ≤ relationCap)

theorem dose_lower_number (negative : Bool) :
    learned ≤ parameters.m*((1-parameters.β)*1+parameters.β*demoTarget negative)*
      demoTarget negative*(1-(1-Real.exp (-parameters.rate*1))/parameters.rate) := by
  have he : 0 ≤ Real.exp (-10) := (Real.exp_pos _).le
  cases negative <;> norm_num [learned,parameters,PageRole.parameters,demoTarget] at ⊢ <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B) (negative task : Bool)

local notation "E" => experimentWorld parameters B hB horizon (world B negative task)

theorem opposite_dose_zero (ω : Ω) (j : Content) (hj : j ∈ queryMask (!negative)) :
    roleDose parameters B hB horizon (world B negative task) ω cut (inputJump negative)
      (targetJump negative) endorse j ready = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards [] with s hs
  rw [uIoc_of_le ready.coe_nonneg] at hs
  by_cases hs1 : s ≤ 1
  · have hz : expConv parameters.rate 0 (fun r ↦ target negative r j) s = 0 := by
      unfold expConv
      have hi : (∫ r in (0 : ℝ)..s, Real.exp (parameters.rate*r)*target negative r j) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards [] with r hr
        rw [uIoc_of_le hs.1.le] at hr
        rw [opposite_target_zero negative ⟨hr.1.le,hr.2.trans hs1⟩ j hj,mul_zero]
      rw [hi]
      ring
    change _ * expConv parameters.rate 0 (fun r ↦ target negative r j) s * _ = 0
    rw [hz,mul_zero,zero_mul]
  · have hu := endorse_after negative (lt_of_not_ge hs1)
    change _ * _ * ((1-parameters.β)*display negative s endorse+parameters.β*target negative s endorse) = 0
    rw [hu.1,hu.2]
    ring

theorem acquisition_bounds :
    ∀ᵐ ω ∂B.μ,
      (∀ s ∈ Icc (0 : ℝ) ready, ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ noiseLevel) →
      (∀ s ∈ Icc (0 : ℝ) ready, ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ noiseLevel) →
      (∀ t ∈ Icc (0 : ℝ) ready, ∀ i j,
        |mindRelation (((E).supportHistory ω).state t) i j| < relationCap) ∧
      AcquiredAt negative (((E).supportHistory ω).state ready) := by
  have hclose : roleDoseBound parameters 1 1 ready+
      roleLinkError parameters 1 1 relationCap (jumpVariation cut (targetJump negative) ready)
        noiseLevel noiseLevel ready < relationCap := by
    have hm := (role_budgets_mono parameters (Kw := relationCap) (bx := noiseLevel)
      (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num [relationCap]) (by norm_num [noiseLevel])
      (variation_bound negative ready) (le_refl (ready : ℝ)) (bw := noiseLevel)).2.1
    exact (add_le_add le_rfl (hm.trans acquisition_numbers.1)).trans_lt acquisition_numbers.2.1
  have hp := role_prefix_certificate parameters B hB horizon (world B negative task) ready
    cut (inputJump negative) (targetJump negative) cut_nonneg rfl
    (U := 1) (X := 1) (Kw := relationCap) (bx := noiseLevel) (bw := noiseLevel) (by norm_num)
    (by norm_num [noiseLevel]) (by norm_num [relationCap]) acquisition_numbers.2.2.1
    (fun s _ i ↦ display_bounds negative s i)
    (fun s _ i ↦ congrFun (display_model negative s) i)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun s hs hist _ i ↦
      world_acquisition B negative task hs.2 hist ω i) hclose
  filter_upwards [hp] with ω hp hx hw
  have hc := hp hx hw
  have he := (hc ready ⟨ready.coe_nonneg,le_rfl⟩).2.2
  have hΔ : roleLinkError parameters 1 1 relationCap
      (jumpVariation cut (targetJump negative) ready) noiseLevel noiseLevel ready ≤ acquisitionError :=
    ((role_budgets_mono parameters (Kw := relationCap) (bx := noiseLevel)
      (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num [relationCap]) (by norm_num [noiseLevel])
      (variation_bound negative ready) (le_refl (ready : ℝ)) (bw := noiseLevel)).2.1).trans acquisition_numbers.1
  have hd := role_dose_plateaux_lower parameters B hB horizon (world B negative task) ω
    cut (inputJump negative) (targetJump negative) ready.coe_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    (show 0 ≤ demoTarget negative by cases negative <;> norm_num [demoTarget,parameters,PageRole.parameters])
    (by norm_num : (0 : ℝ) ≤ 1) (fun _ : Unit ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num [ready]) (by intro k l h; exact False.elim (h (Subsingleton.elim k l)))
    (fun s _ i ↦ (display_bounds negative s i).1)
    (fun s _ i ↦ congrFun (display_model negative s) i) endorse (premise negative)
    (fun _ s hs ↦ teaching_plateau negative (by simpa only [zero_add] using hs))
  simp only [Fintype.card_unique,Nat.cast_one,one_mul] at hd
  refine ⟨fun t ht i j ↦ (hc t ht).1 i j,?_,?_,?_,?_,?_⟩
  · have hlow := dose_lower_number negative
    linarith [(abs_le.mp (he endorse (premise negative))).1]
  · intro i j
    have hn := (role_dose_bounds parameters B hB horizon (world B negative task) ω cut
      (inputJump negative) (targetJump negative) ready.coe_nonneg
      (X := 1) (by norm_num [parameters,PageRole.parameters])
      (fun s _ k ↦ display_bounds negative s k)
      (fun s _ k ↦ congrFun (display_model negative s) k) i j).1
    linarith [(abs_le.mp (he i j)).1]
  · intro j hj
    have hz := opposite_dose_zero B hB negative task ω j hj
    simpa only [hz,sub_zero] using (he endorse j).trans hΔ
  · intro j
    have hz := role_dose_absent parameters B hB horizon (world B negative task) ω cut
      (inputJump negative) (targetJump negative) ready.coe_nonneg
      (fun s _ i ↦ congrFun (display_model negative s) i) decline j
      (fun s _ ↦ decline_absent negative s)
    simpa only [hz,sub_zero] using (he decline j).trans hΔ
  · exact fun i j ↦ ((hc ready ⟨ready.coe_nonneg,le_rfl⟩).1 i j).le

end
end MindFormal.ConditionalRoutes.Acquired
