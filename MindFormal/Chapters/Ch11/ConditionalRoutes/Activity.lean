import MindFormal.Example.ConditionalRoutes.QueryBounds
import MindFormal.Chapters.Ch11.RoleBlank

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! Restarted comparisons on the same original reflected activity. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory PageFamily Page
open scoped NNReal

theorem exp_neg_tenth {x : ℝ} (hx : 10 ≤ x) : Real.exp (-x) ≤ 1/10 := by
  have he : (10 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) he

theorem exp_neg_small {x : ℝ} (hx : 160 ≤ x) :
    Real.exp (-x) ≤ 1/10000000000000000 := by
  have h10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
  have hp : (11 : ℝ)^16 ≤ Real.exp 160 := by
    calc
      _ ≤ (Real.exp 10)^16 := pow_le_pow_left₀ (by norm_num) h10 _
      _ = Real.exp 160 := by rw [← Real.exp_nat_mul]; norm_num
  have he : (10000000000000000 : ℝ) ≤ Real.exp x :=
    (show (10000000000000000 : ℝ) ≤ (11 : ℝ)^16 by norm_num).trans
      (hp.trans (Real.exp_le_exp.mpr hx))
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 10000000000000000) he

theorem blank_number :
    roleBlankBound parameters 1 relationCap (2*noiseLevel) ((ready : ℝ)-blank) ≤
      1/100000000000000 := by
  have he := exp_neg_small (x := parameters.activity.ν*
    (1-11*relationCap/parameters.activity.σ)*((ready : ℝ)-blank)) (by
      norm_num [parameters,PageRole.parameters,relationCap,ready,blank])
  unfold roleBlankBound
  norm_num [parameters,PageRole.parameters,relationCap,noiseLevel,ready,blank] at he ⊢
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B)
  (negative task : Bool) (ω : Ω)

local notation "E" => experimentWorld parameters B hB horizon (world B negative task)
local notation "G" => StateExperiment.supportHistory (experimentWorld parameters B hB horizon (world B negative task)) ω

/-- The bound covers the actual regulator and the original increment from a.
It assumes only a target bound, later proved with the entire pool. -/
theorem activity_lower (i : Content) {a t L b : ℝ}
    (ha : 0 ≤ a) (hwait : a+1/10000000 ≤ t) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hT : ∀ s ∈ Ioc a t, L ≤ (G).target i s)
    (hn : ∀ s ∈ Icc a t, |(G).driver s.toNNReal (.inr (.inl i))-
      (G).driver a.toNNReal (.inr (.inl i))| ≤ b) :
    (9/10)*L-2*b ≤ mindActivity ((G).state t) i := by
  have hat : a ≤ t := by linarith
  have hu : 0 ≤ max L (1-parameters.activity.g) := hL.trans (le_max_left _ _)
  have hc := ((G).activity_from_bounds i ha hat hL hu (le_max_left _ _) hb
    (fun s hs ↦ ⟨hT s hs,((G).target_bounds i s).2.le.trans (le_max_right _ _)⟩) hn).1
  have he : Real.exp (-parameters.activity.ν*(t-a)) ≤ 1/10 := by
    rw [show -parameters.activity.ν*(t-a) = -(parameters.activity.ν*(t-a)) by ring]
    apply exp_neg_tenth
    norm_num [parameters,PageRole.parameters] at ⊢
    linarith
  have hs : 0 ≤ mindActivity ((G).state a) i := ((G).realPath a).property.1 i
  change referenceActivity parameters.activity.ν L (mindActivity ((G).state a) i) (t-a)-2*b ≤ _ at hc
  unfold referenceActivity at hc
  nlinarith [mul_nonneg hs (Real.exp_pos (-parameters.activity.ν*(t-a))).le,
    mul_nonneg hL (by linarith : 0 ≤ 1/10-Real.exp (-parameters.activity.ν*(t-a)))]

theorem activity_upper (i : Content) {a t L x₀ b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hs : mindActivity ((G).state a) i ≤ x₀)
    (hT : ∀ s ∈ Ioc a t, (G).target i s ≤ L)
    (hn : ∀ s ∈ Icc a t, |(G).driver s.toNNReal (.inr (.inl i))-
      (G).driver a.toNNReal (.inr (.inl i))| ≤ b) :
    mindActivity ((G).state t) i ≤ x₀+L+2*b := by
  have hc := ((G).activity_from_bounds i ha hat (lo := 0) (by norm_num) hL hL hb
    (fun s hs ↦ ⟨((G).target_bounds i s).1,hT s hs⟩) hn).2
  have hstart : 0 ≤ mindActivity ((G).state a) i := ((G).realPath a).property.1 i
  have he : Real.exp (-parameters.activity.ν*(t-a)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr parameters.activity.ν_pos.le) (sub_nonneg.mpr hat))
  change referenceActivity parameters.activity.ν L (mindActivity ((G).state a) i) (t-a)+2*b ≥ _ at hc
  unfold referenceActivity at hc
  nlinarith [mul_nonneg hL (Real.exp_pos (-parameters.activity.ν*(t-a))).le,
    mul_nonneg hstart (by linarith : 0 ≤ 1-Real.exp (-parameters.activity.ν*(t-a)))]

theorem output_error (i : Content) (t : ℝ) :
    |(G).reads.output (physicalReadState i ((G).realPath t))-
      mindActivity ((G).state t) i| < 2*parameters.a :=
  score_error parameters.a_pos _

end
end MindFormal.ConditionalRoutes.Acquired
