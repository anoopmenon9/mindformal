import MindFormal.Chapters.Ch11.RoleQuery
import MindFormal.Example.PageRoleRead
set_option linter.style.header false

/-! PG1.11's score estimates on the original query prefix. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

local notation "E" => experimentWorld P B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

/-- The exact half-rise waiting time in PG1.11. -/
theorem role_half_rise : 0 < Real.log 2 / P.activity.ν ∧
    Real.exp (-P.activity.ν*(Real.log 2 / P.activity.ν)) = (1/2 : ℝ) := by
  refine ⟨div_pos (Real.log_pos (by norm_num)) P.activity.ν_pos, ?_⟩
  rw [show -P.activity.ν*(Real.log 2 / P.activity.ν) = -Real.log 2 by
    field_simp [P.activity.ν_pos.ne']]
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- An original activity innovation measured from a query cut is at most
2b when measured from any later cut. No innovation is reset or re-sampled. -/
theorem role_restarted_noise {a c t b : ℝ} (hac : a ≤ c) (hct : c ≤ t)
    (hnoise : ∀ s ∈ Icc a t, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i)) - (G).driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc c t, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i)) - (G).driver c.toNNReal (.inr (.inl i))| ≤ 2*b := by
  intro s hs i
  exact (abs_sub_le _ ((G).driver a.toNNReal (.inr (.inl i))) _).trans (by
    rw [abs_sub_comm ((G).driver a.toNNReal _) ((G).driver c.toNNReal _)]
    linarith [hnoise s ⟨hac.trans hs.1, hs.2⟩ i, hnoise c ⟨hac, hct⟩ i])

/-- PG1.11: after h_s, direct cue activity exceeds X_o^-. The target bound
is auxiliary and is discharged by `role_cue_target_lower` on the closed cap. -/
theorem role_cue_activity_lower (cue : Fin N) {a t X Q b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hTo : 0 < roleCueTarget P X Q)
    (ht : a + Real.log 2 / P.activity.ν ≤ t)
    (hT : ∀ s ∈ Ioc a t, roleCueTarget P X Q ≤ (G).target cue s)
    (hnoise : ∀ s ∈ Icc a t,
      |(G).driver s.toNNReal (.inr (.inl cue)) -
        (G).driver a.toNNReal (.inr (.inl cue))| ≤ b) :
    roleCueActivity P X Q b ≤ mindActivity ((G).state t) cue := by
  have hh := role_half_rise P
  have hat : a ≤ t := by linarith [hh.1]
  have hu : 0 ≤ max (roleCueTarget P X Q) (1-P.activity.g) :=
    hTo.le.trans (le_max_left _ _)
  have hc := ((G).activity_from_bounds cue ha hat hTo.le hu (le_max_left _ _) hb
    (fun s hs ↦ ⟨hT s hs, ((G).target_bounds cue s).2.le.trans (le_max_right _ _)⟩) hnoise).1
  have he : Real.exp (-P.activity.ν*(t-a)) ≤ (1/2 : ℝ) := by
    rw [← hh.2]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr P.activity.ν_pos.le)
    linarith
  have hstart : 0 ≤ mindActivity ((G).state a) cue := ((G).realPath a).property.1 cue
  change referenceActivity P.activity.ν (roleCueTarget P X Q)
    (mindActivity ((G).state a) cue) (t-a)-2*b ≤ _ at hc
  unfold referenceActivity at hc
  unfold roleCueActivity
  nlinarith [mul_nonneg hstart (Real.exp_pos (-P.activity.ν*(t-a))).le]

/-- PG1.11: the unshown role's entire query prefix stays below U_L.
The entering activity and target caps here are auxiliary, later discharged
by the ready blank and the full-row target calculation. -/
theorem role_left_score_upper (role : Fin N) {a t X Δ x₀ b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hb : 0 ≤ b) (hX : 0 ≤ X) (hΔ : 0 ≤ Δ)
    (hstart : mindActivity ((G).state a) role ≤ x₀)
    (hT : ∀ s ∈ Ioc a t, (G).target role s ≤ roleLeftTarget P X Δ)
    (hnoise : ∀ s ∈ Icc a t,
      |(G).driver s.toNNReal (.inr (.inl role)) -
        (G).driver a.toNNReal (.inr (.inl role))| ≤ b) :
    (G).reads.output (physicalReadState role ((G).realPath t)) ≤
      roleLeftScore P X Δ x₀ b := by
  have hL : 0 ≤ roleLeftTarget P X Δ := by
    have ha := P.a_pos.le
    have hσ := P.activity.σ_pos.le
    unfold roleLeftTarget
    positivity
  have hc := ((G).activity_from_bounds role ha hat (lo := 0) (by norm_num) hL hL hb
    (fun s hs ↦ ⟨((G).target_bounds role s).1, hT s hs⟩) hnoise).2
  have he := (abs_lt.mp (score_error P.a_pos
    (physicalReadState role ((G).realPath t)).val)).2
  change (G).reads.output (physicalReadState role ((G).realPath t)) -
    mindActivity ((G).state t) role < 2*P.a at he
  have hst : 0 ≤ mindActivity ((G).state a) role := ((G).realPath a).property.1 role
  have hexp : Real.exp (-P.activity.ν*(t-a)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.activity.ν_pos.le) (sub_nonneg.mpr hat))
  change referenceActivity P.activity.ν (roleLeftTarget P X Δ)
    (mindActivity ((G).state a) role) (t-a)+2*b ≥ _ at hc
  unfold referenceActivity at hc
  unfold roleLeftScore
  nlinarith [mul_nonneg hL (Real.exp_pos (-P.activity.ν*(t-a))).le,
    mul_nonneg hst (by linarith : 0 ≤ 1-Real.exp (-P.activity.ν*(t-a)))]

/-- PG1.11: the right-role target on the latter query interval gives D_R.
The same original innovation is measured from h_s using the preceding lemma;
both value reads retain their 2χ score allowance. -/
theorem role_right_score_lower (role : Fin N) {a h X Q w Δ b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : Real.log 2 / P.activity.ν ≤ h)
    (hT : ∀ s ∈ Ioc (a + Real.log 2 / P.activity.ν) (a + h),
      roleRightTarget P X Q w Δ b ≤ (G).target role s)
    (hnoise : ∀ s ∈ Icc a (a + h), ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i)) -
        (G).driver a.toNNReal (.inr (.inl i))| ≤ b) :
    roleRightScore P X Q w Δ b h ≤
      (G).reads.output (physicalReadState role ((G).realPath (a + h))) := by
  let c := a + Real.log 2 / P.activity.ν
  have hc0 : 0 ≤ c := by dsimp [c]; linarith [(role_half_rise P).1]
  have hct : c ≤ a + h := by dsimp [c]; linarith
  have hca : a ≤ c := by dsimp [c]; linarith [(role_half_rise P).1]
  have hR : 0 ≤ roleRightTarget P X Q w Δ b := le_max_right _ _
  have hu : 0 ≤ max (roleRightTarget P X Q w Δ b) (1-P.activity.g) :=
    hR.trans (le_max_left _ _)
  have hn := role_restarted_noise P B hB H W ω hca hct hnoise
  have he := ((G).activity_from_bounds role hc0 hct hR hu (le_max_left _ _)
    (mul_nonneg (by norm_num) hb)
    (fun s hs ↦ ⟨hT s hs, ((G).target_bounds role s).2.le.trans (le_max_right _ _)⟩)
    (fun s hs ↦ hn s hs role)).1
  have hs : 0 ≤ mindActivity ((G).state c) role := ((G).realPath c).property.1 role
  have ho := (abs_lt.mp (score_error P.a_pos
    (physicalReadState role ((G).realPath (a + h))).val)).1
  change -(2*P.a) < (G).reads.output (physicalReadState role ((G).realPath (a + h))) -
    mindActivity ((G).state (a + h)) role at ho
  change referenceActivity P.activity.ν (roleRightTarget P X Q w Δ b)
    (mindActivity ((G).state c) role) (a + h-c)-2*(2*b) ≤ _ at he
  have heq : a + h-c = h-Real.log 2 / P.activity.ν := by dsimp [c]; ring
  rw [heq] at he
  unfold referenceActivity at he
  unfold roleRightScore
  nlinarith [mul_nonneg hs (Real.exp_pos (-P.activity.ν*(h-Real.log 2 / P.activity.ν))).le]

end
end MindFormal.Page
