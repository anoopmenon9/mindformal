import MindFormal.Chapters.Ch11.RoleScores
set_option linter.style.header false

/-! The query's score bounds up to its first native act. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

/-- The correct-role deadline bound, with every adverse row entry retained.
The entering row and continuation bounds are discharged in the certificate. -/
theorem role_query_right_deadline (right cue : Fin N)
    {a h X Q D J w bx b : ℝ} (ha : 0 ≤ a)
    (hbx : 0 ≤ bx) (hb : 0 ≤ b) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hX : 1 - P.activity.g + 2 * bx ≤ X) (hTo : 0 < roleCueTarget P X Q)
    (hh : Real.log 2 / P.activity.ν ≤ h) (hw : D + J ≤ w)
    (hnoise : ∀ s ∈ Icc 0 (a + h), ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hrestart : ∀ s ∈ Icc a (a + h), ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i)) - (G).driver a.toNNReal (.inr (.inl i))| ≤ b)
    (hcap : ∀ s ∈ Icc a (a + h), ∀ i j, |mindRelation ((G).state s) i j| ≤ Q)
    (hchange : ∀ s ∈ Icc a (a + h), ∀ i j,
      |mindRelation ((G).state s) i j - mindRelation ((G).state a) i j| ≤ J)
    (hright : w - D ≤ mindRelation ((G).state a) right cue)
    (hrow : ∀ j, -D ≤ mindRelation ((G).state a) right j)
    (hinput : ∀ s ∈ Ioc a (a + h), ∀ i, |(G).input s i - roleCueInput P cue i| ≤ P.a) :
    roleRightScore P X Q w (D + J) b h ≤
      (G).reads.output (physicalReadState right ((G).realPath (a + h))) := by
  have hcaps := role_activity_trace_caps P B hB H W ω hbx hX hnoise
  have hDJ : 0 ≤ D + J := add_nonneg hD hJ
  have hcue : ∀ s ∈ Ioc a (a + h), roleCueTarget P X Q ≤ (G).target cue s := by
    intro s hs
    have hs' : s ∈ Icc a (a + h) := ⟨hs.1.le,hs.2⟩
    exact role_cue_target_lower P ((G).state s) ((G).input s) ((G).pulse s) cue
      ((G).realPath s).property (fun j ↦ (hcaps s ⟨ha.trans hs.1.le,hs'.2⟩ j).1.2)
      (fun j ↦ (hcaps s ⟨ha.trans hs.1.le,hs'.2⟩ j).2.2) (hcap s hs')
      ((G).input_nonneg s) (hinput s hs) ((G).pulse_mem s)
  apply role_right_score_lower P B hB H W ω right ha hb hh
  · intro s hs
    have hsa : a ≤ s := by linarith [(role_half_rise P).1,hs.1]
    have hs' : s ∈ Icc a (a + h) := ⟨hsa,hs.2⟩
    have hso : s ∈ Ioc a (a + h) := ⟨by linarith [(role_half_rise P).1,hs.1],hs.2⟩
    have hxcue := role_cue_activity_lower P B hB H W ω cue ha hb hTo hs.1.le
      (fun r hr ↦ hcue r ⟨hr.1,hr.2.trans hs.2⟩)
      (fun r hr ↦ hrestart r ⟨hr.1,hr.2.trans hs.2⟩ cue)
    apply role_right_target_lower P ((G).state s) ((G).input s) ((G).pulse s) right cue
      ((G).realPath s).property (fun j ↦ (hcaps s ⟨ha.trans hsa,hs.2⟩ j).1.2)
      (fun j ↦ (hcaps s ⟨ha.trans hsa,hs.2⟩ j).2.2) (hcap s hs')
      ((G).input_nonneg s) (hinput s hso) ((G).pulse_mem s) hw hDJ
    · linarith [(abs_le.mp (hchange s hs' right cue)).1]
    · intro j _
      linarith [(abs_le.mp (hchange s hs' right j)).1,hrow j]
    · exact hxcue
  · exact hrestart


/-- The unshown-role prefix estimate, independently of a competing
learned role. Its row and entering-activity premises are auxiliary and are
discharged by the general acquisition and blank certificates. -/
theorem role_query_left_prefix (left cue : Fin N) (hlc : left ≠ cue)
    {a h t X D J x₀ bx b : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a (a + h))
    (hbx : 0 ≤ bx) (hb : 0 ≤ b) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hX : 1 - P.activity.g + 2 * bx ≤ X)
    (hnoise : ∀ s ∈ Icc 0 (a + h), ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hrestart : ∀ s ∈ Icc a (a + h), ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i)) - (G).driver a.toNNReal (.inr (.inl i))| ≤ b)
    (hchange : ∀ s ∈ Icc a (a + h), ∀ i j,
      |mindRelation ((G).state s) i j - mindRelation ((G).state a) i j| ≤ J)
    (hleft : ∀ j, |mindRelation ((G).state a) left j| ≤ D)
    (hx₀ : mindActivity ((G).state a) left ≤ x₀)
    (hinput : ∀ s ∈ Ioc a t, ∀ i, |(G).input s i - roleCueInput P cue i| ≤ P.a) :
    (G).reads.output (physicalReadState left ((G).realPath t)) ≤
      roleLeftScore P X (D + J) x₀ b := by
  have hcaps := role_activity_trace_caps P B hB H W ω hbx hX hnoise
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hDJ : 0 ≤ D + J := add_nonneg hD hJ
  have hrowL : ∀ s ∈ Icc a (a + h), ∀ j, |mindRelation ((G).state s) left j| ≤ D + J := by
    intro s hs j
    have he := abs_sub_le (mindRelation ((G).state s) left j)
      (mindRelation ((G).state a) left j) 0
    simp only [sub_zero] at he
    linarith [hchange s hs left j, hleft j]
  apply role_left_score_upper P B hB H W ω left ha ht.1 hb hX0 hDJ hx₀
  · intro s hs
    have hs' : s ∈ Icc a (a + h) := ⟨hs.1.le,hs.2.trans ht.2⟩
    exact role_left_target_upper P ((G).state s) ((G).input s) ((G).pulse s) left cue hlc
      ((G).realPath s).property (fun j ↦ (hcaps s ⟨ha.trans hs.1.le,hs'.2⟩ j).1.2)
      (hcaps s ⟨ha.trans hs.1.le,hs'.2⟩ left).2.2 (hrowL s hs')
      ((G).input_nonneg s) (hinput s hs left) ((G).pulse_mem s left) hDJ
  · exact fun s hs ↦ hrestart s ⟨hs.1,hs.2.trans ht.2⟩ left

/-- Auxiliary composition of PG1.10 and PG1.11. Every entering row and
the entering activity are discharged by acquisition and the ready blank in
the final theorem. The cue hold is needed only until the queried prefix t. -/
theorem role_query_read_prefix (right left cue : Fin N) (hlc : left ≠ cue)
    {a h t X Q D J w x₀ bx b : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a (a + h))
    (hbx : 0 ≤ bx) (hb : 0 ≤ b) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hX : 1 - P.activity.g + 2 * bx ≤ X) (hTo : 0 < roleCueTarget P X Q)
    (hh : Real.log 2 / P.activity.ν ≤ h) (hw : D + J ≤ w)
    (hnoise : ∀ s ∈ Icc 0 (a + h), ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hrestart : ∀ s ∈ Icc a (a + h), ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i)) - (G).driver a.toNNReal (.inr (.inl i))| ≤ b)
    (hcap : ∀ s ∈ Icc a (a + h), ∀ i j, |mindRelation ((G).state s) i j| ≤ Q)
    (hchange : ∀ s ∈ Icc a (a + h), ∀ i j,
      |mindRelation ((G).state s) i j - mindRelation ((G).state a) i j| ≤ J)
    (hright : w - D ≤ mindRelation ((G).state a) right cue)
    (hrow : ∀ j, -D ≤ mindRelation ((G).state a) right j)
    (hleft : ∀ j, |mindRelation ((G).state a) left j| ≤ D)
    (hx₀ : mindActivity ((G).state a) left ≤ x₀)
    (hinput : ∀ s ∈ Ioc a t, ∀ i, |(G).input s i - roleCueInput P cue i| ≤ P.a) :
    (G).reads.output (physicalReadState left ((G).realPath t)) ≤
        roleLeftScore P X (D + J) x₀ b ∧
      (t = a + h → roleRightScore P X Q w (D + J) b h ≤
        (G).reads.output (physicalReadState right ((G).realPath t))) := by
  constructor
  · exact role_query_left_prefix P B hB H W ω left cue hlc ha ht hbx hb hD hJ hX
      hnoise hrestart hchange hleft hx₀ hinput
  · intro he
    subst t
    exact role_query_right_deadline P B hB H W ω right cue ha hbx hb hD hJ hX hTo hh hw
      hnoise hrestart hcap hchange hright hrow hinput

end
end MindFormal.Page
