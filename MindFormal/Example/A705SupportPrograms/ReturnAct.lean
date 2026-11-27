import MindFormal.Example.A705SupportPrograms.ReturnVariation

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The actual first act on a sample path: a path within `ε` of the reference on `[0, δ]`
crosses the threshold first at some `τ ∈ (0, δ)`, which is the native `V` act; `|τ - t*|`
is at most `10 ‖scoreL‖ ε`; and the sign of `τ - t*` follows the projected linear response. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory Metric ResponsiveSearch Filter Topology
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

theorem Obar_delta_gap : (C.a : ℝ) < Obar C.δ := C.hafter C.δ ⟨C.htδ, le_rfl⟩

theorem score_close {x y : Coord → ℝ} : |scoreL x - scoreL y| ≤ ‖scoreL‖ * ‖x - y‖ := by
  rw [← map_sub, ← Real.norm_eq_abs]; exact scoreL.le_opNorm _

/-- The first crossing of a path near the reference. -/
theorem first_crossing {x : ℝ → Coord → ℝ} (hx : Continuous x) (hx0 : x 0 = s0) {ε : ℝ}
    (hε : ‖scoreL‖ * ε < Obar C.δ - C.a) (hclose : ∀ t ∈ Icc 0 C.δ, ‖x t - ybar t‖ ≤ ε) :
    ∃ τ ∈ Ioo 0 C.δ, scoreL (x τ) = C.a ∧ (∀ s ∈ Ico 0 τ, scoreL (x s) < C.a) ∧
      |τ - C.tstar| ≤ 10 * (‖scoreL‖ * ε) := by
  have hT := C.hδT
  set S := {t ∈ Icc 0 C.δ | (C.a : ℝ) ≤ scoreL (x t)} with hS
  have hsc : Continuous fun t ↦ scoreL (x t) := scoreL.continuous.comp hx
  have hScl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hsc)
  have hδS : C.δ ∈ S := by
    refine ⟨⟨C.hδ.le, le_rfl⟩, ?_⟩
    have := score_close (x := x C.δ) (y := ybar C.δ)
    have h2 := mul_le_mul_of_nonneg_left (hclose C.δ ⟨C.hδ.le, le_rfl⟩) (norm_nonneg scoreL)
    unfold Obar at hε
    linarith [(abs_le.mp this).1]
  have hne : S.Nonempty := ⟨C.δ, hδS⟩
  have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  set τ := sInf S
  have hτS : τ ∈ S := hScl.csInf_mem hne hbdd
  have hx0s : scoreL (x 0) = 299 / 1000 := by
    rw [hx0, scoreL_apply]; norm_num [s0, start, mindActivity, mindValue]
  have hτ0 : 0 < τ := by
    rcases eq_or_lt_of_le hτS.1.1 with h | h
    · have := hτS.2; rw [← h, hx0s] at this; linarith [C.ha1]
    · exact h
  have hbefore : ∀ s ∈ Ico 0 τ, scoreL (x s) < C.a := by
    intro s hs
    by_contra hns
    push Not at hns
    have : s ∈ S := ⟨⟨hs.1, (hs.2.trans_le (csInf_le hbdd hδS)).le⟩, hns⟩
    have := csInf_le hbdd this
    linarith [hs.2]
  have hτa : scoreL (x τ) = C.a := by
    apply le_antisymm _ hτS.2
    have hcw : ContinuousWithinAt (fun t ↦ scoreL (x t)) (Ico 0 τ) τ := hsc.continuousWithinAt
    have hcl : τ ∈ closure (Ico 0 τ) := by rw [closure_Ico hτ0.ne]; exact ⟨hτ0.le, le_rfl⟩
    exact ContinuousWithinAt.closure_le hcl hcw continuousWithinAt_const (fun s hs ↦ (hbefore s hs).le)
  have hτδ : τ < C.δ := by
    rcases eq_or_lt_of_le hτS.1.2 with h | h
    · have := hτa; rw [h] at this
      have h1 := score_close (x := x C.δ) (y := ybar C.δ)
      have h2 := mul_le_mul_of_nonneg_left (hclose C.δ ⟨C.hδ.le, le_rfl⟩) (norm_nonneg scoreL)
      unfold Obar at hε
      linarith [(abs_le.mp h1).1]
    · exact h
  refine ⟨τ, ⟨hτ0, hτδ⟩, hτa, hbefore, ?_⟩
  -- the reference's slope converts the score gap into a time gap
  have h1 := score_close (x := x τ) (y := ybar τ)
  have h2 := mul_le_mul_of_nonneg_left (hclose τ ⟨hτ0.le, hτδ.le⟩) (norm_nonneg scoreL)
  have hgap : |Obar τ - C.a| ≤ ‖scoreL‖ * ε := by
    rw [← hτa]; unfold Obar; rw [abs_sub_comm]; exact h1.trans h2
  have hts : C.tstar ∈ Icc 0 C.δ := ⟨C.ht0.le, C.htδ.le⟩
  have hτI : τ ∈ Icc 0 C.δ := ⟨hτ0.le, hτδ.le⟩
  rw [abs_le] at hgap
  rcases le_total τ C.tstar with h | h
  · have := C.hmono τ hτI C.tstar hts h
    rw [C.hcross] at this
    rw [abs_of_nonpos (by linarith)]
    linarith [hgap.1]
  · have := C.hmono C.tstar hts τ hτI h
    rw [C.hcross] at this
    rw [abs_of_nonneg (by linarith)]
    linarith [hgap.2]

variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

/-- The actual run's first native `V` act is the first crossing. -/
theorem actual_first_act (χ : ℝ) (hχ : 0 < χ) (ω : Ω) (H : ℝ≥0) {τ : ℝ} (hτ : τ ∈ Ioo 0 C.δ) (hτH : τ ≤ H)
    (hτa : scoreL (((expR G hG χ hχ).supportHistory ω).state τ) = C.a)
    (hbefore : ∀ s ∈ Ico 0 τ, scoreL (((expR G hG χ hχ).supportHistory ω).state s) < C.a) :
    ((((expR G hG χ hχ).supportHistory ω).native H false).search 0).event = some (τ, 1) := by
  let R := (expR G hG χ hχ).supportHistory ω
  have hsc (t : ℝ) : R.reads.scores false (R.realPath t) 1 = scoreL (R.state t) := by
    rw [actual_score, scoreL_apply]
  have hguard (t : ℝ) (j : Fin 3) : R.reads.guards false (R.realPath t) j =
      if j = 1 then R.reads.scores false (R.realPath t) 1 - (C.a : ℝ) else -1 := by
    change (if (mind χ C.a).reads.outputs j then R.reads.scores false (R.realPath t) j - ((C.a : ℚ) : ℝ) else -1) = _
    by_cases hj : j = 1
    · subst hj; simp [mind, RationalMind.toInstance, data]
    · have : (mind χ C.a).reads.outputs j = false := by
        fin_cases j <;> simp_all [mind, RationalMind.toInstance, data]
      rw [this, ite_eq_right hj]; rfl
  obtain ⟨t, ht, he⟩ := native_first_certificate ((R.native H false).search 0) 1
    (L := τ) (U := τ) (by rw [(R.native H false).initial_release]; exact hτ.1.le) hτH
    (fun s hs hlt j ↦ by
      rw [(R.native H false).initial_release] at hs
      rw [hguard]
      split_ifs with hj
      · rw [hsc]; linarith [hbefore s ⟨hs, hlt⟩]
      · norm_num)
    (by rw [hguard, ite_eq_left rfl, hsc, hτa, sub_self])
    (fun s hs j hj hq ↦ by rw [hguard, ite_eq_right hj] at hq; norm_num at hq)
  have : t = τ := le_antisymm ht.2 ht.1
  rw [this] at he
  exact he

end
end MindFormal.A705SupportPrograms.Return
