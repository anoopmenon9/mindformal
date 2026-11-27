import MindFormal.Run.A881RecallReports.WrongDetail

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Actual first consumer of native_recall_bank at a detail-question
release. The full signed learning bill, not a supplied reversed endpoint,
forces the wrong answer; all setting rows retain their native budgets. -/
theorem native_learned_wrong_detail (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (e d c : Fin (N a)) (H : ℝ≥0)
    (helo : (E.normal.range a).lower (.inr (.inl e)) = some 0)
    (heup : (E.normal.range a).upper (.inr (.inl e)) = none)
    (hdlo : (E.normal.range a).lower (.inr (.inl d)) = some 0)
    (hdup : (E.normal.range a).upper (.inr (.inl d)) = none) :
    ∀ᵐ ω ∂μ, ∀ (kw kp : ℕ) (td : ℝ≥0) (S : Set ℝ),
      td ≤ (E.equations.window kw).time ω → MeasurableSet S →
      ∀ aLo pLo pHi wHi error prediction inactive mLo gaps be bd : ℝ,
      (∀ u ∈ Icc (0 : ℝ) td, u ∈ S →
        BindingEnclosure E a ω e c u.toNNReal u.toNNReal aLo pLo pHi wHi error mLo) →
      (∀ u ∈ Icc (0 : ℝ) td, u ∈ S →
        OmissionEnclosure E a ω d c u.toNNReal u.toNNReal pLo pHi prediction inactive mLo) →
      (∀ u ∈ Icc (0 : ℝ) td, u ∈ S → E.observed.input u.toNNReal ω a e = 0) →
      -gaps ≤ (∫ u in (0 : ℝ)..td, Sᶜ.indicator (fun v ↦
        writer E a ω v.toNNReal (.inl (e, c)) - writer E a ω v.toNNReal (.inl (d, c))) u) →
      |innovation E kw a (.inl (e, c)) ω td - innovation E kw a (.inl (e, c)) ω 0| ≤ be →
      |innovation E kw a (.inl (d, c)) ω td - innovation E kw a (.inl (d, c)) ω 0| ≤ bd →
      ∀ (h eb dT b J₀ Xc : ℝ) (Jcmp : Fin (N a) → ℝ),
      0 ≤ h → (td : ℝ) + h ≤ H → 0 ≤ b →
      DetailProbePremises E a e d c H kp td h eb dT b J₀ Xc Jcmp ω →
      let P := pool (E.observed.member a).activity.σ Jcmp
      let gain := detailGain E a h Xc P
      0 ≤ gain →
      let bill := mLo *
        (bindingMargin (E.observed.member a).β aLo pLo pHi wHi error +
          omissionMargin (E.observed.member a).β pLo pHi prediction inactive) *
        (∫ u in (0 : ℝ)..td, S.indicator (fun _ ↦ (1 : ℝ)) u) - be - bd - gaps
      detailError E a h eb dT b < gain *
        (mindRelation (E.observed.path a 0 ω) e c - mindRelation (E.observed.path a 0 ω) d c + bill) →
      ((nativeClock E a H ω false).search kp).event = some ((td : ℝ) + h, e) ∧
      (∀ u ∈ Icc (0 : ℝ) td, u ∈ S →
        E.observed.input u.toNNReal ω a e = 0 ∧ 0 < activityPath E a e ω u) ∧
      (∀ (i j : Fin (N a)) (F b threshold : ℝ),
        (∀ u ∈ Icc (0 : ℝ) td, |writer E a ω u.toNNReal (.inl (i, j))| ≤ F) →
        |innovation E kw a (.inl (i, j)) ω td - innovation E kw a (.inl (i, j)) ω 0| ≤ b →
        threshold + F * td + b ≤ mindRelation (E.observed.path a 0 ω) i j →
        threshold ≤ mindRelation (E.observed.path a td ω) i j) := by
  filter_upwards [CompanionSearch.native_recall_bank E floor,
    native_detail_probe E a e d c H helo heup hdlo hdup]
    with ω hlearn hprobe kw kp td S htd hS aLo pLo pHi wHi error prediction inactive mLo
      gaps be bd hbind homit hinternal hgaps hne hnd h eb dT b J₀ Xc Jcmp hh hH hb p
  dsimp only
  intro hgain hsep
  obtain ⟨hgap, hretain⟩ := hlearn kw a td htd e d c S hS aLo pLo pHi wHi error
    prediction inactive mLo gaps be bd hbind homit hgaps hne hnd
  have hp := hprobe kp td h eb dT b J₀ Xc Jcmp td.coe_nonneg hh hH hb p
  have hwe : (td : ℝ).toNNReal = td := Real.toNNReal_coe
  have hmul := mul_le_mul_of_nonneg_left hgap hgain
  have hwin := hp.2.1 (by rw [hwe]; exact hsep.trans_le hmul)
  refine ⟨hwin, ?_, hretain⟩
  intro u hu hs
  have en := hbind u hu hs
  have htime : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
  have hx := (en.bounds u (by simp only [htime, mem_Icc, le_refl, and_self])).2.2.1
  exact ⟨hinternal u hu hs, en.activity_positive.trans_le hx⟩

end
end MindFormal.A881RecallReports
