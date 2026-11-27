import MindFormal.Chapters.Ch20.OmissionTests.Weakening

set_option linter.style.header false

/-! Bounds for the source cue's self-coordinate in the 04.18 construction.
The prediction term and the binding term of II are both retained. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- An upper bound for the full self forcing. `adverse` pays every other
incoming column that could make the prediction more negative. -/
theorem self_forcing_upper {β m p e other x pp E X adverse : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m) (hp : 0 ≤ p)
    (hpp : p ≤ pp) (he : e ≤ E) (ho : -adverse ≤ other)
    (hx : x ≤ X) (hE : 0 ≤ E + adverse) (hX : 0 ≤ X) :
    writerForcing β m p e other x ≤
      m * pp * ((1 - β) * (E + adverse) + β * X) := by
  have hb : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hbase : (1 - β) * (e - other) + β * x ≤
      (1 - β) * (E + adverse) + β * X := by
    nlinarith [mul_le_mul_of_nonneg_left (show e - other ≤ E + adverse by linarith) hb,
      mul_le_mul_of_nonneg_left hx hβ.1]
  have hn : 0 ≤ (1 - β) * (E + adverse) + β * X :=
    add_nonneg (mul_nonneg hb hE) (mul_nonneg hβ.1 hX)
  unfold writerForcing
  calc
    _ ≤ m * p * ((1 - β) * (E + adverse) + β * X) :=
      mul_le_mul_of_nonneg_left hbase (mul_nonneg hm hp)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpp hm) hn

/-- The loss bound with the physical sign made explicit. -/
theorem self_loss_lower_of_nonneg {β m p x a : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m) (hp : 0 ≤ p)
    (hx : 0 ≤ x) (ha : a ≤ x) :
    m * β * a ≤ writerLoss β m p x x := by
  unfold writerLoss
  have hb : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hpred : 0 ≤ (1 - β) * p * x := by positivity
  have hbind := mul_le_mul_of_nonneg_left ha hβ.1
  have := mul_le_mul_of_nonneg_left (show β * a ≤ (1 - β) * p * x + β * x by
    linarith) hm
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A finite-horizon self-link bound on the actual noisy run. It is
derived from the full writer and the raw innovation allowance at every prefix. -/
theorem self_link_bound (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (cue : Fin N) {H a f b : ℝ} (ha : 0 < a) (hf : 0 ≤ f)
    (hstart : 0 ≤ mindRelation ((E.supportHistory ω).state 0) cue cue)
    (hloss : ∀ t ∈ Icc 0 H, a ≤ actualLoss (E.supportHistory ω) cue cue t)
    (hforce : ∀ t ∈ Icc 0 H, actualForcing (E.supportHistory ω) cue cue t ≤ f)
    (hnoise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inl (cue, cue))| ≤ b) :
    ∀ t ∈ Icc 0 H,
      mindRelation ((E.supportHistory ω).state t) cue cue ≤
        max (mindRelation ((E.supportHistory ω).state 0) cue cue) (f / a) + 2 * b := by
  intro t ht
  have hw := omission_weakening E ω cue cue ht.1 ha hf hstart
    (fun s hs ↦ hloss s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hforce s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hnoise s ⟨hs.1, hs.2.trans ht.2⟩)
  have he0 : 0 ≤ Real.exp (-a * t) := (Real.exp_pos _).le
  have he1 : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hleft := mul_le_mul_of_nonneg_right
    (le_max_left (mindRelation ((E.supportHistory ω).state 0) cue cue) (f / a)) he0
  have hright := mul_le_mul_of_nonneg_right
    (le_max_right (mindRelation ((E.supportHistory ω).state 0) cue cue) (f / a))
    (sub_nonneg.mpr he1)
  linarith

/-- When the externally driven question is removed, this complete raw
budget prevents self-sustained activity. Residue, every other link and any
remaining native focus pulse must be paid in `other` and `drive`. -/
theorem quench_from_raw_budget {g σ X W residue other drive : ℝ}
    (hg : 0 < g) (hg1 : g < 1) (hσ : 0 < σ)
    (hW : 0 ≤ W)
    (hbudget : drive + residue + W * X + other ≤ g * σ)
    {x w r o e : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hw : w ≤ W)
    (hr : r ≤ residue) (ho : o ≤ other) (he : e ≤ drive) :
    max (e + r + w * x + o) 0 ≤ g / (1 - g) * σ := by
  have hprod := mul_le_mul hw hxX hx hW
  have hgσ : 0 ≤ g * σ := (mul_pos hg hσ).le
  have hraw : e + r + w * x + o ≤ g * σ := by linarith
  have hsmall : g * σ ≤ g / (1 - g) * σ := by
    have hd : 0 < 1 - g := sub_pos.mpr hg1
    have hr : g ≤ g / (1 - g) := (le_div_iff₀ hd).mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right hr hσ.le
  exact (max_le hraw hgσ).trans hsmall

/-- The algebraic self-feedback and quench budgets have strict slack
with both writer coefficients positive. This is only a local parameter
control; it is not the simultaneous omission-and-test certificate. -/
theorem self_budget_positive_control :
    ∃ β m pp E X a σ g : ℝ,
      0 < β ∧ β < 1 ∧ 0 < m ∧ 0 < a ∧ 0 < 1 - β ∧
      0 < m * β * a ∧
      (m * pp * ((1 - β) * E + β * X)) / (m * β * a) < 2 ∧
      2 * X < g * σ := by
  refine ⟨99999/100000, 1, 1, 10000, 9/10, 4/5, 100, 1/10, ?_⟩
  norm_num

end
end MindFormal.OmissionTests.L84
