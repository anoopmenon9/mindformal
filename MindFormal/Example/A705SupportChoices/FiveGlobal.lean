import MindFormal.Example.A705SupportChoices.FiveChain

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: on a five-mind member's sharp path from a start with no links, no activity
and no traces, with input in `[0,1]` and every innovation within `pw` through `H ≤ 450`,
every activity stays at most one and every link within `Wmax`: both II writers act at the
small positive gain, so the links move by at most `3·10⁻¹²·(8/5)·450` plus their innovation. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

/-- The link coordinate's drift is at most `48/10¹³` in size on a state with activities and
traces in `[0,1]`, links below `10⁻⁷` and input in `[0,1]`. -/
theorem link_drift_le (u q : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (s : MindState (Fin 3) 2 Unit Unit) (hx : ∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1)
    (hr : ∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 1 / 10 ^ 7) (i j : Fin 3) :
    |assembledDrift fiveDrift u q s (.inl (i, j))| ≤ 48 / 10 ^ 13 := by
  simp only [assembledDrift, Sum.elim_inl]
  rw [five_beta, five_presence, five_drive]
  have hg := five_gain (fun a b ↦ |assembledResidual fiveDrift u s a b|) (fun a b ↦ abs_nonneg _)
  set M := fiveDrift.gain (fun a b ↦ |assembledResidual fiveDrift u s a b|)
  have hd := fiveDrive_bounds (hu i).1 (hq i) (mindValue s i)
  have hp : |∑ l, mindRelation s i l * mindActivity s l| ≤ 3 / 10 ^ 7 := by
    calc |∑ l, mindRelation s i l * mindActivity s l| ≤ ∑ l, |mindRelation s i l * mindActivity s l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin 3, (1 / 10 ^ 7 : ℝ) := by
          apply Finset.sum_le_sum; intro l _
          rw [abs_mul, abs_of_nonneg (hx l).1]
          have := hW i l
          nlinarith [(hx l).2, abs_nonneg (mindRelation s i l)]
      _ = 3 / 10 ^ 7 := by simp; norm_num
  have hpa := abs_le.mp hp
  have hWij := abs_le.mp (hW i j)
  have hrj := hr j
  have hxi := hx i
  have hE : |fiveDrive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l| ≤ 21 / 10 := by
    rw [abs_le]; constructor <;> nlinarith [hd.1, hd.2, (hu i).1, (hu i).2]
  have hB : |(1 - 1 / 2) * mindTrace s j () * (fiveDrive (u i) (q i) (mindValue s i) -
      ∑ l, mindRelation s i l * mindActivity s l) + 1 / 2 * mindActivity s i * (mindTrace s j () -
      mindRelation s i j)| ≤ 16 / 10 := by
    have e1 := abs_le.mp hE
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left e1.2 hrj.1,
      mul_le_mul_of_nonneg_left e1.1 hrj.1]
  rw [abs_mul, abs_of_pos hg.1]
  calc _ ≤ 16 / 10 * M := mul_le_mul_of_nonneg_right hB hg.1.le
    _ ≤ 16 / 10 * (3 / 10 ^ 12) := mul_le_mul_of_nonneg_left hg.2 (by norm_num)
    _ = 48 / 10 ^ 13 := by norm_num

/-- THE GOOD PATH. -/
theorem five_good (G : SharpPath 3 2 Unit Unit) (hG : G.data = fiveDrift) {H : ℝ} (hH : H ≤ 450)
    (h0x : ∀ i, mindActivity (G.state 0) i = 0) (h0r : ∀ i, mindTrace (G.state 0) i () = 0)
    (h0W : ∀ i j, mindRelation (G.state 0) i j = 0)
    (hu : ∀ t, ∀ i, 0 ≤ G.input t i ∧ G.input t i ≤ 1)
    (hξ : ∀ t ∈ Icc 0 H, ∀ c, |G.driver t.toNNReal c| ≤ (pw : ℝ)) : Good G H := by
  have hpw : ((pw : ℚ) : ℝ) = 1 / 10 ^ 8 := by norm_num [pw]
  have hx : ∀ t ∈ Icc 0 H, ∀ i, xA G i t ≤ 1 := by
    intro t ht i
    have h1 := G.targetConv_le i ht.1
    have h2 := abs_le.mp (G.activity_near_targetConv i (t1 := H) (ϖ := (pw : ℝ)) (fun s hs ↦ hξ s hs _) t ht)
    rw [h0x, hG, five_g] at h1
    unfold xA
    rw [hpw] at h2
    have : max (0 : ℝ) (1 - 1 / 10) = 9 / 10 := by norm_num
    rw [this] at h1
    linarith [h2.2]
  have hr : ∀ t ∈ Icc 0 H, ∀ i, 0 ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ 1 := by
    intro t ht i
    refine ⟨(G.physical t).2 i (), ?_⟩
    exact G.trace_le ht.1 le_rfl (fun i l ↦ by cases l; rw [h0r]; norm_num)
      (fun s hs i ↦ hx s ⟨hs.1, hs.2.trans ht.2⟩ i) i ()
  have hlinks : ∀ t ∈ Icc 0 H, ∀ i j, |mindRelation (G.state t) i j| < 1 / 10 ^ 7 ∧
      |mindRelation (G.state t) i j| ≤ (Wmax : ℝ) := by
    let Q : ℝ → Prop := fun s ↦ ∀ i j, |mindRelation (G.state s) i j| < 1 / 10 ^ 7
    have hQo : IsOpen {s | Q s} := by
      have : {s | Q s} = ⋂ i : Fin 3, ⋂ j : Fin 3, {s | |mindRelation (G.state s) i j| < 1 / 10 ^ 7} := by
        ext s; simp [Q]
      rw [this]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_lt (((continuous_apply _).comp G.state.continuous).abs) continuous_const
    have hQc : IsClosed {s | ¬ Q s} := by
      have := hQo.isClosed_compl
      rwa [Set.compl_ofPred] at this
    have hstep : ∀ σ ∈ Icc 0 H, (∀ s ∈ Ico 0 σ, Q s) →
        ∀ i j, |mindRelation (G.state σ) i j| ≤ (Wmax : ℝ) := by
      intro σ hσ hQ i j
      have hinc := G.increment (.inl (i, j)) rfl le_rfl hσ.1
      have hint := G.drift_integrable (.inl (i, j)) le_rfl hσ.1
      have hpt : ∀ s ∈ Ioo (0 : ℝ) σ, |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j))| ≤
          48 / 10 ^ 13 := by
        intro s hs
        have hsH : s ∈ Icc 0 H := ⟨hs.1.le, hs.2.le.trans hσ.2⟩
        rw [hG]
        exact link_drift_le (G.input s) (G.pulse s) (hu s) (G.pulse_mem s) (G.state s)
          (fun k ↦ ⟨(G.physical s).1 k, hx s hsH k⟩) (fun k ↦ hr s hsH k)
          (fun a b ↦ (hQ s ⟨hs.1.le, hs.2⟩ a b).le) i j
      have hlo := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ -(48 / 10 ^ 13 : ℝ)) volume 0 σ) hint
        (fun s hs ↦ (abs_le.mp (hpt s hs)).1)
      have hhi := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 hint
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (48 / 10 ^ 13 : ℝ)) volume 0 σ)
        (fun s hs ↦ (abs_le.mp (hpt s hs)).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
      have hξσ := abs_le.mp (hξ σ hσ (.inl (i, j)))
      have hd0 : G.driver (0 : ℝ).toNNReal (.inl (i, j)) = 0 := by
        rw [Real.toNNReal_zero, G.driver_zero]; rfl
      rw [hd0] at hinc
      have hW0 := h0W i j
      change G.state σ (.inl (i, j)) - G.state 0 (.inl (i, j)) = _ at hinc
      change G.state 0 (.inl (i, j)) = 0 at hW0
      rw [hpw] at hξσ
      have hW' : ((Wmax : ℚ) : ℝ) = 3 / (2 * 10 ^ 8) := by norm_num [Wmax]
      rw [hW']
      unfold mindRelation
      rw [abs_le]
      constructor <;> nlinarith [hσ.2]
    have hall : ∀ s ∈ Icc 0 H, Q s := by
      apply bootstrap_Icc Q hQc
      intro σ hσ hQ i j
      have := hstep σ hσ hQ i j
      have hW' : ((Wmax : ℚ) : ℝ) = 3 / (2 * 10 ^ 8) := by norm_num [Wmax]
      rw [hW'] at this
      linarith
    intro t ht i j
    exact ⟨hall t ht i j, hstep t ht (fun s hs ↦ hall s ⟨hs.1, hs.2.le.trans ht.2⟩) i j⟩
  exact ⟨hG, hξ, fun t ht i j ↦ (hlinks t ht i j).2, hx⟩

end
end MindFormal.A705SupportChoices
