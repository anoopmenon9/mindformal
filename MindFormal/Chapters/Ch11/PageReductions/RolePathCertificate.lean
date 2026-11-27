import MindFormal.Chapters.Ch11.PageReductions.RoleCertificate
set_option linter.style.header false

/-! The deterministic portion of R2 on an original physical path, with
its two innovation envelopes explicit for use after a stopping-time onset.
The probabilistic wrappers derive those envelopes, never assume them. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem role_path_certificate (P : Parameters N)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H T h a : ℝ≥0) (hH : T + h ≤ H)
    (W : ConstructedWorld (mind P) B) (ω : Ω)
    (hgood : (experimentWorld P B hB H W).own.data.toPhysicalNoiseData.Good ω) {K : Type*}
      [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k)
    (hsat : P.saturated = false) (hres : P.residue = 0) (cue right : Fin N)
    (hrcue : right ≠ cue) (hright : P.outputs right = true)
    (hwrong : ∀ i, P.outputs i = true → i ≠ right → i ≠ cue)
    {U X K0 K1 M bx bw bqx bqw : ℝ}
    (hU : 0 ≤ U) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hM : 0 ≤ M)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbqx : 0 < bqx) (hbqw : 0 < bqw)
    (hX : 1 - P.activity.g + 2 * (bx + bqx) < X) (hatt : X < P.attention)
    (hu : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      0 ≤ stepSignal cut inputJump s i ∧ stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hworld : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T →
      ∀ hist, ChronologicalHistory hist → strictPastInput W.world s hist ω =
        stepSignal cut inputJump s)
    (hblank : ∀ s ∈ Ioc (a : ℝ) T, ∀ hist,
      ChronologicalHistory hist → strictPastInput W.world s hist ω = 0)
    (hquery : ∀ s ∈ Ioc (T : ℝ) (T + h), ∀ hist,
      ChronologicalHistory hist →
      (∀ i, strictPastInput W.world s hist ω i ≤ P.activity.σ) ∧
      ((∀ n τ i, hist.val n = (τ, Sum.inl i) → (T : ℝ) ≤ τ → s ≤ τ) →
        strictPastInput W.world s hist ω = fun i ↦ if i = cue then P.activity.σ else 0))
    (hclose : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, firstOrderMatrix P cut inputJump targetJump i j t +
      linkError P U X K0 (jumpVariation cut targetJump T) bx bw T < K0)
    (hrow : ∀ i, ∑ j, |firstOrderMatrix P cut inputJump targetJump i j T| ≤ M)
    (hL : Query.rate N P.activity.σ M < 1)
    (hqclose : K0 + P.gain * h * Query.force P P.activity.σ X K1 + bqw < K1)
    (ha : (a : ℝ) ≤ T - P.pause false)
    (hLc : Query.blankRate P K0 < 1)
    (hready : ∀ t ∈ Icc ((T : ℝ) - P.pause false) T,
      Query.blankError P X K0 (2 * bx) (t - a) < P.action)
    (hleft : ∀ i, P.outputs i = true → i ≠ right →
      max (firstOrderMatrix P cut inputJump targetJump i cue T / (4 * P.activity.σ) -
        P.activity.g) 0 + M * Query.rate N P.activity.σ M / (2 * P.activity.σ) + Query.pathPrice P X
          (Query.relationError P X K1 (linkError P U X K0 (jumpVariation cut targetJump T) bx bw
            T) bqw h)
          M bqx (Query.blankError P X K0 (2 * bx) (T - a)) < P.action)
    (hr : P.action < firstOrderMatrix P cut inputJump targetJump right cue T / (4 * P.activity.σ)
      - P.activity.g - Query.fixedPrice P M - Query.latePrice P X
        (Query.relationError P X K1 (linkError P U X K0 (jumpVariation cut targetJump T) bx bw T)
          bqw h)
        M bqx h)
    (hxp : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      |((experimentWorld P B hB H W).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hwp : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j,
      |((experimentWorld P B hB H W).supportHistory ω).driver s.toNNReal (.inl (i, j))| ≤ bw)
    (hxq : ∀ s ∈ Icc (T : ℝ) (T + h), ∀ i,
      |((experimentWorld P B hB H W).supportHistory ω).driver s.toNNReal (.inr (.inl i)) -
        ((experimentWorld P B hB H W).supportHistory ω).driver T (.inr (.inl i))| ≤ bqx)
    (hwq : ∀ s ∈ Icc (T : ℝ) (T + h), ∀ i j,
      |((experimentWorld P B hB H W).supportHistory ω).driver s.toNNReal (.inl (i, j)) -
        ((experimentWorld P B hB H W).supportHistory ω).driver T (.inl (i, j))| ≤ bqw) :
    let E := experimentWorld P B hB H W;
        (∃ n τ, τ ∈ Icc (T:ℝ) (T+h) ∧ E.supportRecord H false n ω = (τ,Sum.inl right) ∧
          ∀ m s i, E.supportRecord H false m ω = (s,Sum.inl i) → (T:ℝ) ≤ s → τ ≤ s) ∧
        (∀ s ∈ Icc (0:ℝ) (T+h), ∀ i,
          |(E.supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx+bqx) ∧
        (∀ s ∈ Icc (T:ℝ) (T+h), ∀ i j,
          |mindRelation ((E.supportHistory ω).state s) i j| < K1) := by
  let E := experimentWorld P B hB H W
  let G := fun i j ↦ firstOrderMatrix P cut inputJump targetJump i j T
  let Δ := linkError P U X K0 (jumpVariation cut targetJump T) bx bw T
  let D := Query.relationError P X K1 Δ bqw h
  let δ := Query.blankError P X K0 (2*bx) (T-a)
  have hXT : 1-P.activity.g+2*bx < X := by linarith
  have hX1 : 1-P.activity.g ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hTH : T ≤ H := (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ h from zero_le)).trans hH
  have haT : (a:ℝ) ≤ T := by linarith [P.pause_pos false]
  have hσ := P.activity.σ_pos
  have hν := P.activity.ν_pos
  have hβ := P.β_pos.le
  have hε : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hΔ : 0 ≤ Δ := by
    have hV := (jumpVariation_mono cut targetJump).1 (T:ℝ)
    have hg := P.gain_pos.le
    unfold Δ linkError loss activityError targetError
    positivity
  have hD : 0 ≤ D := by
    unfold D Query.relationError
    exact add_nonneg (add_nonneg hΔ (mul_nonneg
      (mul_nonneg P.gain_pos.le h.coe_nonneg) (Query.force_nonneg P hσ.le hX0 hK1))) hbqw.le
  have hδ : 0 ≤ δ := by unfold δ Query.blankError; positivity
  have hG : ∀ i j, 0 ≤ G i j := fun i j ↦
    (firstOrder_bounds P cut inputJump targetJump T.coe_nonneg hX1 hu hmodel i j).1
  let R := E.supportHistory ω
  let hist := ((R.toFinite H).coupledHistory false).val
  have hi {t : ℝ} (ht : t ∈ Icc (0:ℝ) H) : R.input t = strictPastInput W.world t hist ω :=
    input_from_native_history P B hB H W ω hgood H t ht
  have hp := prefix_closed P B hB H W T ω cut inputJump targetJump hc hsat hres
    hU hbx.le hK0 hXT hatt hu hmodel (by
      filter_upwards [hworld] with s hs hst
      rw [input_from_native_history P B hB H W ω hgood T s hst]
      exact hs hst _ (((E.supportHistory ω).toFinite T).coupledHistory false).property)
    hxp hwp hclose
  have hnoise : ∀ s ∈ Icc (0:ℝ) (T+h), ∀ i,
      |R.driver s.toNNReal (.inr (.inl i))| ≤ bx+bqx := by
    intro s hs i
    exact cumulative_bound (fun t ↦ R.driver t.toNNReal (.inr (.inl i))) T.coe_nonneg
      hbqx.le (fun r hr ↦ hxp r hr i) (by simpa using fun r hr ↦ hxq r hr i) s hs
  have hcaps := activity_trace_caps P B hB H W ω (add_nonneg hbx.le hbqx.le) hX.le hnoise
  have hpulse := quiet_pulse P B hB H W ω (add_nonneg hbx.le hbqx.le) hX.le hatt hnoise
  have hbb : ∀ s ∈ Icc (a:ℝ) T, ∀ i,
      |R.driver s.toNNReal (.inr (.inl i))-R.driver a (.inr (.inl i))| ≤ 2*bx := by
    intro s hs i
    have hh := abs_sub (R.driver s.toNNReal (.inr (.inl i))) (R.driver a (.inr (.inl i)))
    have hb := hxp a ⟨a.coe_nonneg,haT⟩ i
    simp only [Real.toNNReal_coe] at hb
    linarith [hxp s ⟨a.coe_nonneg.trans hs.1,hs.2⟩ i]
  have hblankBound : ∀ s ∈ Icc (a:ℝ) T, ∀ i,
      mindActivity (R.state s) i ≤ Query.blankError P X K0 (2*bx) (s-a) := by
    intro s hs i
    have he := Query.blank_enclosure P hres R rfl (b := 2*bx) a.coe_nonneg (sub_nonneg.mpr hs.1)
      hX0 hK0 (by positivity) hLc
      (fun j ↦ (hcaps a ⟨a.coe_nonneg,by linarith [h.coe_nonneg]⟩ j).1.2)
      (fun r hr j k ↦ (hp r ⟨a.coe_nonneg.trans hr.1.le,by linarith [hr.2,hs.2]⟩).1 j k |>.le)
      (by
        intro r hr
        rw [hi ⟨a.coe_nonneg.trans hr.1.le,by exact_mod_cast (show r ≤ H by linarith
          [hr.2,hs.2,hTH])⟩]
        exact hblank r ⟨hr.1,by linarith [hr.2,hs.2]⟩ hist ((R.toFinite H).coupledHistory
          false).property)
      (fun r hr ↦ hpulse r ⟨a.coe_nonneg.trans hr.1.le,by linarith [hr.2,hs.2,h.coe_nonneg]⟩)
      (by intro r hr j; simpa only [Real.toNNReal_coe] using hbb r ⟨hr.1,by linarith [hr.2,hs.2]⟩ j)
      (s-a) ⟨by linarith [hs.1],le_rfl⟩ i
    simpa only [add_sub_cancel] using he
  have hqc := Query.moving_matrix P hsat R rfl T h G hX0 hK1 hbqw.le
    (fun i j ↦ (hp T ⟨T.coe_nonneg,le_rfl⟩).1 i j |>.le)
    (hp T ⟨T.coe_nonneg,le_rfl⟩).2.2
    (fun t ht i ↦ (hcaps t ⟨T.coe_nonneg.trans ht.1,ht.2⟩ i).1.2)
    (fun t ht i ↦ (hcaps t ⟨T.coe_nonneg.trans ht.1,ht.2⟩ i).2.2)
    (by
      intro t ht i
      rw [hi ⟨T.coe_nonneg.trans ht.1.le,ht.2.trans (by exact_mod_cast hH)⟩]
      exact (hquery t ht hist ((R.toFinite H).coupledHistory false).property).1 i)
    (fun t ht ↦ hpulse t ⟨T.coe_nonneg.trans ht.1.le,ht.2⟩) hwq hqclose
  obtain ⟨n,τ,hτ,hn,hfirst⟩ := Query.role_first_act P hres R rfl rfl rfl H T h hH G cue right
    hrcue hX1 hD hM hbqx.le hδ hG hrow hL hright hwrong
    (hblankBound T ⟨haT,le_rfl⟩)
    (fun t ht i ↦ (hcaps t ⟨T.coe_nonneg.trans ht.1,ht.2⟩ i).1.2) hqc.2
    (fun t ht i ↦ (hblankBound t ⟨ha.trans ht.1,ht.2⟩ i).trans_lt (hready t ht))
    (fun t ht ↦ hpulse t ⟨T.coe_nonneg.trans ht.1.le,ht.2⟩) hxq
    (by
      intro t ht hbefore s hs
      rw [hi ⟨T.coe_nonneg.trans hs.1.le,(hs.2.trans ht.2).trans (by exact_mod_cast hH)⟩]
      apply (hquery s ⟨hs.1,hs.2.trans ht.2⟩ hist ((R.toFinite H).coupledHistory false).property).2
      intro m r j hm hTr
      exact hs.2.trans (hbefore m r j ((E.support_record_event_iff H false m ω r j).mp hm) hTr))
    hleft hr
  exact ⟨⟨n,τ,hτ,(E.support_record_event_iff H false n ω τ right).mpr hn,
    fun m s i he hs ↦ hfirst m s i ((E.support_record_event_iff H false m ω s i).mp he) hs⟩,
    hnoise,hqc.1⟩

end
end MindFormal.PageReductions.Flat
