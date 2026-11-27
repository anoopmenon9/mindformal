import MindFormal.Chapters.Ch11.PageConsequences.NegativeContent
import MindFormal.Chapters.Ch11.PageReductions.RoleDoses
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory Page Filter PageReductions PageReductions.Flat
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- TR2 negative-content non-conclusion on the same original training/query
run. Every finite repetition budget satisfying T2/T3 is included. The receiver
row is derived absent from the displayed stream, its query fixed point is
zero, and the two original Brownian bills price the actual negative read. -/
theorem negative_certificate (P : Parameters N)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H T h : ℝ≥0) (hT : 0 < T) (hh : 0 < h) (hH : T + h ≤ H)
    (W : ConstructedWorld (mind P) B) {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k)
    (hsat : P.saturated = false) (hres : P.residue = 0) (p : Fin N)
    {U X K0 K1 M bx bw bqx bqw sx sw : ℝ}
    (hU : 0 ≤ U) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hM : 0 ≤ M)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbqx : 0 < bqx) (hbqw : 0 < bqw)
    (hnx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hnw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (hX : 1 - P.activity.g + 2 * (bx + bqx) < X)
    (hatt : X < P.attention) (_hact : X < P.action)
    (hu : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      0 ≤ stepSignal cut inputJump s i ∧ stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hworld : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T →
      ∀ hist, ChronologicalHistory hist → strictPastInput W.world s hist ω =
        stepSignal cut inputJump s)
    (hquery : ∀ᵐ ω ∂B.μ, ∀ s ∈ Ioc (T : ℝ) (T + h), ∀ hist,
      ChronologicalHistory hist → strictPastInput W.world s hist ω =
        fun i ↦ if i = p then P.activity.σ else 0)
    (hclose : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, firstOrderMatrix P cut inputJump targetJump i j t +
      linkError P U X K0 (jumpVariation cut targetJump T) bx bw T < K0)
    (hrow : ∀ i, ∑ j, |firstOrderMatrix P cut inputJump targetJump i j T| ≤ M)
    (hL : Query.rate N P.activity.σ M < 1)
    (hqclose : K0 + P.gain * h * Query.force P P.activity.σ X K1 + bqw < K1)
    (q : Fin N) (hq : q ≠ p)
    (absent : ∀ t ∈ Icc (0:ℝ) T,stepSignal cut inputJump t q=0) :
    let E := experimentWorld P B hB H W
    let Δ := linkError P U X K0 (jumpVariation cut targetJump T) bx bw T
    let EQ := Query.queryError P X K1 Δ M bqx bqw h
    EQ < P.awareness →
    B.μ.real {ω | P.awareness ≤ mindActivity ((E.supportHistory ω).state (T+h)) q} ≤
      min 1 (tubePrice N sx sw bx bw T)+tubePrice N sx sw bqx bqw h := by
  intro E Δ EQ margin
  let := B.probability
  have hXT : 1-P.activity.g+2*bx < X := by linarith
  have hX1 : 1-P.activity.g ≤ X := by linarith
  have hTH : T ≤ H := (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ h from zero_le)).trans hH
  obtain ⟨A,hA,ha,hae⟩ := tube_event P B hB H W hbx hbw hnx hnw T hT hTH
  obtain ⟨C,hC,hcMass,hce⟩ := tube_event_from P B hB H W hbqx hbqw hnx hnw T h hh hH
  have mass := intersection_mass hA hC ha hcMass
  let F := fun i j ↦ firstOrderMatrix P cut inputJump targetJump i j T
  have hΔ : 0 ≤ Δ := by
    have hV := (jumpVariation_mono cut targetJump).1 (T:ℝ)
    have hg := P.gain_pos.le
    have hn := P.activity.ν_pos
    have hσ := P.activity.σ_pos
    have hr := P.rate_pos
    have hb := P.β_pos.le
    have he : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
    have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
    unfold Δ linkError loss activityError targetError
    positivity
  have hF : ∀ i j,0 ≤ F i j := fun i j ↦
    (firstOrder_bounds P cut inputJump targetJump T.coe_nonneg hX1 hu hmodel i j).1
  have rowZero : ∀ j,F q j=0 := fun j ↦ absent_row P cut inputJump targetJump T.coe_nonneg
    hmodel q j absent
  have native : ∀ᵐ ω ∂B.μ,ω ∈ A∩C →
      mindActivity ((E.supportHistory ω).state (T+h)) q < P.awareness := by
    filter_upwards [hae,hce,
      prefix_certificate P B hB H W T cut inputJump targetJump hc hsat hres
        hU hbx.le hK0 hXT hatt hu hmodel hworld hclose,
      hquery,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with ω ha hc htrain hquery hgood hω
    obtain ⟨hxp,hwp⟩ := ha hω.1
    obtain ⟨hxq,hwq⟩ := hc hω.2
    let R := E.supportHistory ω
    have hn : ∀ s ∈ Icc (0:ℝ) (T+h), ∀ i,|R.driver s.toNNReal (.inr (.inl i))| ≤ bx+bqx := by
      intro s hs i
      exact cumulative_bound (fun t ↦ R.driver t.toNNReal (.inr (.inl i))) T.coe_nonneg hbqx.le
        (fun r hr ↦ hxp r hr i) (by simpa using fun r hr ↦ hxq r hr i) s hs
    have caps := activity_trace_caps P B hB H W ω (add_nonneg hbx.le hbqx.le) hX.le hn
    have quiet := quiet_pulse P B hB H W ω (add_nonneg hbx.le hbqx.le) hX.le hatt hn
    have enter := htrain hxp hwp T ⟨T.coe_nonneg,le_rfl⟩
    apply negative_read P hsat hres R rfl T h F p hX1 hK1 hΔ hM hbqx.le hbqw.le hF hrow hL
      (fun i j ↦ (enter.1 i j).le) (enter.2.2)
      (fun r hr i ↦ (caps r ⟨T.coe_nonneg.trans hr.1,hr.2⟩ i).1.2)
      (fun r hr i ↦ (caps r ⟨T.coe_nonneg.trans hr.1,hr.2⟩ i).2.2)
      (by
        intro r hr
        rw [input_from_native_history P B hB H W ω hgood (T+h) r ⟨T.coe_nonneg.trans
          hr.1.le,hr.2⟩]
        exact hquery r hr _ ((R.toFinite (T+h)).coupledHistory false).property)
      (fun r hr ↦ quiet r ⟨T.coe_nonneg.trans hr.1.le,hr.2⟩)
      (by simpa using hxq) (by simpa using hwq) hqclose q hq rowZero margin
  have subset : {ω | P.awareness ≤ mindActivity ((E.supportHistory ω).state (T+h)) q} ≤ᵐ[B.μ]
    (A∩C)ᶜ := by
    filter_upwards [native] with ω hω he hg
    exact not_lt_of_ge he (hω hg)
  have hmone : B.μ.real {ω | P.awareness ≤ mindActivity ((E.supportHistory ω).state (T+h)) q} ≤
      B.μ.real (A∩C)ᶜ := ENNReal.toReal_mono (measure_ne_top B.μ _) (measure_mono_ae subset)
  have compl := probReal_add_probReal_compl (μ := B.μ) (hA.inter hC)
  have leprice := min_le_right 1 (tubePrice N sx sw bqx bqw h)
  linarith

end
end MindFormal.PageConsequences
