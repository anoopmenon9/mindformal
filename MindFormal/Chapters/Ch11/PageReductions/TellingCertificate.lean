import MindFormal.Chapters.Ch11.PageReductions.FlatCertificate
import MindFormal.Example.PageReductions.QueryCertificate
import MindFormal.Example.PageReductions.QueryNoise
set_option linter.style.header false

/-! TR1's original T2 and T3 bills on one complete noisy experiment. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page Filter
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The acquired matrix, subsequent query and actual D7 read use the same
original continuation. All holds concern primitive coefficients, prescribed
world inputs, or the computed reference's strict cap and pool margins. -/
theorem telling_certificate (P : Parameters N)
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
    (hatt : X < P.attention) (hact : X < P.action)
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
    (hqclose : K0 + P.gain * h * Query.force P P.activity.σ X K1 + bqw < K1) :
    let E := experimentWorld P B hB H W
    let G := fun i j ↦ firstOrderMatrix P cut inputJump targetJump i j T
    let Δ := linkError P U X K0 (jumpVariation cut targetJump T) bx bw T
    let η := (Query.rate N P.activity.σ M)^2/(1-Query.rate N P.activity.σ M)+
      M*P.activity.g/P.activity.σ+N*M^2/P.activity.σ^2
    let EQ := Query.queryError P X K1 Δ M bqx bqw h
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (tubePrice N sx sw bx bw T)-tubePrice N sx sw bqx bqw h ≤ B.μ.real A ∧
      ∀ᵐ ω ∂B.μ, ω ∈ A →
        (∀ t ∈ Icc (0:ℝ) (T+h), ∀ mode k,
          (((E.supportHistory ω).native t mode).search k).event = none) ∧
        (∀ i j, |mindRelation ((E.supportHistory ω).state T) i j-G i j| ≤ Δ) ∧
        (∀ t ∈ Icc (T:ℝ) (T+h), ∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j| < K1) ∧
        ∀ q, q ≠ p →
          (4*P.activity.σ*(P.activity.g+P.awareness+η+EQ) < G q p →
            P.awareness < mindActivity ((E.supportHistory ω).state (T+h)) q) ∧
          (G q p < 4*P.activity.σ*(P.activity.g+P.awareness-η-EQ) →
            η+EQ < P.awareness →
            mindActivity ((E.supportHistory ω).state (T+h)) q < P.awareness) := by
  let E := experimentWorld P B hB H W
  let G := fun i j ↦ firstOrderMatrix P cut inputJump targetJump i j T
  let Δ := linkError P U X K0 (jumpVariation cut targetJump T) bx bw T
  have hXT : 1-P.activity.g+2*bx < X := by linarith
  have hX1 : 1-P.activity.g ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hTH : T ≤ H := (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ h from zero_le)).trans hH
  obtain ⟨A,hA,ha,hae⟩ := tube_event P B hB H W hbx hbw hnx hnw T hT hTH
  obtain ⟨C,hC,hcMass,hce⟩ := tube_event_from P B hB H W hbqx hbqw hnx hnw T h hh hH
  have hσ := P.activity.σ_pos
  have hν := P.activity.ν_pos
  have hβ := P.β_pos.le
  have hε : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hΔ : 0 ≤ Δ := by
    have hV := (jumpVariation_mono cut targetJump).1 (T:ℝ)
    have hg := P.gain_pos.le
    unfold Δ linkError loss activityError targetError
    positivity
  have hG : ∀ i j, 0 ≤ G i j := fun i j ↦
    (firstOrder_bounds P cut inputJump targetJump T.coe_nonneg hX1 hu hmodel i j).1
  have := B.probability
  refine ⟨A ∩ C,hA.inter hC,?_,?_⟩
  · have hm := intersection_mass hA hC ha hcMass
    linarith [min_le_right 1 (tubePrice N sx sw bqx bqw h)]
  · filter_upwards [hae,hce,
      prefix_certificate P B hB H W T cut inputJump targetJump hc hsat hres
        hU hbx.le hK0 hXT hatt hu hmodel hworld hclose,
      hquery,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with ω ha hc htrain hquery hgood hω
    obtain ⟨hxp,hwp⟩ := ha hω.1
    obtain ⟨hxq,hwq⟩ := hc hω.2
    have htrain' := htrain hxp hwp
    let R := E.supportHistory ω
    have hnoise : ∀ s ∈ Icc (0:ℝ) (T+h), ∀ i,
        |R.driver s.toNNReal (.inr (.inl i))| ≤ bx+bqx := by
      intro s hs i
      exact cumulative_bound (fun t ↦ R.driver t.toNNReal (.inr (.inl i))) T.coe_nonneg
        hbqx.le (fun r hr ↦ hxp r hr i) (by simpa using fun r hr ↦ hxq r hr i) s hs
    have hcaps := activity_trace_caps P B hB H W ω (add_nonneg hbx.le hbqx.le) hX.le hnoise
    have hpulse := quiet_pulse P B hB H W ω (add_nonneg hbx.le hbqx.le) hX.le hatt hnoise
    have hquiet := quiet_events P B hB H W ω (add_nonneg hbx.le hbqx.le)
      hX.le hatt hact hnoise
    have hqinput : ∀ s ∈ Ioc (T:ℝ) (T+h), R.input s =
        fun i ↦ if i = p then P.activity.σ else 0 := by
      intro s hs
      rw [input_from_native_history P B hB H W ω hgood (T+h) s
        ⟨T.coe_nonneg.trans hs.1.le,hs.2⟩]
      exact hquery s hs _ ((R.toFinite (T+h)).coupledHistory false).property
    have htc := htrain' T ⟨T.coe_nonneg,le_rfl⟩
    obtain ⟨hqcap,y,hy,hyb,hmargin,herr⟩ := Query.query_closed P hsat hres R rfl T h G p
      hX1 hK1 hΔ hM hbqx.le hbqw.le hG hrow hL
      (fun i j ↦ (htc.1 i j).le) htc.2.2
      (fun r hr i ↦ (hcaps r ⟨T.coe_nonneg.trans hr.1,hr.2⟩ i).1.2)
      (fun r hr i ↦ (hcaps r ⟨T.coe_nonneg.trans hr.1,hr.2⟩ i).2.2)
      hqinput (fun r hr ↦ hpulse r ⟨T.coe_nonneg.trans hr.1.le,hr.2⟩) hxq hwq hqclose
    refine ⟨hquiet,htc.2.2,hqcap,fun q hqp ↦ ?_⟩
    have he := abs_le.mp (herr h ⟨h.coe_nonneg,le_rfl⟩ q)
    have hm := abs_le.mp (hmargin q hqp)
    have hs : 0 < 4*P.activity.σ := by positivity
    have hread := P.awareness_nonneg
    constructor
    · intro hg
      rw [mul_comm (4*P.activity.σ)] at hg
      have hg' := (lt_div_iff₀ hs).mpr hg
      have hm' := le_max_left (G q p/(4*P.activity.σ)-P.activity.g) 0
      dsimp only [Query.queryError] at hg'
      dsimp only [G] at hm'
      linarith
    · intro hg hb
      rw [mul_comm (4*P.activity.σ)] at hg
      have hg' := (div_lt_iff₀ hs).mpr hg
      have hcmax : max (G q p/(4*P.activity.σ)-P.activity.g) 0 <
          P.awareness-((Query.rate N P.activity.σ M)^2/(1-Query.rate N P.activity.σ M)+
            M*P.activity.g/P.activity.σ+N*M^2/P.activity.σ^2)-
          Query.queryError P X K1 Δ M bqx bqw h := by
        apply max_lt <;> linarith
      dsimp only [Query.queryError] at hcmax
      linarith

end
end MindFormal.PageReductions.Flat
