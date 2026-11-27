import MindFormal.Chapters.Ch11.PageReductions.RolePathCertificate
import MindFormal.Example.PageReductions.StoppedTube
set_option linter.style.header false

/-! R2 after R3's causal random onset: one global training tube and the
original fresh-increment query price. All calendar margins are uniform
primitive/reference conditions, including the paid random blank. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem role_stopped_certificate (P : Parameters N)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H h cap : ℝ≥0) (T a : Ω → ℝ≥0)
    (hT : IsStoppingTime B.filtration (fun ω ↦ (T ω : WithTop ℝ≥0)))
    (hcap : 0 < cap) (hTc : ∀ ω, T ω ≤ cap) (hh : 0 < h) (hH : cap + h ≤ H)
    (W : ConstructedWorld (mind P) B) {K : Type*} [Fintype K]
    (cut : Ω → K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hc : ∀ ω k, 0 ≤ cut ω k)
    (hsat : P.saturated = false) (hres : P.residue = 0) (cue right : Fin N)
    (hrcue : right ≠ cue) (hright : P.outputs right = true)
    (hwrong : ∀ i, P.outputs i = true → i ≠ right → i ≠ cue)
    {U X K0 K1 M bx bw bqx bqw sx sw : ℝ}
    (hU : 0 ≤ U) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hM : 0 ≤ M)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbqx : 0 < bqx) (hbqw : 0 < bqw)
    (hnx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hnw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (hX : 1 - P.activity.g + 2 * (bx + bqx) < X) (hatt : X < P.attention)
    (hu : ∀ ω, ∀ s ∈ Icc (0 : ℝ) (T ω), ∀ i,
      0 ≤ stepSignal (cut ω) inputJump s i ∧ stepSignal (cut ω) inputJump s i ≤ U)
    (hmodel : ∀ ω, ∀ s ∈ Icc (0 : ℝ) (T ω), ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal (cut ω) inputJump s) i =
        stepSignal (cut ω) targetJump s i)
    (hworld : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) (T ω) →
      ∀ hist, ChronologicalHistory hist → strictPastInput W.world s hist ω =
        stepSignal (cut ω) inputJump s)
    (hblank : ∀ᵐ ω ∂B.μ, ∀ s ∈ Ioc ((a ω) : ℝ) (T ω), ∀ hist,
      ChronologicalHistory hist → strictPastInput W.world s hist ω = 0)
    (hquery : ∀ᵐ ω ∂B.μ, ∀ s ∈ Ioc ((T ω) : ℝ) ((T ω) + h), ∀ hist,
      ChronologicalHistory hist →
      (∀ i, strictPastInput W.world s hist ω i ≤ P.activity.σ) ∧
      ((∀ n τ i, hist.val n = (τ, Sum.inl i) → ((T ω) : ℝ) ≤ τ → s ≤ τ) →
        strictPastInput W.world s hist ω = fun i ↦ if i = cue then P.activity.σ else 0))
    (hclose : ∀ ω, ∀ t ∈ Icc (0 : ℝ) (T ω), ∀ i j, firstOrderMatrix P (cut ω) inputJump
      targetJump i j t + linkError P U X K0 (jumpVariation (cut ω) targetJump (T ω)) bx bw (T ω)
        < K0)
    (hrow : ∀ ω, ∀ i, ∑ j, |firstOrderMatrix P (cut ω) inputJump targetJump i j (T ω)| ≤ M)
    (hL : Query.rate N P.activity.σ M < 1)
    (hqclose : K0 + P.gain * h * Query.force P P.activity.σ X K1 + bqw < K1)
    (ha : ∀ ω, ((a ω) : ℝ) ≤ (T ω) - P.pause false)
    (hLc : Query.blankRate P K0 < 1)
    (hready : ∀ ω, ∀ t ∈ Icc (((T ω) : ℝ) - P.pause false) (T ω),
      Query.blankError P X K0 (2 * bx) (t - (a ω)) < P.action)
    (hleft : ∀ ω, ∀ i, P.outputs i = true → i ≠ right →
      max (firstOrderMatrix P (cut ω) inputJump targetJump i cue (T ω) / (4 * P.activity.σ) -
        P.activity.g) 0 + M * Query.rate N P.activity.σ M / (2 * P.activity.σ) + Query.pathPrice P X
          (Query.relationError P X K1 (linkError P U X K0 (jumpVariation (cut ω) targetJump (T
            ω)) bx bw (T ω)) bqw h)
          M bqx (Query.blankError P X K0 (2 * bx) ((T ω) - (a ω))) < P.action)
    (hr : ∀ ω, P.action < firstOrderMatrix P (cut ω) inputJump targetJump right cue (T ω) / (4 *
      P.activity.σ) - P.activity.g - Query.fixedPrice P M - Query.latePrice P X
        (Query.relationError P X K1 (linkError P U X K0 (jumpVariation (cut ω) targetJump (T ω))
          bx bw (T ω)) bqw h)
        M bqx h) :
    let E := experimentWorld P B hB H W
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (tubePrice N sx sw bx bw cap)-min 1 (tubePrice N sx sw bqx bqw h) ≤ B.μ.real A ∧
      ∀ᵐ ω ∂B.μ, ω ∈ A →
        (∃ n τ, τ ∈ Icc ((T ω):ℝ) ((T ω)+h) ∧ E.supportRecord H false n ω = (τ,Sum.inl right) ∧
          ∀ m s i, E.supportRecord H false m ω = (s,Sum.inl i) → ((T ω):ℝ) ≤ s → τ ≤ s) ∧
        (∀ s ∈ Icc (0:ℝ) ((T ω)+h), ∀ i,
          |(E.supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx+bqx) ∧
        (∀ s ∈ Icc ((T ω):ℝ) ((T ω)+h), ∀ i j,
          |mindRelation ((E.supportHistory ω).state s) i j| < K1) ∧
        (∀ s ∈ Icc (0:ℝ) cap, ∀ i,
          |(E.supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) ∧
        (∀ s ∈ Icc (0:ℝ) cap, ∀ i j,
          |(E.supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw) := by
  let E := experimentWorld P B hB H W
  have hcapH : cap ≤ H := (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ h from zero_le)).trans hH
  obtain ⟨A,hA,hAp,hAe⟩ := tube_event P B hB H W hbx hbw hnx hnw cap hcap hcapH
  obtain ⟨C,hC,hCp,hCe⟩ := tube_event_stopping P B hB H W hbqx hbqw hnx hnw T hT h hh
    (Eventually.of_forall fun ω ↦ (add_le_add (hTc ω) le_rfl).trans hH)
  have := B.probability
  refine ⟨A ∩ C,hA.inter hC,intersection_mass hA hC hAp hCp,?_⟩
  filter_upwards [hAe,hCe,hworld,hblank,hquery,physicalBrownian_good_ae
    E.own.data.toPhysicalNoiseData]
    with ω hap hcq hw hb hq hg hω
  obtain ⟨hxp,hwp⟩ := hap hω.1
  obtain ⟨hxq,hwq⟩ := hcq hω.2
  have hp := role_path_certificate P B hB H (T ω) h (a ω)
    ((add_le_add (hTc ω) le_rfl).trans hH) W ω hg (cut ω) inputJump targetJump (hc ω)
    hsat hres cue right hrcue hright hwrong hU hK0 hK1 hM hbx hbw hbqx hbqw
    hX hatt (hu ω) (hmodel ω) hw hb hq (hclose ω) (hrow ω) hL hqclose (ha ω) hLc
    (hready ω) (hleft ω) (hr ω)
    (fun s hs i ↦ hxp s ⟨hs.1,hs.2.trans (by exact_mod_cast hTc ω)⟩ i)
    (fun s hs i j ↦ hwp s ⟨hs.1,hs.2.trans (by exact_mod_cast hTc ω)⟩ i j) hxq hwq
  exact ⟨hp.1,hp.2.1,hp.2.2,hxp,hwp⟩

end
end MindFormal.PageReductions.Flat
