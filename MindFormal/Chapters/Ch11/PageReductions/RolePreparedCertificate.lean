import MindFormal.Chapters.Ch11.PageReductions.RoleStoppedCopyCertificate
import MindFormal.Chapters.Ch11.PageReductions.PreparationOnEvent
import MindFormal.Example.PageReductions.PreparationContinuation
set_option linter.style.header false

/-! The complete quiet flat-gain TR3 reduction, on one native continuation:
R3 exact-zero preparation, R2 first role act and its latched literal copy.
The global tube is charged once. Every path bound and native outcome is
derived; premises are primitive calendars/covariance and the printed
reference, readiness and copy coefficient margins. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem role_prepared_certificate (P : Parameters N)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H h hc cap : ℝ≥0) (T a : Ω → ℝ≥0)
    (hT : IsStoppingTime B.filtration (fun ω ↦ (T ω : WithTop ℝ≥0)))
    (hcap : 0 < cap) (hTc : ∀ ω, T ω ≤ cap) (hh : 0 < h) (hhc : 0 < hc) (hH : cap + h + hc ≤ H)
    (W : ConstructedWorld (mind P) B) {K : Type*} [Fintype K]
    (cut : Ω → K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hcut : ∀ ω k, 0 ≤ cut ω k)
    (hsat : P.saturated = false) (hres : P.residue = 0) (cue right : Fin N)
    (hrcue : right ≠ cue) (hright : P.outputs right = true)
    (hwrong : ∀ i, P.outputs i = true → i ≠ right → i ≠ cue)
    {U X K0 K1 K2 M bx bw bqx bqw bc bwc sx sw : ℝ}
    (hU : 0 ≤ U) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hM : 0 ≤ M)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbqx : 0 < bqx) (hbqw : 0 < bqw) (hbc : 0 < bc) (hbwc : 0 < bwc)
    (hnx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hnw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (hX : 1 - P.activity.g + 2 * (bx + bqx + bc) < X) (hatt : X < P.attention)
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
        M bqx h)
    (address : Fin N → Fin N)
    (hcopy : ∀ᵐ ω ∂B.μ, ∀ hist, ChronologicalHistory hist → ∀ n τ role,
      hist.val n = (τ, Sum.inl role) → ((T ω) : ℝ) ≤ τ →
      (∀ m s i, hist.val m = (s, Sum.inl i) → ((T ω) : ℝ) ≤ s → τ ≤ s) →
      ∀ s ∈ Ioc τ (τ + hc), strictPastInput W.world s hist ω =
        fun i ↦ if i = address role then P.activity.σ else 0)
    (hcclose : K1 + P.gain * hc * Query.force P P.activity.σ X K2 + bwc < K2)
    (hv : N * K2 * X < P.activity.σ) (hA : 0 < Query.copyTarget P K2 X)
    (hmargin : P.awareness < Query.copyTarget P K2 X * (1 - Real.exp (-P.activity.ν * hc)) - 4 * bc)
    (W0 : ConstructedWorld (mind P) B) (a0 h0 : ℝ≥0)
    (ha0 : 0 < a0) (hh0 : 0 < h0) (hpCap : a0 + h0 ≤ cap)
    {J : Type*} [Fintype J] (preCut : J → ℝ)
    (preInput preTarget : J → Fin N → ℝ) (hpreCut : ∀ j, 0 ≤ preCut j)
    (F : Finset (Fin N)) (f : Fin N) (hf : f ∈ F) {b0 : ℝ} (hb0 : 0 < b0)
    (hn : ∀ i ∈ F, ∀ j ∈ F, ∀ c,
      P.noise (ContentPermutation.coord (Equiv.swap i j) c) = P.noise c)
    (hs : ∀ i ∈ F, ∀ j ∈ F, ∀ c,
      P.source (ContentPermutation.coord (Equiv.swap i j) c) = P.source c)
    (hshared : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F,
      P.source (.inl (i, j)) = P.source (.inl (i, k)))
    (hpreU : ∀ s ∈ Icc (0 : ℝ) (a0 + h0), ∀ i,
      0 ≤ stepSignal preCut preInput s i ∧ stepSignal preCut preInput s i ≤ U)
    (hpreModel : ∀ s ∈ Icc (0 : ℝ) (a0 + h0), ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal preCut preInput s) i =
        stepSignal preCut preTarget s i)
    (hpreWorld : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) (a0 + h0) →
      ∀ hist, ChronologicalHistory hist → strictPastInput W0.world s hist ω =
        stepSignal preCut preInput s)
    (hfresh : ∀ᵐ ω ∂B.μ, ∀ s ∈ Icc (0 : ℝ) (a0 + h0), ∀ hist,
      ChronologicalHistory hist → ∀ i ∈ F, strictPastInput W0.world s hist ω i = 0)
    (hpreClose : ∀ t ∈ Icc (0 : ℝ) (a0 + h0), ∀ i j,
      firstOrderMatrix P preCut preInput preTarget i j t + linkError P U X K0 (jumpVariation
        preCut preTarget (a0 + h0)) bx bw (a0 + h0) < K0)
    (hbefore : ∀ᵐ ω ∂B.μ,
      ∀ t ∈ Ico (0 : ℝ) (Preparation.preparationTime (experimentWorld P B hB H W0) f a0 h0 ω),
      ∀ hist hist', ChronologicalHistory hist → ChronologicalHistory hist' →
        strictPastInput W.world t hist ω = strictPastInput W0.world t hist' ω)
    (horder : ∀ ω, Preparation.preparationTime (experimentWorld P B hB H W0) f a0 h0 ω ≤ T ω) :
    let E := experimentWorld P B hB H W
    let τ0 := Preparation.preparationTime (experimentWorld P B hB H W0) f a0 h0
    let v := Preparation.driftPrice P (Preparation.freshCeiling P K0 X bx) K0 X
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (min 1 (tubePrice N sx sw bx bw cap)+
        min 1 (tubePrice N sx sw bqx bqw h)+min 1 (tubePrice N sx sw bc bwc hc)+
        2*Real.exp (-(b0^2/(2*sw^2*a0)))+
        2*Preparation.normalCDF ((b0+v*a0+v*h0)/(sw*Real.sqrt h0))-1) ≤ B.μ.real A ∧
      ∀ᵐ ω ∂B.μ, ω ∈ A →
        τ0 ω ≤ T ω ∧
        (∀ i ∈ F, ∀ j ∈ F, mindRelation ((E.supportHistory ω).state (τ0 ω)) i j = 0) ∧
        ∃ n : ℕ, ∃ τ : ℝ,
          τ ∈ Icc ((T ω):ℝ) ((T ω)+h) ∧ E.supportRecord H false n ω = (τ,Sum.inl right) ∧
          (∀ m s i, E.supportRecord H false m ω = (s,Sum.inl i) → ((T ω):ℝ) ≤ s → τ ≤ s) ∧
          P.awareness < mindActivity ((E.supportHistory ω).state (τ+hc)) (address right) := by
  let E := experimentWorld P B hB H W
  let E0 := experimentWorld P B hB H W0
  let τ0 := Preparation.preparationTime E0 f a0 h0
  have hcH : cap ≤ H := by
    exact (le_add_of_nonneg_right (by positivity : (0:ℝ≥0) ≤ h+hc)).trans
      (by simpa only [add_assoc] using hH)
  have hpH : a0+h0 ≤ H := hpCap.trans hcH
  have hXp : 1-P.activity.g+2*bx < X := by linarith
  obtain ⟨A,hAm,hAp,hAe⟩ := role_stopped_copy_certificate P B hB H h hc cap T a hT hcap hTc hh
    hhc hH
    W cut inputJump targetJump hcut hsat hres cue right hrcue hright hwrong
    hU hK0 hK1 hK2 hM hbx hbw hbqx hbqw hbc hbwc hnx hnw hX hatt hu hmodel hworld hblank hquery
    hclose hrow hL hqclose ha hLc hready hleft hr address hcopy hcclose hv hA hmargin
  have hdrivers := Preparation.schedule_drivers P B hB H W0 W
  have hnoise : ∀ᵐ ω ∂B.μ, ω ∈ A →
      (∀ s ∈ Icc (0:ℝ) cap, ∀ i, |(E0.supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) ∧
      (∀ s ∈ Icc (0:ℝ) cap, ∀ i j, |(E0.supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw)
        := by
    filter_upwards [hAe,hdrivers] with ω he hd hω
    constructor
    · intro s hs i
      rw [hd s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hcH)]
      exact (he hω).2.1 s hs i
    · intro s hs i j
      rw [hd s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hcH)]
      exact (he hω).2.2 s hs i j
  obtain ⟨C,hCm,hCA,hCp,hCe⟩ := Preparation.readiness_on_event P B hB H a0 h0 ha0 hh0 hpH W0
    preCut preInput preTarget hpreCut hsat hres F f hf hU hK0 hbx hb0 hnw hn hs hshared
    hXp hatt hpreU hpreModel hpreWorld hfresh hpreClose A hAm
    (show 1-(min 1 (tubePrice N sx sw bx bw cap)+min 1 (tubePrice N sx sw bqx bqw h)+
      min 1 (tubePrice N sx sw bc bwc hc)) ≤ B.μ.real A by linarith)
    (by
      filter_upwards [hnoise] with ω hn hω
      exact ⟨fun s hs i ↦ (hn hω).1 s ⟨hs.1,hs.2.trans (by exact_mod_cast hpCap)⟩ i,
        fun s hs i j ↦ (hn hω).2 s ⟨hs.1,hs.2.trans (by exact_mod_cast hpCap)⟩ i j⟩)
  have hpref := Preparation.continuation_prefix P B hB H cap hcH W W0 τ0
    (fun ω ↦ (Preparation.preparationTime_bounds E0 f a0 h0 ω).2.trans hpCap)
    hbefore hbx.le hXp.le hatt
  refine ⟨C,hCm,?_,?_⟩
  · simpa only [add_assoc] using hCp
  · filter_upwards [hCe,hAe,hnoise,hpref] with ω hz he hn hp hω
    refine ⟨horder ω,?_,(he (hCA hω)).1⟩
    intro i hi j hj
    rw [hp (hn (hCA hω)).1 (τ0 ω) ⟨(τ0 ω).coe_nonneg,le_rfl⟩]
    exact hz hω i hi j hj

end
end MindFormal.PageReductions.Flat
