import MindFormal.Chapters.Ch11.PageReductions.RoleStoppedCertificate
import MindFormal.Example.PageReductions.CopyStopFrom
import MindFormal.Example.PageReductions.StoppedTube
import MindFormal.Example.PageReductions.RoleCopy
set_option linter.style.header false

/-! Original R2 with the R3 stopping onset: native first address selection followed by its latched
literal copy, including the stopping-time copy bill and continuing writers. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem role_stopped_copy_certificate (P : Parameters N)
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
    (hmargin : P.awareness < Query.copyTarget P K2 X * (1 - Real.exp (-P.activity.ν * hc)) - 4 *
      bc) :
    let E := experimentWorld P B hB H W
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (tubePrice N sx sw bx bw cap)-min 1 (tubePrice N sx sw bqx bqw h)-
        min 1 (tubePrice N sx sw bc bwc hc) ≤ B.μ.real A ∧
      ∀ᵐ ω ∂B.μ, ω ∈ A → (∃ n : ℕ, ∃ τ : ℝ,
        τ ∈ Icc ((T ω):ℝ) ((T ω)+h) ∧ E.supportRecord H false n ω = (τ,Sum.inl right) ∧
        (∀ m s i, E.supportRecord H false m ω = (s,Sum.inl i) → ((T ω):ℝ) ≤ s → τ ≤ s) ∧
        P.awareness < mindActivity ((E.supportHistory ω).state (τ+hc)) (address right)) ∧
        (∀ s ∈ Icc (0:ℝ) cap, ∀ i,
          |(E.supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) ∧
        (∀ s ∈ Icc (0:ℝ) cap, ∀ i j,
          |(E.supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw) := by
  let E := experimentWorld P B hB H W
  have hHq : cap+h ≤ H := (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ hc from zero_le)).trans hH
  have hXq : 1-P.activity.g+2*(bx+bqx) < X := by linarith
  obtain ⟨A,hAm,hAp,hAe⟩ := role_stopped_certificate P B hB H h cap T a hT hcap hTc hh hHq W cut
    inputJump targetJump hcut
    hsat hres cue right hrcue hright hwrong hU hK0 hK1 hM hbx hbw hbqx hbqw hnx hnw
    hXq hatt hu hmodel hworld hblank hquery hclose hrow hL hqclose ha hLc hready hleft hr
  let τc := fun ω ↦ Roles.copyStart E (T ω) h ω
  have hhor : ∀ᵐ ω ∂B.μ, τc ω+hc ≤ H := Eventually.of_forall fun ω ↦
    (add_le_add ((Roles.copyStart_le E (T ω) h ω).trans (add_le_add (hTc ω) le_rfl))
      le_rfl).trans hH
  obtain ⟨C,hCm,hCp,hCe⟩ := tube_event_stopping P B hB H W hbc hbwc hnx hnw τc
    (Roles.copyStartFrom_stopping E T hT h) hc hhc hhor
  have := B.probability
  refine ⟨A ∩ C,hAm.inter hCm,?_,?_⟩
  · have he := intersection_mass hAm hCm
      (show 1-(min 1 (tubePrice N sx sw bx bw cap)+min 1 (tubePrice N sx sw bqx bqw h)) ≤
        B.μ.real A by linarith) hCp
    linarith
  · filter_upwards [hAe,hCe,hcopy,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with ω ha hcnoise hcopy hgood hω
    obtain ⟨⟨n,τ,hτ,hn,hfirst⟩,hnoise,hWq,hglobalx,hglobalw⟩ := ha hω.1
    obtain ⟨hxnoise,hwnoise⟩ := hcnoise hω.2
    have he : (τc ω:ℝ) = τ := Roles.copyStart_eq E (T ω) h H ω n τ right hτ hn hfirst
    have hτc : (τc ω:ℝ) ∈ Icc ((T ω):ℝ) ((T ω)+h) := he ▸ hτ
    let R := E.supportHistory ω
    let hist := ((R.toFinite H).coupledHistory false).val
    have hτH : (τc ω:ℝ)+hc ≤ H := by exact_mod_cast ((add_le_add ((Roles.copyStart_le E (T ω) h
      ω).trans (add_le_add (hTc ω) le_rfl)) le_rfl).trans hH)
    have hn' : hist.val n = (τ,Sum.inl right) := hn
    have hfirst' : ∀ m s i, hist.val m = (s,Sum.inl i) → ((T ω):ℝ) ≤ s → τ ≤ s :=
      fun m s i hm hs ↦ hfirst m s i hm hs
    have hui : ∀ s ∈ Ioc (τc ω:ℝ) (τc ω+hc), R.input s =
        fun i ↦ if i = address right then P.activity.σ else 0 := by
      intro s hs
      rw [input_from_native_history P B hB H W ω hgood H s
        ⟨(τc ω).coe_nonneg.trans hs.1.le,hs.2.trans hτH⟩]
      exact hcopy hist ((R.toFinite H).coupledHistory false).property n τ right hn' hτ.1 hfirst'
        s (by simpa only [he] using hs)
    have hnoiseC : ∀ s ∈ Icc (0:ℝ) (τc ω+hc), ∀ i,
        |R.driver s.toNNReal (.inr (.inl i))| ≤ bx+bqx+bc := by
      intro s hs i
      exact cumulative_bound (fun r ↦ R.driver r.toNNReal (.inr (.inl i)))
        (τc ω).coe_nonneg hbc.le
        (fun r hr ↦ hnoise r ⟨hr.1,hr.2.trans hτc.2⟩ i)
        (by simpa only [Real.toNNReal_coe] using fun r hr ↦ hxnoise r hr i) s hs
    have hsum : 0 ≤ bx+bqx+bc := by positivity
    have hcaps := activity_trace_caps P B hB H W ω hsum hX.le hnoiseC
    have hpulse := quiet_pulse P B hB H W ω hsum hX.le hatt hnoiseC
    have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
    have hWc := Query.relation_closed P hsat R rfl (τc ω) hc P.activity.σ_pos.le hX0 hK2 hbwc.le
      (fun i j ↦ (hWq (τc ω) hτc i j).le)
      (fun s hs i ↦ (hcaps s ⟨(τc ω).coe_nonneg.trans hs.1,hs.2⟩ i).1.2)
      (fun s hs i ↦ (hcaps s ⟨(τc ω).coe_nonneg.trans hs.1,hs.2⟩ i).2.2)
      (by intro s hs i; rw [hui s hs]; dsimp only; split_ifs <;> linarith [P.activity.σ_pos])
      (fun s hs ↦ hpulse s ⟨(τc ω).coe_nonneg.trans hs.1.le,hs.2⟩) hwnoise hcclose
    have hread := Query.copy_read P hres R rfl (τc ω) hc (address right) hbc.le hv hA
      (fun s hs i ↦ (hcaps s ⟨(τc ω).coe_nonneg.trans hs.1,hs.2⟩ i).1.2)
      (fun s hs i j ↦ (hWc s hs i j).le) hui
      (fun s hs ↦ hpulse s ⟨(τc ω).coe_nonneg.trans hs.1.le,hs.2⟩)
      (fun s hs ↦ hxnoise s hs (address right)) hmargin
    exact ⟨⟨n,τ,hτ,hn,hfirst,by simpa only [he] using hread⟩,hglobalx,hglobalw⟩

end
end MindFormal.PageReductions.Flat
