import MindFormal.Chapters.Ch11.PageReductions.FadingComparison
set_option linter.style.header false

/-! The original A5 event and numerical bill, for the original experiment. -/
namespace MindFormal.PageReductions.Fading
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Flat.Parameters N) (G : EquationGround Ω (Flat.Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (Flat.mind P) G)
local notation "E" => Flat.experimentWorld P G hG H W

/-- A5 with its printed allowance and union bill. The source's prescribed
calendar is a world hold, not an unpriced restriction on actual histories.
All reference errors, the full writer bound and both silent native records
are conclusions on one measurable event. The value coordinates stay live. -/
theorem a5_certificate (hsat : P.saturated = true) (hres : P.residue = P.focus)
    (hatt : P.attention = 2) (hact : P.action = 2)
    (f : ℝ → Fin N → ℝ) {U s m : ℝ} (hU : 0 ≤ U)
    (hnoise : ∀ c, P.noise c = s) (T : ℝ≥0) (hT : 0 < T) (hTH : T ≤ H)
    (hf : ∀ i, IntervalIntegrable (fun t ↦ f t i) volume 0 T)
    (hworldBound : ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) T,
      ∀ hist, ChronologicalHistory hist → ∀ i, strictPastInput W.world t hist ω i ≤ U)
    (hworldTarget : ∀ᵐ ω ∂G.μ, ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) T →
      ∀ hist, ChronologicalHistory hist → ∀ i,
        normalizedTarget P.activity.σ P.activity.g (strictPastInput W.world t hist ω) i = f t i)
    (hm : errorZero P U T < m) :
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (2*((N:ℝ)+N^2)*Real.exp (-(allowance P U m T^2/(2*s^2*T)))) ≤ G.μ.real A ∧
      ∀ᵐ ω ∂G.μ, ω ∈ A → ∀ t ∈ Icc (0:ℝ) T,
        (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j| ≤
          writerEnvelope P U (allowance P U m T) t) ∧
        (∀ i,
          |mindActivity (((E).supportHistory ω).state t) i-
            expConv P.activity.ν 0 (fun r ↦ f r i) t| < m ∧
          |mindTrace (((E).supportHistory ω).state t) i ()-
            expConv P.rate 0 (expConv P.activity.ν 0 (fun r ↦ f r i)) t| < m) ∧
        (∀ mode k, ((((E).supportHistory ω).native t mode).search k).event = none) := by
  let b := allowance P U m T
  have hb : 0 < b := allowance_positive P hm
  have hbg : b < P.activity.g/4 := allowance_small P U m T
  obtain ⟨A, hA, hmass, hsmall⟩ := Flat.tube_event P G hG H W hb hb
    (fun i ↦ hnoise (.inr (.inl i))) (fun i j ↦ hnoise (.inl (i,j))) T hT hTH
  refine ⟨A, hA, ?_, ?_⟩
  · convert hmass using 1
    unfold Flat.tubePrice b
    congr 2
    ring
  · filter_upwards [hsmall, physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData,
      hworldBound, hworldTarget] with ω hsmall hgood hbound htarget hω
    obtain ⟨hx, hw⟩ := hsmall hω
    let R := (E).supportHistory ω
    have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :=
      Flat.input_from_native_history P G hG H W ω hgood T t ht
    have hu : ∀ t ∈ Ioc (0:ℝ) T, ∀ i, R.input t i ≤ U := by
      intro t ht i
      rw [hi t ⟨ht.1.le, ht.2⟩]
      exact hbound t ⟨ht.1.le, ht.2⟩ ((R.toFinite T).coupledHistory false).val
        ((R.toFinite T).coupledHistory false).property i
    have hmodel : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) T → ∀ i,
        normalizedTarget P.activity.σ P.activity.g (R.input t) i = f t i := by
      filter_upwards [htarget] with t ht htT i
      rw [hi t htT]
      exact ht htT ((R.toFinite T).coupledHistory false).val
        ((R.toFinite T).coupledHistory false).property i
    have herr := fading_errors P G hG H W ω hsat hres f hU hb.le hbg T.property
      hf hu hmodel hx hw
    have hquiet := Flat.quiet_events P G hG H W ω hb.le (X := 1)
      (by linarith [P.activity.g_pos]) (by rw [hatt]; norm_num)
      (by rw [hact]; norm_num) hx
    intro t ht
    refine ⟨?_, ?_, hquiet t ht⟩
    · exact fun i j ↦ relations P G hG H W ω hsat hU hb.le hbg ht.1
        (fun r hr ↦ hu r ⟨hr.1, hr.2.trans ht.2⟩)
        (fun r hr ↦ hx r ⟨hr.1, hr.2.trans ht.2⟩)
        (fun r hr ↦ hw r ⟨hr.1, hr.2.trans ht.2⟩) i j
    · intro i
      have he := herr t ht i
      have hem := allowance_error P hm
      change errorZero P U T+(errorSlope P T+2)*b < m at hem
      refine ⟨he.1.trans_lt hem, ?_⟩
      have he0 := (abs_nonneg _).trans he.1
      have hp := mul_le_mul_of_nonneg_right
        (show 1-Real.exp (-P.rate*t) ≤ 1 by linarith [Real.exp_pos (-P.rate*t)]) he0
      rw [one_mul] at hp
      exact he.2.trans_lt (hp.trans_lt hem)

end
end MindFormal.PageReductions.Fading
