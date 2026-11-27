import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeConfidenceProtocol
import MindFormal.Equations.ReportIllustrations
set_option linter.style.header false

namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set OwnNoiseToolkit MatchedSaving
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
  {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a}
  {C : RecallInputs L} {D : Type*}

namespace ConfidenceProtocol
variable (P : ConfidenceProtocol C D)

/-- Final cutoff tests on the computed category intervals. They are
separate from acquisition, retention, state closure, and native competence. -/
def HighCutoff (bH : ℝ) : Prop :=
  ∀ ω (hω : ω ∈ B.stream) d, P.predicted ω hω (true,d) = bH
def LowCutoff (bL : ℝ) : Prop :=
  ∀ ω (hω : ω ∈ B.stream) d, P.predicted ω hω (false,d) ≤ bL

/-- The same full-history measurable event carries zero-start acquisition,
retention through the intervening transition, the enclosure at every time,
and both native answers at every assigned delay. Its price is the sum of
all original scalar bracket prices and the preparation failure, capped at 1.
No independence, completed laboratory history, or high-rating premise is used. -/
theorem finite (hH : H ≤ E.horizon) (hresponse : ∀ z, E.mind.response z = z)
    {bH bL : ℝ} (hhigh : P.HighCutoff bH) (hlow : P.LowCutoff bL) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (L.acquired ω ≤ ownValue E ω i m a (L.training ω).finish ∧
          ownValue E ω i m a (L.training ω).finish ≤ L.acquiredUpper ω ∧
          L.retained ω ≤ ownValue E ω i m a (L.start ω)) ∧
        (∀ t ∈ Icc (0 : ℝ) H, C.Enclosed ω t ((E.supportHistory ω).realPath t)) ∧
        (∀ d, P.plan.observed (true,d) ω = fun q ↦ Sum.inl (P.plan.label ω (true,d) q)) ∧
        (∀ d, P.plan.observed (false,d) ω = fun q ↦ Sum.inl (P.plan.label ω (false,d) q)) ∧
        ∀ d, P.rating (true,d) ω = bH ∧ P.rating (false,d) ω ≤ bL := by
  obtain ⟨good,hm,hs,hp,hg⟩ := B.event hH
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ?_⟩
  have hgood := (hg ω hω).1
  have hb : BoxPath B ω := fun t ht ↦ ((hg ω hω).2.2 t ht).1
  have hn : NoisePath B ω := fun t ht c ↦ (((hg ω hω).2.2 t ht).2 c).le
  refine ⟨L.endpoints hresponse (hs hω) hn,
    fun t ht ↦ C.enclosed hresponse hgood (hs hω) hb hn ht,
    fun d ↦ P.plan.records hresponse hgood (hs hω) hb hn (true,d),
    fun d ↦ P.plan.records hresponse hgood (hs hω) hb hn (false,d),fun d ↦ ?_⟩
  rw [P.rating_eq_predicted hresponse hgood (hs hω) hb hn (true,d),
    P.rating_eq_predicted hresponse hgood (hs hω) hb hn (false,d)]
  exact ⟨hhigh ω (hs hω) d,hlow ω (hs hω) d⟩

/-- F1.10 on the measured native two-answer means. The integrability of
both means is derived from finite native record measurability and [1,7]. -/
theorem expectations (hH : H ≤ E.horizon) (hresponse : ∀ z, E.mind.response z = z)
    {bH bL : ℝ} (hbH : bH ∈ Icc (1 : ℝ) 7) (hgap : bL < bH)
    (hhigh : P.HighCutoff bH) (hlow : P.LowCutoff bL) (d : D) :
    |(∫ ω, P.rating (true,d) ω ∂E.ground.μ) - bH| ≤ 6 * B.errorProbability ∧
    (bH - bL) * (1 - B.errorProbability) - 6 * B.errorProbability ≤
      (∫ ω, P.rating (true,d) ω ∂E.ground.μ) -
        (∫ ω, P.rating (false,d) ω ∂E.ground.μ) := by
  have := E.ground.probability
  obtain ⟨good,hm,_,hp,hg⟩ := P.finite hH hresponse hhigh hlow
  have hf : E.ground.μ.real goodᶜ ≤ B.errorProbability := by
    have ht := measureReal_add_measureReal_compl (μ := E.ground.μ) hm
    rw [probReal_univ] at ht
    linarith
  have hiH := P.rating_integrable (true,d)
  have hiL := P.rating_integrable (false,d)
  have lo := bounded_read_gap E.ground.μ good hm
    (fun ω ↦ P.rating (true,d) ω - bH) (hiH.sub (integrable_const bH))
    (gap := 0) le_rfl (by norm_num : (0 : ℝ) ≤ 6) hf
    (fun ω hω ↦ by rw [(hg ω hω).2.2.2.2 d |>.1]; simp)
    (fun ω _ ↦ by linarith [(P.rating_range (true,d) ω).1,hbH.2])
  have up := bounded_read_gap E.ground.μ good hm
    (fun ω ↦ bH - P.rating (true,d) ω) ((integrable_const bH).sub hiH)
    (gap := 0) le_rfl (by norm_num : (0 : ℝ) ≤ 6) hf
    (fun ω hω ↦ by rw [(hg ω hω).2.2.2.2 d |>.1]; simp)
    (fun ω _ ↦ by linarith [(P.rating_range (true,d) ω).2,hbH.1])
  have gap := bounded_read_gap E.ground.μ good hm
    (fun ω ↦ P.rating (true,d) ω - P.rating (false,d) ω) (hiH.sub hiL)
    (gap := bH - bL) (sub_nonneg.mpr hgap.le) (by norm_num : (0 : ℝ) ≤ 6) hf
    (fun ω hω ↦ by
      obtain ⟨hh,hl⟩ := (hg ω hω).2.2.2.2 d
      linarith)
    (fun ω _ ↦ by linarith [(P.rating_range (true,d) ω).1,(P.rating_range (false,d) ω).2])
  rw [integral_sub hiH (integrable_const bH)] at lo
  rw [integral_sub (integrable_const bH) hiH] at up
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at lo up
  rw [integral_sub hiH hiL] at gap
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,gap⟩

/-- The source's strict finite-noise margin is checked, rather than an
arbitrarily chosen empirical amplitude being declared small enough. -/
theorem strict_gap (hH : H ≤ E.horizon) (hresponse : ∀ z, E.mind.response z = z)
    {bH bL : ℝ} (hbH : bH ∈ Icc (1 : ℝ) 7) (hgap : bL < bH)
    (hhigh : P.HighCutoff bH) (hlow : P.LowCutoff bL)
    (hbudget : B.errorProbability < (bH - bL) / (6 + (bH - bL))) (d : D) :
    (∫ ω, P.rating (false,d) ω ∂E.ground.μ) <
      ∫ ω, P.rating (true,d) ω ∂E.ground.μ := by
  have he := (P.expectations hH hresponse hbH hgap hhigh hlow d).2
  have hd : 0 < 6 + (bH - bL) := by linarith
  have hm := (lt_div_iff₀ hd).mp hbudget
  nlinarith

/-- Learned positive value survives the full intervening interval and
strengthens a later native recollection whenever its computed complete
input, competitor, scale, response and noise margins close. -/
theorem acquired_retained_recollection (hH : H ≤ E.horizon)
    (hresponse : ∀ z, E.mind.response z = z) {bH bL : ℝ}
    (hbH : bH ∈ Icc (1 : ℝ) 7) (hgap : bL < bH)
    (hretained : ∀ ω ∈ B.stream, 0 < L.retained ω)
    (hhigh : P.HighCutoff bH) (hlow : P.LowCutoff bL)
    (hbudget : B.errorProbability < (bH - bL) / (6 + (bH - bL))) :
    (∀ d, (∫ ω, P.rating (false,d) ω ∂E.ground.μ) <
      ∫ ω, P.rating (true,d) ω ∂E.ground.μ) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < E.ground.μ.real good ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, 0 < ownValue E ω i m a (L.training ω).finish ∧
        0 < ownValue E ω i m a (L.start ω) ∧
        ∀ d, P.rating (false,d) ω < P.rating (true,d) ω := by
  obtain ⟨good,hm,hs,hp,hg⟩ := P.finite hH hresponse hhigh hlow
  have hden : 0 < 6 + (bH - bL) := by linarith
  have hf : B.errorProbability < 1 :=
    hbudget.trans ((div_lt_one hden).mpr (by linarith))
  refine ⟨P.strict_gap hH hresponse hbH hgap hhigh hlow hbudget,
    good,hm,lt_of_lt_of_le (by linarith : 0 < 1 - B.errorProbability) hp,hp,fun ω hω ↦ ?_⟩
  refine ⟨(L.acquired_positive ω (hs hω)).trans_le (hg ω hω).1.1,
    (hretained ω (hs hω)).trans_le (hg ω hω).1.2.2,fun d ↦ ?_⟩
  obtain ⟨hh,hl⟩ := (hg ω hω).2.2.2.2 d
  linarith

end ConfidenceProtocol
end
end MindFormal.ValueRetention
