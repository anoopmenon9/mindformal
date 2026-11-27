import MindFormal.Chapters.Ch10.L82.PrimitiveRowCase

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The ordinary CR0 focus qualification during the latter half of a
block. This uses the actual continuous activity and current value read,
including the awareness part of IV's minimum guard. An actual late
release is identified explicitly; its existence in the continuing
interpreter and the complete row certificate remain separate work. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N : ℕ}

theorem late_decay_bound {ν t : ℝ} (hν : 20 ≤ ν) (ht : 1/2 ≤ t) :
    Real.exp (-ν*t) ≤ 1/36 := by
  have hz : 10 ≤ ν*t := by nlinarith
  have he := Real.add_one_le_exp (ν*t/2)
  have hp := (Real.exp_pos (ν*t/2)).le
  have heq : Real.exp (ν*t)=Real.exp (ν*t/2)*Real.exp (ν*t/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hl : (36:ℝ) ≤ Real.exp (ν*t) := by rw [heq]; nlinarith
  rw [neg_mul,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hl

theorem activity_bracket_at (G : PhysicalGlobalData N 2 Unit Unit)
    (i : Fin N) {lo hi b t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hnoise : ∀ s∈Icc (0:ℝ) 1,|mindActivity (G.driver s.toNNReal) i| ≤ b)
    (hlo : ∀ s∈Icc (0:ℝ) 1,lo ≤ G.target i s)
    (hhi : ∀ s∈Icc (0:ℝ) 1,G.target i s ≤ hi) :
    lo+(G.x 0 i-lo)*Real.exp (-G.data.activity.ν*t)-2*b ≤ G.x t i ∧
      G.x t i ≤ hi+(G.x 0 i-hi)*Real.exp (-G.data.activity.ν*t)+2*b := by
  have hl := expConv_mono G.data.activity.ν_pos ht.1 (le_refl (G.x 0 i))
    intervalIntegrable_const (G.target_integrable i ht.1)
      (fun s hs ↦ hlo s ⟨hs.1,hs.2.trans ht.2⟩)
  have hh := expConv_mono G.data.activity.ν_pos ht.1 (le_refl (G.x 0 i))
    (G.target_integrable i ht.1) intervalIntegrable_const
      (fun s hs ↦ hhi s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [expConv_const _ _ _ _ G.data.activity.ν_pos] at hl hh
  change _ ≤ G.targetConv i t at hl
  change G.targetConv i t ≤ _ at hh
  have he := abs_le.mp (G.activity_near_targetConv i hnoise t ht)
  change -(2*b) ≤ G.x t i-G.targetConv i t ∧
    G.x t i-G.targetConv i t ≤ 2*b at he
  constructor <;> linarith [he.1,he.2]

/-- A foreground qualifies for both parts of IV and every background
fails its awareness part. The pulse can therefore continue to be the
actual native pulse in all preceding full-input calculations. -/
theorem late_focus_guards (P : ComputationalParameters N)
    (G : PhysicalGlobalData N 2 Unit Unit)
    (hdata : G.data=P.mind.drift) (hreads : G.reads=P.mind.reads)
    (hχ : P.χ ≤ 1/(4096*(N:ℝ))) (correct : Fin N)
    (hx0 : ∀ i,G.x 0 i ≤ 11/10)
    (hnoise : ∀ i,∀ s∈Icc (0:ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom N)
    (hf : ∀ s∈Icc (0:ℝ) 1,(41/100:ℝ) ≤ G.target correct s)
    (hb : ∀ i,i≠correct → ∀ s∈Icc (0:ℝ) 1,G.target i s ≤ 12/100)
    (t : ℝ) (ht : t∈Icc (1/2:ℝ) 1) :
    0 ≤ G.reads.guards true (G.realPath t) correct ∧
      ∀ i,i≠correct → G.reads.guards true (G.realPath t) i<0 := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast P.size
  have hm := room_bounds hN
  have hν : 20 ≤ G.data.activity.ν := by rw [hdata]; exact P.ν_lower
  have he := late_decay_bound hν ht.1
  have he0 := (Real.exp_pos (-G.data.activity.ν*t)).le
  have ht0 : t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have hc := (le_div_iff₀ (by positivity : (0:ℝ)<4096*N)).mp hχ
  have hχb : P.χ ≤ 1/16384 := by nlinarith [P.χ_pos]
  have hxnon : 0 ≤ G.x 0 correct := (G.realPath 0).property.1 correct
  have hfront := (activity_bracket_at G correct ht0 (hnoise correct) hf
    (fun s _ ↦ (G.target_bounds correct s).2.le)).1
  unfold activityNoiseRoom at hfront
  have hfrontx : (39/100:ℝ)<G.x t correct := by
    nlinarith [mul_nonneg hxnon he0]
  have hscore := (abs_lt.mp (computational_score_error P G t true correct)).1
  have hfrontscore : (38/100:ℝ)<P.mind.reads.scores true (G.realPath t) correct := by
    linarith
  constructor
  · rw [hreads]
    change 0 ≤ min (G.x t correct-1/5)
      (P.mind.reads.scores true (G.realPath t) correct-1/4)
    exact le_min (by linarith) (by linarith)
  · intro i hi
    have hback := (activity_bracket_at G i ht0 (hnoise i)
      (fun s _ ↦ (G.target_bounds i s).1) (hb i hi)).2
    unfold activityNoiseRoom at hback
    have hinit := mul_le_mul_of_nonneg_right (hx0 i) he0
    have hbackx : G.x t i<(15/100:ℝ) := by nlinarith
    rw [hreads]
    change min (G.x t i-1/5)
      (P.mind.reads.scores true (G.realPath t) i-1/4)<0
    exact (min_le_left _ _).trans_lt (by linarith)

/-- When the actual focus schedule releases in this interval, it
immediately selects the sole eligible foreground, with the native tie
rule and no prescribed response time substituted into the state. -/
theorem focus_at_late_release (G : PhysicalGlobalData N 2 Unit Unit) (H : ℝ≥0) (k : ℕ)
    (correct : Fin N) {t : ℝ} (hH : t ≤ H)
    (hrelease : (G.native H true).release k=t)
    (hfront : 0 ≤ G.reads.guards true (G.realPath t) correct)
    (hback : ∀ i,i≠correct → G.reads.guards true (G.realPath t) i<0) :
    ((G.native H true).search k).event=some (t,correct) := by
  apply (native_event_iff ((G.native H true).search k) correct).2
  have honly (i : Fin N) (hi : 0 ≤ G.reads.guards true (G.realPath t) i) : i=correct := by
    by_contra hn
    exact (not_lt_of_ge hi) (hback i hn)
  refine ⟨by rw [hrelease],hH,hfront,?_,?_,?_⟩
  · intro s hs hst _
    rw [hrelease] at hs
    exact False.elim (not_lt_of_ge hs hst)
  · intro i hi
    rw [honly i hi]
  · intro i hi _
    rw [honly i hi]

end
end MindFormal.Logic.L82.Paper
