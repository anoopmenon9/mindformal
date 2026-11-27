import MindFormal.Chapters.Ch05.RetellingOwn
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem writer_abs_bound {β p x e w pc xc ec wc : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hp' : p ≤ pc) (hx' : x ≤ xc) (he : |e| ≤ ec) (hw : |w| ≤ wc) :
    |writerFactor β p x e w| ≤ (1-β)*pc*ec+β*xc*(pc+wc) := by
  have hc : 0 ≤ pc := hp.trans hp'
  have hec : 0 ≤ ec := (abs_nonneg e).trans he
  have hwc : 0 ≤ wc := (abs_nonneg w).trans hw
  have h1 : |(1-β)*p*e| ≤ (1-β)*pc*ec := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hβ1),abs_of_nonneg hp]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hβ1)) he
      (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hβ1) hc)
  have h2 : |β*x*(p-w)| ≤ β*xc*(pc+wc) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hβ,abs_of_nonneg hx]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hx' hβ)
      ((abs_sub p w).trans ?_) (abs_nonneg _) (mul_nonneg hβ (hx.trans hx'))
    rw [abs_of_nonneg hp]
    exact add_le_add hp' hw
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- F2.7 prices only the direct change during this actual interval.
All cue/detail/error/link and gain caps concern the complete internal run. -/
theorem extra_rehearsal (E : StateExperiment Ω N n T Λ J) (ω : Ω) (d b c : Fin N)
    {a t pc xc ec wc m noise : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hcap : ∀ s ∈ Icc a t,
      (E.supportHistory ω).p s c ≤ pc ∧
      (E.supportHistory ω).x s d ≤ xc ∧ (E.supportHistory ω).x s b ≤ xc ∧
      |actualError (E.supportHistory ω) d s| ≤ ec ∧ |actualError (E.supportHistory ω) b s| ≤ ec ∧
      |(E.supportHistory ω).W s d c| ≤ wc ∧ |(E.supportHistory ω).W s b c| ≤ wc ∧
      (E.supportHistory ω).gain s ≤ m)
    (hn : |detailNoise (E.supportHistory ω) d b c t-
      detailNoise (E.supportHistory ω) d b c a| ≤ noise) :
    |detail (E.supportHistory ω) d b c t-detail (E.supportHistory ω) d b c a| ≤
      (t-a)*m*(2*(1-E.mind.β)*pc*ec+2*E.mind.β*xc*(pc+wc))+noise := by
  let G := E.supportHistory ω
  let K := (1-G.data.β)*pc*ec+G.data.β*xc*(pc+wc)
  have hbnd : ∀ s ∈ Icc a t,
      |detailForcing G d b c s-detailLoss G d c s*detail G d b c s| ≤ m*(2*K) := by
    intro s hs
    obtain ⟨hpc,hxd,hxb,hed,heb,hwd,hwb,hm⟩ := hcap s hs
    have hd := writer_abs_bound E.admission.binding_positive.le E.admission.binding_lt_one.le
      (own_presence_nonneg E ω c s) ((G.realPath s).property.1 d) hpc hxd hed hwd
    have hb := writer_abs_bound E.admission.binding_positive.le E.admission.binding_lt_one.le
      (own_presence_nonneg E ω c s) ((G.realPath s).property.1 b) hpc hxb heb hwb
    change |writerFactor G.data.β (G.p s c) (G.x s d) (actualError G d s) (G.W s d c)| ≤ K at hd
    change |writerFactor G.data.β (G.p s c) (G.x s b) (actualError G b s) (G.W s b c)| ≤ K at hb
    have heq : detailForcing G d b c s-detailLoss G d c s*detail G d b c s =
        G.gain s*(writerFactor G.data.β (G.p s c) (G.x s d) (actualError G d s) (G.W s d c)-
          writerFactor G.data.β (G.p s c) (G.x s b) (actualError G b s) (G.W s b c)) := by
      rw [← detail_drift_loss]
      rw [actual_writer_drift,actual_writer_drift]
      change G.gain s*writerFactor G.data.β (G.p s c) (G.x s d) (actualError G d s) (G.W s d c)-
        G.gain s*writerFactor G.data.β (G.p s c) (G.x s b) (actualError G b s) (G.W s b c) = _
      ring
    rw [heq,abs_mul,abs_of_pos (ProjectedHistory.own_gain_pos E ω s)]
    apply mul_le_mul hm ((abs_sub _ _).trans ?_) (abs_nonneg _)
      ((ProjectedHistory.own_gain_pos E ω s).le.trans hm)
    change _ ≤ 2*K
    linarith
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s ↦ detailForcing G d b c s-detailLoss G d c s*detail G d b c s)
    (a := a) (b := t) (by
      intro s hs
      rw [uIoc_of_le hat] at hs
      simpa only [Real.norm_eq_abs] using hbnd s ⟨hs.1.le,hs.2⟩)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hat)] at hi
  rw [detail_increment G d b c ha hat]
  calc
    _ ≤ |∫ s in a..t, detailForcing G d b c s-detailLoss G d c s*detail G d b c s|+
      |detailNoise G d b c t-detailNoise G d b c a| := abs_add_le _ _
    _ ≤ m*(2*K)*(t-a)+noise := add_le_add hi hn
    _ = _ := by
      change m*(2*((1-E.mind.β)*pc*ec+E.mind.β*xc*(pc+wc)))*(t-a)+noise = _
      ring

/-- Disjoint rehearsal intervals pay each original innovation increment
separately. This is the sum of direct interval changes, not a bound on later
indirect changes throughout the rest of the mind. -/
theorem sum_interval_changes {I : Type*} (S : Finset I) (change bill : I → ℝ)
    (h : ∀ i ∈ S, |change i| ≤ bill i) : |∑ i ∈ S, change i| ≤ ∑ i ∈ S, bill i :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

/-- The native finite sum version of F2.7. Each actual interval carries
its own original innovation-increment allowance. The conclusion is only the
sum of direct interval changes, also when the intervals are disjoint. -/
theorem extra_rehearsal_sum {I : Type*} (S : Finset I)
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (d b c : Fin N)
    (a t pc xc ec wc m noise : I → ℝ)
    (ha : ∀ k ∈ S, 0 ≤ a k) (hat : ∀ k ∈ S, a k ≤ t k)
    (hcap : ∀ k ∈ S, ∀ s ∈ Icc (a k) (t k),
      (E.supportHistory ω).p s c ≤ pc k ∧
      (E.supportHistory ω).x s d ≤ xc k ∧ (E.supportHistory ω).x s b ≤ xc k ∧
      |actualError (E.supportHistory ω) d s| ≤ ec k ∧ |actualError (E.supportHistory ω) b s| ≤ ec k ∧
      |(E.supportHistory ω).W s d c| ≤ wc k ∧ |(E.supportHistory ω).W s b c| ≤ wc k ∧
      (E.supportHistory ω).gain s ≤ m k)
    (hn : ∀ k ∈ S, |detailNoise (E.supportHistory ω) d b c (t k)-
      detailNoise (E.supportHistory ω) d b c (a k)| ≤ noise k) :
    |∑ k ∈ S, (detail (E.supportHistory ω) d b c (t k)-detail (E.supportHistory ω) d b c (a k))| ≤
      ∑ k ∈ S, ((t k-a k)*m k*(2*(1-E.mind.β)*pc k*ec k+2*E.mind.β*xc k*(pc k+wc k))+noise k) := by
  apply sum_interval_changes
  intro k hk
  exact extra_rehearsal E ω d b c (ha k hk) (hat k hk) (hcap k hk) (hn k hk)

end
end MindFormal.Retelling
