import MindFormal.Chapters.Ch06.ResponsiveConsequences.Rates
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set Filter
open scoped NNReal Topology

/-- The SR6 logarithmic delay is the infimum, including immediate return
and zero excess. Strict reach at a positive zero is deliberately excluded. -/
theorem fading_infimum {excess allowance rate : ℝ}
    (he : 0 ≤ excess) (ha : 0 < allowance) (hr : 0 < rate) :
    let delay := if excess = 0 then 0 else max 0 (Real.log (excess/allowance)/rate)
    IsGLB {t : ℝ | 0 ≤ t ∧ excess*Real.exp (-rate*t) < allowance} delay ∧
    (excess = 0 → ∀ t, 0 ≤ t → excess*Real.exp (-rate*t) < allowance) ∧
    (0 < excess → ∀ t,
      (excess*Real.exp (-rate*t) < allowance ↔ Real.log (excess/allowance)/rate < t)) := by
  intro delay
  by_cases hz : excess = 0
  · subst excess
    simp only [delay,ite_eq_left rfl]
    refine ⟨⟨fun t ht ↦ ht.1,fun c hc ↦ hc ⟨le_rfl,by simpa using ha⟩⟩,
      by simp [ha],by simp⟩
  · have hp : 0 < excess := lt_of_le_of_ne he (Ne.symm hz)
    have hf := fun t ↦ fading_load_clock (t := t) hp ha hr
    simp only [delay,ite_eq_right hz]
    refine ⟨⟨?_,?_⟩,fun h ↦ (hz h).elim,fun _ t ↦ hf t⟩
    · intro t ht
      exact max_le ht.1 ((hf t).mp ht.2).le
    · intro c hc
      by_contra hn
      have hlt : max 0 (Real.log (excess/allowance)/rate) < c := lt_of_not_ge hn
      let t := (max 0 (Real.log (excess/allowance)/rate)+c)/2
      have ht : max 0 (Real.log (excess/allowance)/rate) < t := by dsimp [t]; linarith
      have hm := hc (show t ∈ {t : ℝ | 0 ≤ t ∧ excess*Real.exp (-rate*t) < allowance}
        from ⟨(le_max_left _ _).trans ht.le,(hf t).mpr (lt_of_le_of_lt (le_max_right _ _) ht)⟩)
      dsimp [t] at hm
      linarith

/-- Complete held useful input and complete exponentially fading competing
load, with every writer left in the reference. The formula is conditional
on these aggregate profiles, exactly as SR6 prescribes. -/
theorem fading_return {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N)
    {response Jstar Hinf excess rate need : ℝ}
    (hJ : 0 < Jstar) (hH : 0 < Hinf) (he : 0 ≤ excess) (hr : 0 < rate)
    (hn : 0 < need)
    (profile : ∀ t ∈ Icc response H,
      R.useful i t = Jstar ∧ R.rest i t = Hinf+excess*Real.exp (-rate*(t-response))) :
    let θ := d.activity.g+need
    let S := (1-θ)/θ*Jstar-Hinf
    (∀ t ∈ Icc response H,
      (need < R.target i t ↔ excess*Real.exp (-rate*(t-response)) < S)) ∧
    (S ≤ 0 → ∀ t ∈ Icc response H, R.target i t ≤ need) ∧
    (0 < S →
      let delay := if excess = 0 then 0 else max 0 (Real.log (excess/S)/rate)
      IsGLB {t : ℝ | response ≤ t ∧
        excess*Real.exp (-rate*(t-response)) < S} (response+delay) ∧
      ∀ t ∈ Icc response H, 0 < excess →
        (need < R.target i t ↔ response+Real.log (excess/S)/rate < t)) := by
  intro θ S
  have hθ : 0 < θ := add_pos d.activity.g_pos hn
  have heq (t) (ht : t ∈ Icc response H) :
      need < R.target i t ↔ excess*Real.exp (-rate*(t-response)) < S := by
    rw [R.target_share, (profile t ht).1,(profile t ht).2,
      signed_reserve_target hJ.le (by positivity) hn]
    have hid : θ*S = (1-θ)*Jstar-θ*Hinf := by
      dsimp [S]; field_simp
    change 0 < (1-θ)*Jstar-θ*(Hinf+excess*Real.exp (-rate*(t-response))) ↔ _
    constructor <;> intro hh
    · exact (mul_lt_mul_iff_right₀ hθ).mp (by nlinarith [hid])
    · nlinarith [mul_lt_mul_of_pos_left hh hθ]
  refine ⟨heq,?_,?_⟩
  · intro hs t ht
    by_contra hh
    have hh' := (heq t ht).mp (lt_of_not_ge hh)
    have hp : 0 ≤ excess*Real.exp (-rate*(t-response)) := by positivity
    linarith
  · intro hs delay
    have hf := fading_infimum he hs hr
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro t ht
      have hl := hf.1.1 (show t-response ∈ {z : ℝ | 0 ≤ z ∧
        excess*Real.exp (-rate*z) < S} from ⟨sub_nonneg.mpr ht.1,ht.2⟩)
      change delay ≤ t-response at hl
      linarith
    · intro c hc
      have hh : c-response ≤ delay := hf.1.2 (by
        intro z hz
        have hz0 : 0 ≤ z := hz.1
        have hm := hc (show response+z ∈ {t : ℝ | response ≤ t ∧
          excess*Real.exp (-rate*(t-response)) < S} from by
            exact ⟨by linarith,by simpa only [add_sub_cancel_left] using hz.2⟩)
        linarith)
      linarith
    · intro t ht hp
      rw [heq t ht,fading_load_clock hp hs hr]
      constructor <;> intro hh <;> linarith

/-- SR7's response-delay derivative. Both held target levels are complete
targets, rather than held primary inputs or a frozen relation bank. -/
theorem awareness_delay_derivative {ν pre post x0 α response : ℝ}
    (hν : 0 < ν) (hx : x0 < α) (hpre : pre ≤ α) (hpost : α < post)
    (hr : 0 ≤ response) :
    let xr := referenceActivity ν pre x0 response
    HasDerivAt (fun r ↦ r + Real.log ((post-referenceActivity ν pre x0 r)/(post-α))/ν)
      ((post-pre)/(post-xr)) response ∧ 0 < (post-pre)/(post-xr) := by
  intro xr
  have hxr : xr < α := unreachable_reference hν hx hpre hr
  have hden : post-xr ≠ 0 := ne_of_gt (by linarith)
  have hpa : post-α ≠ 0 := ne_of_gt (by linarith)
  have hx' := referenceActivity_solves ν pre x0 response
  have hlog := (((hx'.const_sub post).div_const (post-α)).log
    (div_ne_zero hden hpa)).div_const ν
  have hd := (hasDerivAt_id response).add hlog
  refine ⟨?_,div_pos (by linarith) (by linarith)⟩
  apply hd.congr_deriv
  dsimp [xr] at hden ⊢
  field_simp [hν.ne',hden,hpa]
  ; ring

/-- SR7 on the existing reference, including absence of an earlier hit and
the exact finite-pulse test. A target jump does not jump the activity. -/
theorem awareness_clock {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) {response pre post α : ℝ}
    (hr : 0 ≤ response) (hrH : response ≤ H)
    (hx : R.path.IccExtend H.property 0 (.inr (.inl i)) < α)
    (hpre : pre ≤ α) (hpost : α < post)
    (before : ∀ s ∈ Ioc 0 response, R.target i s = pre)
    (after : ∀ s ∈ Ioc response H, R.target i s = post) :
    let x := fun t ↦ R.path.IccExtend H.property t (.inr (.inl i))
    let xr := referenceActivity d.activity.ν pre (x 0) response
    let hit := response+Real.log ((post-xr)/(post-α))/d.activity.ν
    x response = xr ∧
    (∀ t ∈ Icc 0 response, x t < α) ∧
    (∀ t ∈ Icc response H,
      x t = referenceActivity d.activity.ν post xr (t-response) ∧
      (α ≤ x t ↔ hit ≤ t)) ∧
    (∀ pulse, 0 ≤ pulse → response+pulse ≤ H →
      ((∃ t ∈ Icc response (response+pulse), α ≤ x t) ↔
        α ≤ post+(xr-post)*Real.exp (-d.activity.ν*pulse))) ∧
    type_of% (awareness_delay_derivative d.activity.ν_pos hx hpre hpost hr) := by
  intro x xr hit
  have hresp : x response = xr := by
    have hc := learningReference_activity_const R i
      (t0 := 0) (t := response) le_rfl hr hrH before
    change x response = referenceActivity d.activity.ν pre (x 0) (response-0) at hc
    simpa only [sub_zero] using hc
  have hxr : xr < α := unreachable_reference d.activity.ν_pos hx hpre hr
  have hp (t) (ht : t ∈ Icc response H) :
      x t = referenceActivity d.activity.ν post xr (t-response) ∧ (α ≤ x t ↔ hit ≤ t) := by
    have hc := learningReference_activity_const R i hr ht.1 ht.2
      (fun s hs ↦ after s ⟨hs.1,hs.2.trans ht.2⟩)
    change x t = referenceActivity d.activity.ν post (x response) (t-response) at hc
    rw [hresp] at hc
    refine ⟨hc,?_⟩
    rw [hc,qualification_iff d.activity.ν_pos hxr hpost]
    change Real.log ((post-xr)/(post-α))/d.activity.ν ≤ t-response ↔ hit ≤ t
    dsimp [hit]; constructor <;> intro hh <;> linarith
  refine ⟨hresp,?_,hp,?_,awareness_delay_derivative d.activity.ν_pos hx hpre hpost hr⟩
  · intro t ht
    have hc := learningReference_activity_const R i (t0 := 0) (t := t) le_rfl ht.1
      (ht.2.trans hrH)
      (fun s hs ↦ before s ⟨hs.1,hs.2.trans ht.2⟩)
    change x t = _ at hc
    simp only [sub_zero] at hc
    rw [hc]
    exact unreachable_reference d.activity.ν_pos hx hpre ht.1
  · intro pulse hpu hpuH
    have he := hp (response+pulse) ⟨by linarith,hpuH⟩
    have heq : x (response+pulse) = post+(xr-post)*Real.exp (-d.activity.ν*pulse) := by
      simpa only [add_sub_cancel_left,referenceActivity] using he.1
    rw [← heq]
    constructor
    · rintro ⟨t,ht,hh⟩
      exact he.2.mpr (((hp t ⟨ht.1,ht.2.trans hpuH⟩).2.mp hh).trans ht.2)
    · intro hh; exact ⟨response+pulse,⟨by linarith,le_rfl⟩,hh⟩

end
end MindFormal.ResponsiveConsequences
