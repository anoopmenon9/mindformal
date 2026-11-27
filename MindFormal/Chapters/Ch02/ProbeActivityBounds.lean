import MindFormal.Chapters.Ch02.ProbeTraceResponse
import MindFormal.Run.ComparisonRace
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology

/-- One-sided stable filtering on the open integration interval. This
form allows the native pulse to start at the endpoint being tested. -/
theorem expConv_upper_error {ν t x y e δ : ℝ} {f g : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hxy : x-y ≤ e) (hfg : ∀ s ∈ Ioo 0 t, f s-g s ≤ δ) :
    expConv ν x f t-expConv ν y g t ≤ e+δ := by
  have hk : Continuous (fun s ↦ Real.exp (-ν*(t-s))) := by fun_prop
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo ht
    ((hf.sub hg).continuousOn_mul hk.continuousOn)
    ((by fun_prop : Continuous (fun s ↦ Real.exp (-ν*(t-s))*δ)).intervalIntegrable 0 t)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hfg s hs) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_mul_const] at hi
  have hki := expKernel_integral hν t
  have hnn := (Real.exp_pos (-ν*t)).le
  have hle := Real.exp_le_one_iff.mpr (by nlinarith : -ν*t ≤ 0)
  have hini : Real.exp (-ν*t)*(x-y) ≤ e :=
    (mul_le_mul_of_nonneg_left hxy hnn).trans (mul_le_of_le_one_left he hle)
  have hscaled := mul_le_mul_of_nonneg_left hi hν.le
  have heq : expConv ν x f t-expConv ν y g t=
      Real.exp (-ν*t)*(x-y)+ν*∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*(f s-g s) := by
    have hiEq : (∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*(f s-g s))=
        (∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*f s)-
        (∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*g s) := by
      rw [← intervalIntegral.integral_sub (hf.continuousOn_mul hk.continuousOn)
        (hg.continuousOn_mul hk.continuousOn)]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      ring
    rw [hiEq,expConv_eq,expConv_eq]
    ring
  rw [heq]
  nlinarith

/-- A native selected content supplies its entire half-open focus pulse. -/
theorem expConv_upper_error_ae {ν t x y e δ : ℝ} {f g : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hxy : x-y ≤ e) (hfg : ∀ᵐ s : ℝ, s ∈ Ioc 0 t → f s-g s ≤ δ) :
    expConv ν x f t-expConv ν y g t ≤ e+δ := by
  let f' : ℝ → ℝ := fun s ↦ g s+min (f s-g s) δ
  have hae : ∀ᵐ s : ℝ, s ∈ uIoc 0 t → f s=f' s := by
    filter_upwards [hfg] with s hs hst
    rw [uIoc_of_le ht] at hst
    dsimp only [f']
    rw [min_eq_left (hs hst)]
    ring
  have hf' : IntervalIntegrable f' volume 0 t :=
    hf.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
  have hbound := expConv_upper_error hν ht he hδ hf' hg hxy (by
    intro s _
    dsimp only [f']
    linarith [min_le_right (f s-g s) δ])
  have heq : expConv ν x f t=expConv ν x f' t := by
    rw [expConv_eq,expConv_eq]
    congr 2
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with s hs hst
    rw [hs hst]
  rwa [← heq] at hbound

/-- A native selected content supplies its entire half-open focus pulse. -/
theorem physical_activity_upper {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) {H t e0 dT bx : ℝ}
    (ref : ℝ → ℝ) (ht : 0 ≤ t) (htH : t ≤ H) (he0 : 0 ≤ e0) (hdT : 0 ≤ dT)
    (hstart : mindActivity (G.state 0) i ≤ e0)
    (hnoise : ∀ s ∈ Icc 0 H, |G.driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (href : IntervalIntegrable ref volume 0 t)
    (htarget : ∀ᵐ s : ℝ, s ∈ Ioc 0 t → G.target i s-ref s ≤ dT) :
    mindActivity (G.state t) i ≤ expConv G.data.activity.ν 0 ref t+e0+dT+2*bx := by
  have hξ := G.activity_near_targetConv i hnoise t ⟨ht,htH⟩
  have hf := expConv_upper_error_ae (x := mindActivity (G.state 0) i) (y := 0)
    G.data.activity.ν_pos ht he0 hdT (G.target_integrable i ht) href
    (by simpa using hstart) htarget
  change |mindActivity (G.state t) i-expConv G.data.activity.ν
    (mindActivity (G.state 0) i) (G.target i) t| ≤ _ at hξ
  linarith [(abs_le.mp hξ).2]

/-- A native selected content supplies its entire half-open focus pulse. -/
theorem native_pulse_on_selected {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ t s : ℝ}
    (S : NativeSchedule g f H ρ) {k : ℕ} {i : Fin N}
    (he : (S.search k).event=some (s,i)) (ht : t ∈ Ico s (s+ρ)) :
    nativeFocusPulse S t i=1 := by
  simp only [nativeFocusPulse]
  exact ite_eq_left ⟨k,s,he,ht.1,ht.2⟩

/-- Before the first native selection of a content, its pulse is zero.
The upper endpoint is deliberately open. -/
theorem native_pulse_before_first {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ t s : ℝ}
    (S : NativeSchedule g f H ρ) {k : ℕ} {i : Fin N}
    (he : (S.search k).event=some (s,i))
    (hfirst : ∀ j < k, ∀ u, (S.search j).event ≠ some (u,i)) (ht : t < s) :
    nativeFocusPulse S t i=0 := by
  simp only [nativeFocusPulse]
  apply ite_eq_right
  rintro ⟨j,u,hj,hut,_⟩
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact hfirst j hlt u hj
  · subst j
    have heq' := Option.some.inj (hj.symm.trans he)
    have hu : u=s := congrArg Prod.fst heq'
    linarith
  · have hsep := native_event_separated S hgt he hj
    linarith [S.positive_pause]

/-- If a content is never selected, no attention pulse for it is invented. -/
theorem native_pulse_of_no_selection {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule g f H ρ) (i : Fin N)
    (hn : ∀ j u, (S.search j).event ≠ some (u,i)) (t : ℝ) : nativeFocusPulse S t i=0 := by
  simp only [nativeFocusPulse]
  apply ite_eq_right
  rintro ⟨j,u,hj,_,_⟩
  exact hn j u hj

end
end MindFormal
