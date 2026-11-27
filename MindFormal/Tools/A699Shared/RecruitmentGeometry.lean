import MindFormal.Tools.A699Shared.FirstContact
import MindFormal.Tools.A699Shared.CenteredWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem sum_constant_convolutions {ν rise need duration : ℝ} (hν : 0 < ν)
    (ht : 0 ≤ duration) (hneed : 0 ≤ need) (hrise : need ≤ rise)
    (start : I → ℝ) {m : ℕ} (hm : m ≤ Fintype.card I)
    (hs : (m : ℝ) * need ≤ ∑ i, start i) :
    (m : ℝ) * need ≤ ∑ i, expConv ν (start i) (fun _ ↦ rise) duration := by
  have he0 := (Real.exp_pos (-ν * duration)).le
  have he1 : Real.exp (-ν * duration) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hn : (m : ℝ) * need ≤ (Fintype.card I : ℝ) * rise := by
    have hmn : (m : ℝ) ≤ Fintype.card I := by exact_mod_cast hm
    exact mul_le_mul hmn hrise hneed (Nat.cast_nonneg _)
  simp_rw [A640SharedReports.expConv_constant hν]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hs he0,
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr he1)]

/-- SF13's first-exit bootstrap on an actual reflected finite family.
The lower target certificate is needed only while total activity is in
the safe region. A quorum at entry and the fresh increment cap prove
that the region cannot be left and give every lower convolution. -/
theorem recruitment_protected {H ν rise need d safe : ℝ}
    (hH : 0 ≤ H) (hν : 0 < ν) (hneed : 0 ≤ need) (hd : 0 ≤ d)
    (hrise : need ≤ rise) (x w : I → C(HorizonTime H, ℝ)) (T : I → ℝ → ℝ)
    (hx : ∀ i, ScalarDynamics hH (x i) (w i)
      (fun s ↦ ν * (T i s - (x i).IccExtend hH s)))
    (c e : HorizonTime H) {m : ℕ} (hm : m ≤ Fintype.card I)
    (hentry : (m : ℝ) * need ≤ ∑ i, x i c)
    (hgap : safe < (m : ℝ) * need - Fintype.card I * d)
    (hT : ∀ s ∈ Icc c e, safe ≤ ∑ i, x i s → ∀ i, rise ≤ T i s)
    (hw : ∀ i s, s ∈ Icc c e → |w i s - w i c| ≤ d / 2) :
    (∀ t ∈ Icc c e, safe < ∑ i, x i t) ∧
    ∀ i t, t ∈ Icc c e → expConv ν (x i c) (fun _ ↦ rise) ((t : ℝ) - c) - d ≤ x i t := by
  have hsafe0 : safe < ∑ i, x i c := by
    have hn : 0 ≤ (Fintype.card I : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
    linarith
  have hlower (t : HorizonTime H) (ht : t ∈ Icc c e)
      (hpre : ∀ s ∈ Icc c t, safe ≤ ∑ i, x i s) (i : I) :
      expConv ν (x i c) (fun _ ↦ rise) ((t : ℝ) - c) - d ≤ x i t := by
    have he := centered_window_lower hH hν (x i) (w i)
      (fun s ↦ ν * (T i s - (x i).IccExtend hH s)) (T i) (hx i)
      (fun s ↦ by simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val])
      (by positivity : 0 ≤ d / 2) (hneed.trans hrise) c t ht.1
      (fun s hs ↦ hT s ⟨hs.1, hs.2.trans ht.2⟩ (hpre s hs) i)
      (fun s hs ↦ hw i s ⟨hs.1, hs.2.trans ht.2⟩)
    simpa only [show 2 * (d / 2) = d by ring] using he
  have hsum (t : HorizonTime H) (ht : t ∈ Icc c e)
      (hpre : ∀ s ∈ Icc c t, safe ≤ ∑ i, x i s) :
      (m : ℝ) * need - Fintype.card I * d ≤ ∑ i, x i t := by
    have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hlower t ht hpre i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hl
    have hs := sum_constant_convolutions hν (sub_nonneg.mpr ht.1) hneed hrise
      (fun i ↦ x i c) hm hentry
    linarith
  have hsafe : ∀ t ∈ Icc c e, safe < ∑ i, x i t := by
    intro t ht
    by_contra! hn
    let y : C(HorizonTime H, ℝ) := -(∑ i, x i)
    have hy (s : HorizonTime H) : y s = -(∑ i, x i s) := by simp [y]
    obtain ⟨r, hr, he, hp⟩ := scalar_first_contact hH y c t ht.1
      (a := -safe) (by rw [hy]; linarith) (by rw [hy]; linarith)
    have hpre : ∀ s ∈ Icc c r, safe ≤ ∑ i, x i s := by
      intro s hs
      have hh := hp s hs
      rw [hy] at hh
      linarith
    have hs := hsum r ⟨hr.1, hr.2.trans ht.2⟩ hpre
    rw [hy] at he
    linarith
  exact ⟨hsafe, fun i t ht ↦ hlower t ht
    (fun s hs ↦ (hsafe s ⟨hs.1, hs.2.trans ht.2⟩).le) i⟩

end
end MindFormal.A699Shared
