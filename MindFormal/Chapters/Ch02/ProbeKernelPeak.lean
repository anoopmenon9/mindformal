import MindFormal.Chapters.Ch02.ProbeTraceKernel
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal

theorem positive_mul_neg_iff {p x : ℝ} (hp : 0 < p) : p*x < 0 ↔ x < 0 := by
  constructor <;> intro h <;> nlinarith
noncomputable section
open Set MeasureTheory Filter Topology

def probePeak (ν lam d : ℝ) : ℝ :=
  if ν=lam then d/(1-Real.exp (-ν*d))
  else Real.log ((Real.exp (ν*d)-1)/(Real.exp (lam*d)-1))/(ν-lam)

/-- A difference of two exponentials changes sign exactly at the
displayed logarithm, for either ordering of their rates. -/
theorem exponential_difference_pos_iff {a b δ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : δ ≠ 0) :
    0 < (a-b*Real.exp (δ*t))/δ ↔ t < Real.log (a/b)/δ := by
  have hratio : 0 < a/b := div_pos ha hb
  have hexp : Real.exp (Real.log (a/b))=a/b := Real.exp_log hratio
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · rw [div_pos_iff]
    simp only [hneg,not_lt_of_ge hneg.le,and_false,and_true,false_or]
    rw [lt_div_iff_of_neg hneg,sub_neg,mul_comm b,← div_lt_iff₀ hb]
    rw [← hexp,Real.exp_lt_exp,mul_comm t δ]
    simp only [Real.log_exp]
  · rw [div_pos_iff]
    simp only [hpos,not_lt_of_ge hpos.le,and_false,and_true,or_false]
    rw [lt_div_iff₀ hpos,sub_pos,mul_comm b,← lt_div_iff₀ hb]
    rw [← hexp,Real.exp_lt_exp,mul_comm t δ]
    simp only [Real.log_exp]

theorem exponential_difference_neg_iff {a b δ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : δ ≠ 0) :
    (a-b*Real.exp (δ*t))/δ < 0 ↔ Real.log (a/b)/δ < t := by
  have hratio : 0 < a/b := div_pos ha hb
  have hexp : Real.exp (Real.log (a/b))=a/b := Real.exp_log hratio
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · rw [div_neg_iff]
    simp only [hneg,not_lt_of_ge hneg.le,and_false,and_true,or_false]
    rw [div_lt_iff_of_neg hneg,sub_pos,mul_comm b,← lt_div_iff₀ hb]
    rw [← hexp,Real.exp_lt_exp,mul_comm t δ]
    simp only [Real.log_exp]
  · rw [div_neg_iff]
    simp only [hpos,not_lt_of_ge hpos.le,and_false,and_true,false_or]
    rw [div_lt_iff₀ hpos,sub_neg,mul_comm b,← div_lt_iff₀ hb]
    rw [← hexp,Real.exp_lt_exp,mul_comm t δ]
    simp only [Real.log_exp]

theorem probeStepRaw_deriv_ne {ν lam t : ℝ} (hne : ν ≠ lam) :
    HasDerivAt (probeStepRaw ν lam)
      (ν*lam*(Real.exp (-lam*t)-Real.exp (-ν*t))/(ν-lam)) t := by
  convert probeStepRaw_solves ν lam t using 1
  simp only [probeStepRaw,ite_eq_right hne]
  field_simp
  ring

theorem probeStepRaw_deriv_eq (ν t : ℝ) :
    HasDerivAt (probeStepRaw ν ν) (ν^2*t*Real.exp (-ν*t)) t := by
  convert probeStepRaw_solves ν ν t using 1
  simp only [probeStepRaw,↓reduceIte]
  ring

theorem probeStepRaw_deriv_pos {ν lam t : ℝ}
    (hν : 0 < ν) (hlam : 0 < lam) (ht : 0 < t) :
    0 < deriv (probeStepRaw ν lam) t := by
  by_cases he : ν=lam
  · subst lam
    rw [(probeStepRaw_deriv_eq ν t).deriv]
    positivity
  · rw [(probeStepRaw_deriv_ne he).deriv]
    rcases lt_or_gt_of_ne he with hlt | hgt
    · apply div_pos_of_neg_of_neg
      · apply mul_neg_of_pos_of_neg (mul_pos hν hlam)
        exact sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith))
      · linarith
    · exact div_pos (mul_pos (mul_pos hν hlam)
        (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))) (sub_pos.mpr hgt)

theorem probeKernel_tail_deriv_ne {ν lam d t : ℝ} (hne : ν ≠ lam)
    (hd : 0 < d) (ht : d < t) :
    HasDerivAt (fun u ↦ probeKernel ν lam u d)
      (ν*lam*Real.exp (-ν*t)*
        ((Real.exp (ν*d)-1)-(Real.exp (lam*d)-1)*Real.exp ((ν-lam)*t))/(ν-lam)) t := by
  have h1 := probeStep_hasDerivAt_pos (ν := ν) (lam := lam) (hd.trans ht)
  have h2 := (probeStep_hasDerivAt_pos (ν := ν) (lam := lam) (sub_pos.mpr ht)).comp t
    ((hasDerivAt_id t).sub_const d)
  convert h1.sub h2 using 1
  · rfl
  · simp only [probeStepRaw,ite_eq_right hne,mul_one]
    have he1 : Real.exp (-lam*(t-d))=Real.exp (-lam*t)*Real.exp (lam*d) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-ν*(t-d))=Real.exp (-ν*t)*Real.exp (ν*d) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-lam*t)=Real.exp (-ν*t)*Real.exp ((ν-lam)*t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1,he2,he3]
    field_simp
    ring

theorem probePeak_gt_duration_ne {ν lam d : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hd : 0 < d) (hne : ν ≠ lam) : d < probePeak ν lam d := by
  have ha : 0 < Real.exp (ν*d)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν hd))
  have hb : 0 < Real.exp (lam*d)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hlam hd))
  rw [probePeak,ite_eq_right hne]
  apply (exponential_difference_pos_iff ha hb (sub_ne_zero.mpr hne)).mp
  have hexp : Real.exp (ν*d)=Real.exp (lam*d)*Real.exp ((ν-lam)*d) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have halg : Real.exp (lam*d)*Real.exp ((ν-lam)*d)-1-
      (Real.exp (lam*d)-1)*Real.exp ((ν-lam)*d)=Real.exp ((ν-lam)*d)-1 := by ring
  rw [halg]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hd)))
      (sub_neg.mpr hlt)
  · exact div_pos
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hgt) hd)))
      (sub_pos.mpr hgt)

theorem probeKernel_tail_deriv_pos_iff_ne {ν lam d t : ℝ}
    (hν : 0 < ν) (hlam : 0 < lam) (hd : 0 < d) (hne : ν ≠ lam) (ht : d < t) :
    0 < deriv (fun u ↦ probeKernel ν lam u d) t ↔ t < probePeak ν lam d := by
  rw [(probeKernel_tail_deriv_ne hne hd ht).deriv]
  have ha := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν hd))
  have hb := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hlam hd))
  rw [show ν*lam*Real.exp (-ν*t)*
      ((Real.exp (ν*d)-1)-(Real.exp (lam*d)-1)*Real.exp ((ν-lam)*t))/(ν-lam)=
      (ν*lam*Real.exp (-ν*t))*
        (((Real.exp (ν*d)-1)-(Real.exp (lam*d)-1)*Real.exp ((ν-lam)*t))/(ν-lam)) by ring]
  rw [mul_pos_iff_of_pos_left (by positivity)]
  simpa only [probePeak,ite_eq_right hne] using
    exponential_difference_pos_iff ha hb (sub_ne_zero.mpr hne)

theorem probeKernel_tail_deriv_neg_iff_ne {ν lam d t : ℝ}
    (hν : 0 < ν) (hlam : 0 < lam) (hd : 0 < d) (hne : ν ≠ lam) (ht : d < t) :
    deriv (fun u ↦ probeKernel ν lam u d) t < 0 ↔ probePeak ν lam d < t := by
  rw [(probeKernel_tail_deriv_ne hne hd ht).deriv]
  have ha := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν hd))
  have hb := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hlam hd))
  rw [show ν*lam*Real.exp (-ν*t)*
      ((Real.exp (ν*d)-1)-(Real.exp (lam*d)-1)*Real.exp ((ν-lam)*t))/(ν-lam)=
      (ν*lam*Real.exp (-ν*t))*
        (((Real.exp (ν*d)-1)-(Real.exp (lam*d)-1)*Real.exp ((ν-lam)*t))/(ν-lam)) by ring]
  rw [positive_mul_neg_iff (by positivity)]
  simpa only [probePeak,ite_eq_right hne] using
    exponential_difference_neg_iff ha hb (sub_ne_zero.mpr hne)

/-- The equal-rate tail retains the polynomial factor in the continuous
limit; it has the same single sign change. -/
theorem probeKernel_tail_deriv_eq {ν d t : ℝ} (hd : 0 < d) (ht : d < t) :
    HasDerivAt (fun u ↦ probeKernel ν ν u d)
      (ν^2*Real.exp (-ν*t)*(d*Real.exp (ν*d)-(Real.exp (ν*d)-1)*t)) t := by
  have h1 := probeStep_hasDerivAt_pos (ν := ν) (lam := ν) (hd.trans ht)
  have h2 := (probeStep_hasDerivAt_pos (ν := ν) (lam := ν) (sub_pos.mpr ht)).comp t
    ((hasDerivAt_id t).sub_const d)
  convert h1.sub h2 using 1
  · rfl
  · simp only [probeStepRaw,↓reduceIte,mul_one]
    have he : Real.exp (-ν*(t-d))=Real.exp (-ν*t)*Real.exp (ν*d) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]
    ring

theorem probePeak_eq_identity {ν d : ℝ} (hν : 0 < ν) (hd : 0 < d) :
    (Real.exp (ν*d)-1)*probePeak ν ν d=d*Real.exp (ν*d) := by
  have he : Real.exp (ν*d) ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr (mul_pos hν hd))
  simp only [probePeak,↓reduceIte,neg_mul,Real.exp_neg]
  field_simp

theorem probePeak_gt_duration {ν lam d : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hd : 0 < d) : d < probePeak ν lam d := by
  by_cases he : ν=lam
  · subst lam
    have hden : 0 < 1-Real.exp (-ν*d) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    simp only [probePeak,↓reduceIte]
    apply (lt_div_iff₀ hden).mpr
    nlinarith [mul_pos hd (Real.exp_pos (-ν*d))]
  · exact probePeak_gt_duration_ne hν hlam hd he

theorem probeKernel_tail_deriv_pos_iff {ν lam d t : ℝ}
    (hν : 0 < ν) (hlam : 0 < lam) (hd : 0 < d) (ht : d < t) :
    0 < deriv (fun u ↦ probeKernel ν lam u d) t ↔ t < probePeak ν lam d := by
  by_cases he : ν=lam
  · subst lam
    rw [(probeKernel_tail_deriv_eq hd ht).deriv,mul_pos_iff_of_pos_left (by positivity)]
    have ha := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν hd))
    rw [← probePeak_eq_identity hν hd,← mul_sub,mul_pos_iff_of_pos_left ha,sub_pos]
  · exact probeKernel_tail_deriv_pos_iff_ne hν hlam hd he ht

theorem probeKernel_tail_deriv_neg_iff {ν lam d t : ℝ}
    (hν : 0 < ν) (hlam : 0 < lam) (hd : 0 < d) (ht : d < t) :
    deriv (fun u ↦ probeKernel ν lam u d) t < 0 ↔ probePeak ν lam d < t := by
  by_cases he : ν=lam
  · subst lam
    rw [(probeKernel_tail_deriv_eq hd ht).deriv,positive_mul_neg_iff (by positivity)]
    have ha := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hν hd))
    rw [← probePeak_eq_identity hν hd,← mul_sub,positive_mul_neg_iff ha,sub_neg]
  · exact probeKernel_tail_deriv_neg_iff_ne hν hlam hd he ht

/-- (17.3): the causal rectangle trace has exactly one peak. Both
strict monotonicity statements include their endpoints, including the
point where the rectangle ends, without presupposing differentiability
of a hard-switched input at that point. -/
theorem probeKernel_single_maximum {ν lam d : ℝ}
    (hν : 0 < ν) (hlam : 0 < lam) (hd : 0 < d) :
    d < probePeak ν lam d ∧
    StrictMonoOn (fun t ↦ probeKernel ν lam t d) (Icc 0 (probePeak ν lam d)) ∧
    StrictAntiOn (fun t ↦ probeKernel ν lam t d) (Ici (probePeak ν lam d)) := by
  have hp := probePeak_gt_duration hν hlam hd
  have hfirst : StrictMonoOn (fun t ↦ probeKernel ν lam t d) (Icc 0 d) := by
    have hm : StrictMonoOn (probeStepRaw ν lam) (Icc 0 d) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (probeStepRaw_continuous ν lam).continuousOn
        (by intro t ht; rw [interior_Icc] at ht; exact probeStepRaw_deriv_pos hν hlam ht.1)
    intro x hx y hy hxy
    change probeKernel ν lam x d < probeKernel ν lam y d
    rw [probeKernel_before_end hx.1 hx.2,probeKernel_before_end hy.1 hy.2]
    exact hm hx hy hxy
  have hsecond : StrictMonoOn (fun t ↦ probeKernel ν lam t d) (Icc d (probePeak ν lam d)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (probeKernel_continuous ν lam d).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    exact (probeKernel_tail_deriv_pos_iff hν hlam hd ht.1).mpr ht.2
  refine ⟨hp,?_,?_⟩
  · intro x hx y hy hxy
    by_cases hyD : y ≤ d
    · exact hfirst ⟨hx.1,hxy.le.trans hyD⟩ ⟨hy.1,hyD⟩ hxy
    · by_cases hxD : d ≤ x
      · exact hsecond ⟨hxD,hx.2⟩ ⟨hxD.trans hxy.le,hy.2⟩ hxy
      · exact (hfirst ⟨hx.1,(not_le.mp hxD).le⟩ ⟨hd.le,le_rfl⟩ (not_le.mp hxD)).trans
          (hsecond ⟨le_rfl,hp.le⟩ ⟨(not_le.mp hyD).le,hy.2⟩ (not_le.mp hyD))
  · apply strictAntiOn_of_deriv_neg (convex_Ici _) (probeKernel_continuous ν lam d).continuousOn
    intro t ht
    rw [interior_Ici] at ht
    exact (probeKernel_tail_deriv_neg_iff hν hlam hd (hp.trans ht)).mpr ht

/-- Every finite lag interval needs only its endpoints and, for its
maximum, the single explicit peak. This is the finite evaluation rule
used to compute r_L and r_H in (17.4). -/
theorem probeKernel_interval_extrema {ν lam d a b t : ℝ}
    (hν : 0 < ν) (hlam : 0 < lam) (hd : 0 < d) (ha : 0 ≤ a) (ht : t ∈ Icc a b) :
    min (probeKernel ν lam a d) (probeKernel ν lam b d) ≤ probeKernel ν lam t d ∧
    probeKernel ν lam t d ≤ max (max (probeKernel ν lam a d) (probeKernel ν lam b d))
      (if probePeak ν lam d ∈ Icc a b then probeKernel ν lam (probePeak ν lam d) d
        else max (probeKernel ν lam a d) (probeKernel ν lam b d)) := by
  obtain ⟨hp,hu,hdn⟩ := probeKernel_single_maximum hν hlam hd
  have hta : 0 ≤ t := ha.trans ht.1
  constructor
  · by_cases htp : t ≤ probePeak ν lam d
    · exact (min_le_left _ _).trans (hu.monotoneOn ⟨ha,ht.1.trans htp⟩ ⟨hta,htp⟩ ht.1)
    · exact (min_le_right _ _).trans
        (hdn.antitoneOn (not_le.mp htp).le ((not_le.mp htp).le.trans ht.2) ht.2)
  · by_cases hab : probePeak ν lam d ∈ Icc a b
    · rw [ite_eq_left hab]
      apply le_trans _ (le_max_right _ _)
      by_cases htp : t ≤ probePeak ν lam d
      · exact hu.monotoneOn ⟨hta,htp⟩ ⟨hd.le.trans hp.le,le_rfl⟩ htp
      · exact hdn.antitoneOn (show probePeak ν lam d ≤ probePeak ν lam d from le_rfl) (not_le.mp htp).le (not_le.mp htp).le
    · rw [ite_eq_right hab,max_self]
      by_cases hbp : b ≤ probePeak ν lam d
      · exact (hu.monotoneOn ⟨hta,ht.2.trans hbp⟩ ⟨hta.trans ht.2,hbp⟩ ht.2).trans
          (le_max_right _ _)
      · have hpa : probePeak ν lam d ≤ a := by
          by_contra h
          exact hab ⟨(not_le.mp h).le,(not_le.mp hbp).le⟩
        exact (hdn.antitoneOn hpa (hpa.trans ht.1) ht.1).trans (le_max_left _ _)

end
end MindFormal
