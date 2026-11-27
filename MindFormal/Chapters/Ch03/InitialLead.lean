import MindFormal.Chapters.Ch03.PhaseContinuation
import MindFormal.Equations.NativeCompletion
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set

/-- Perturbing every rival by e perturbs its maximum by e. The rival
attaining the actual maximum can change with the path. -/
theorem rival_maximum_error {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x y : ι → ℝ) {e : ℝ} (herr : ∀ j ∈ s, |x j-y j| ≤ e) :
    |s.sup' hs x-s.sup' hs y| ≤ e := by
  rw [abs_le]
  constructor
  · have hu : s.sup' hs y ≤ s.sup' hs x+e := Finset.sup'_le hs _ (by
      intro j hj
      have hm := Finset.le_sup' x hj
      linarith [(abs_le.mp (herr j hj)).1])
    linarith
  · have hu : s.sup' hs x ≤ s.sup' hs y+e := Finset.sup'_le hs _ (by
      intro j hj
      have hm := Finset.le_sup' y hj
      linarith [(abs_le.mp (herr j hj)).2])
    linarith

/-- FR4's exact lead error at an attained answer contact. Maximization
is only an observer's read of all rivals, not an instruction to the mind. -/
theorem initial_lead_enclosure {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x target : ι → ℝ) {a b h e c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hmax : s.sup' hs target=b)
    (herr : ∀ j ∈ s, |x j-target j*c| ≤ e)
    (hanswer : |a*c-h| ≤ e) :
    |(h-s.sup' hs x)-h*(1-b/a)| ≤ e*(1+b/a) := by
  have hsup : s.sup' hs (fun j ↦ target j*c)=b*c := by
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' hs target
    apply le_antisymm
    · apply Finset.sup'_le hs _
      intro k hk
      exact mul_le_mul_of_nonneg_right (hmax ▸ Finset.le_sup' target hk) hc
    · have : target j=b := heq.symm.trans hmax
      simpa only [this] using Finset.le_sup' (fun j ↦ target j*c) hj
  have hm := rival_maximum_error s hs x (fun j ↦ target j*c) herr
  rw [hsup] at hm
  have hr : 0 ≤ b/a := div_nonneg hb ha.le
  have hmul := mul_le_mul_of_nonneg_right (abs_le.mp hanswer).1 hr
  have hmul' := mul_le_mul_of_nonneg_right (abs_le.mp hanswer).2 hr
  have hid : a*c*(b/a)=b*c := by field_simp
  rw [sub_mul, hid] at hmul hmul'
  rw [abs_le]
  constructor <;> nlinarith [(abs_le.mp hm).1, (abs_le.mp hm).2]

/-- FR4: a continuous native search with the stated activity read and
rest-start comparison first selects A in the two logarithmic bounds, and
its actual activity there is exactly h. All other output contents are
checked, including rating and motor outputs. -/
theorem initial_native_answer {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H ν h e : ℝ} (S : NativeSearch guard score release H)
    (x : ℝ → Fin N → ℝ) (target : Fin N → ℝ) (outputs : Fin N → Bool)
    (A : Fin N) (hν : 0 < ν) (he : 0 < e) (heh : e < h)
    (hreach : h+e < target A) (hout : outputs A=true)
    (hread : ∀ t ∈ Icc release H, ∀ i,
      0 ≤ guard t i ↔ outputs i=true ∧ h ≤ x t i)
    (hc : Continuous (fun t ↦ x t A))
    (hr : release < passageTime ν (target A) 0 (h-e))
    (hH : passageTime ν (target A) 0 (h+e) ≤ H)
    (herror : ∀ t ∈ Icc release H, ∀ i,
      |x t i-referenceActivity ν (target i) 0 t| ≤ e)
    (hother : ∀ t ∈ Icc release (passageTime ν (target A) 0 (h+e)),
      ∀ j, j ≠ A → outputs j=true → referenceActivity ν (target j) 0 t+e < h) :
    ∃ t ∈ Icc (passageTime ν (target A) 0 (h-e))
        (passageTime ν (target A) 0 (h+e)),
      S.event=some (t,A) ∧ x t A=h := by
  have hminus : 0 < h-e := sub_pos.mpr heh
  have hplus : 0 < h+e := by linarith
  have hminreach : h-e < target A := by linarith
  have hLpos := passageTime_pos hν hminus hminreach
  have hUpos := passageTime_pos hν hplus hreach
  have hLU : passageTime ν (target A) 0 (h-e) ≤
      passageTime ν (target A) 0 (h+e) := by
    apply (qualification_iff hν hminus hminreach).mp
    rw [referenceActivity_at_passage hν hplus hreach]
    linarith
  have hneg (t : ℝ) (hrt : release ≤ t)
      (ht : t < passageTime ν (target A) 0 (h-e)) (i : Fin N) : guard t i < 0 := by
    apply lt_of_not_ge
    intro hi
    have htH : t ≤ H := ht.le.trans (hLU.trans hH)
    have hq := (hread t ⟨hrt, htH⟩ i).mp hi
    have herr := (abs_le.mp (herror t ⟨hrt,htH⟩ i)).2
    by_cases hiA : i=A
    · subst i
      have hb : referenceActivity ν (target A) 0 t < h-e :=
        Logic.arrival_before hν hminus hminreach ht
      linarith [hq.2]
    · have hb := hother t ⟨hrt, ht.le.trans hLU⟩ i hiA hq.1
      linarith [hq.2]
  have hqual : 0 ≤ guard (passageTime ν (target A) 0 (h+e)) A := by
    apply (hread _ ⟨hr.le.trans hLU,hH⟩ A).mpr
    refine ⟨hout, ?_⟩
    have hl := (abs_le.mp (herror _ ⟨hr.le.trans hLU,hH⟩ A)).1
    rw [referenceActivity_at_passage hν hplus hreach] at hl
    linarith
  obtain ⟨t, ht, hevent⟩ := native_first_certificate S A (hr.le.trans hLU) hH hneg hqual (by
    intro t ht j hj hjq
    have hq := (hread t ⟨hr.le.trans ht.1, ht.2.trans hH⟩ j).mp hjq
    have hu := (abs_le.mp (herror t ⟨hr.le.trans ht.1,ht.2.trans hH⟩ j)).2
    have hb := hother t ⟨hr.le.trans ht.1,ht.2⟩ j hj hq.1
    exact False.elim (by linarith [hq.2]))
  have hrt : release ≤ t := hr.le.trans ht.1
  have hbefore (s : ℝ) (hs : release ≤ s) (hst : s < t) : x s A-h < 0 := by
    apply sub_neg.mpr
    apply lt_of_not_ge
    intro hsa
    have hq := (hread s ⟨hs, hst.le.trans (ht.2.trans hH)⟩ A).mpr ⟨hout,hsa⟩
    exact (not_lt_of_ge hq) (S.earliest t A hevent s hs hst A)
  have hstart : x release A-h < 0 := by
    have hg := hneg release le_rfl hr A
    apply sub_neg.mpr
    apply lt_of_not_ge
    intro hxa
    exact (not_lt_of_ge ((hread release ⟨le_rfl,hr.le.trans (hLU.trans hH)⟩ A).mpr
      ⟨hout,hxa⟩)) hg
  have hend := ((hread t ⟨hrt,ht.2.trans hH⟩ A).mp (S.attained t A hevent).2.2).2
  have hcontact := firstContact_eq_zero hrt (hc.sub continuous_const).continuousOn
    hstart (sub_nonneg.mpr hend) hbefore
  exact ⟨t,ht,hevent,sub_eq_zero.mp hcontact⟩

end
end MindFormal
