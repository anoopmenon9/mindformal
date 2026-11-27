import MindFormal.Chapters.CountableScopeRepair.Definitions
import MindFormal.Chapters.Ch12.FeeCalibration
import MindFormal.Example.LeadConfidence.Clock
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.CountableScopeRepair
noncomputable section
open LeadConfidence Set MeasureTheory Judgment
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

/-- The decision-prefix event and the eventual report record are restrictions
of the same global native history. The reporting deadline may exceed H. -/
theorem native_record_extension (E : NativeHistory Ω N n T Λ J) (ω : Ω)
    {H R : ℝ≥0} (hHR : H ≤ R) {t : ℝ} {w : Fin N}
    (event : (((E.supportHistory ω).native H false).search 0).event=some (t,w)) :
    E.supportRecord R false 0 ω=(t,Sum.inl w) := by
  apply (E.support_record_event_iff R false 0 ω t w).mpr
  have ht := (((E.supportHistory ω).native H false).search 0).attained t w event
  rw [physicalGlobal_native_event,physicalGlobal_event_eq,
    global_event_of_native (E.supportHistory ω) H false 0 _ event]
  simp [censorNativeEvent,ht.2.1.trans (show (H:ℝ) ≤ R from hHR)]

theorem first_answer_index_zero (E : NativeHistory Ω N n T Λ J) (ω : Ω)
    (R : ℝ≥0) (fav riv : Fin N) {t : ℝ} {w : Fin N}
    (record : E.supportRecord R false 0 ω=(t,Sum.inl w))
    (pair : w ∈ ({fav,riv}:Set (Fin N))) :
    firstNumberIndex ((E.supportHistory ω).native R false) {fav,riv} 0=0 := by
  classical
  have event := (E.support_record_event_iff R false 0 ω t w).mp record
  have ht := (((E.supportHistory ω).native R false).search 0).attained t w event
  rw [((E.supportHistory ω).native R false).initial_release] at ht
  unfold firstNumberIndex
  apply Nat.le_zero.mp
  apply Nat.find_min'
  simpa only [numberOrDeferred,event] using And.intro ht.1 pair

/-- The source's declared rating bridge pays the later native act, its
delay and scale error. Lead-error propagation and completed-bin inclusion
are conclusions, including the original selected-answer record. -/
theorem native_report_completion (E : NativeHistory Ω N n T Λ J) (ω : Ω)
    {H R : ℝ≥0} (hHR : H ≤ R) (fav riv : Fin N) (slot : Ω → ℕ)
    (ell : Fin N → ℝ) (band : Set (Fin N)) (I : Set ℝ) (F : ℝ → ℝ)
    {L e drep delay : ℝ} (LF : ℝ≥0) (hL : 0 ≤ L)
    (lip : LipschitzOnWith LF F (Ici 0))
    (bin : Icc (F L-(2*LF*e+drep)) (F L+(2*LF*e+drep)) ⊆ I)
    {t : ℝ} {w : Fin N}
    (event : (((E.supportHistory ω).native H false).search 0).event=some (t,w))
    (pair : w ∈ ({fav,riv}:Set (Fin N)))
    (lead : |(|mindActivity ((E.supportHistory ω).state t) fav-
      mindActivity ((E.supportHistory ω).state t) riv|)-L| ≤ 2*e)
    (bridge : ∃ tr k, E.supportRecord R false (slot ω) ω=(tr,Sum.inl k) ∧ k ∈ band ∧
      t ≤ tr ∧ tr ≤ t+delay ∧
      |ell k-F (|mindActivity ((E.supportHistory ω).state t) fav-
        mindActivity ((E.supportHistory ω).state t) riv|)| ≤ drep) :
    feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ω ∧
      feeRating E R slot ell ω ∈ I ∧
      |feeRating E R slot ell ω-F L| ≤ 2*LF*e+drep ∧
      feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) ω=(t,Sum.inl w) := by
  have record := native_record_extension E ω hHR event
  have index := first_answer_index_zero E ω R fav riv record pair
  have answer : feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) ω=(t,Sum.inl w) := by
    simpa only [feeAnswerRecord,index] using record
  obtain ⟨tr,k,hr,hk,htr,hdelay,herr⟩ := bridge
  have htrR : tr ≤ R := by simpa only [hr] using E.support_record_time_le R false (slot ω) ω
  have hta := (((E.supportHistory ω).native H false).search 0).attained t w event
  rw [((E.supportHistory ω).native H false).initial_release] at hta
  have hQ : feeRating E R slot ell ω=ell k := by simp only [feeRating,hr,Sum.elim_inl]
  have hf := lip.norm_sub_le (show |mindActivity ((E.supportHistory ω).state t) fav-
    mindActivity ((E.supportHistory ω).state t) riv| ∈ Ici 0 from (show 0 ≤ |mindActivity ((E.supportHistory ω).state t) fav-
      mindActivity ((E.supportHistory ω).state t) riv| from abs_nonneg _)) hL
  simp only [Real.norm_eq_abs] at hf
  have herror : |feeRating E R slot ell ω-F L| ≤ 2*LF*e+drep := by
    rw [hQ]
    have ha := (abs_sub_le (ell k) (F (|mindActivity ((E.supportHistory ω).state t) fav-
      mindActivity ((E.supportHistory ω).state t) riv|)) (F L)).trans
        (add_le_add herr (hf.trans (mul_le_mul_of_nonneg_left lead LF.coe_nonneg)))
    nlinarith
  refine ⟨⟨t,tr,w,k,answer,pair,hr,hk,hta.1,htr,htrR,hdelay⟩,?_,herror,answer⟩
  apply bin
  have hh := abs_le.mp herror
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

end
end MindFormal.CountableScopeRepair
