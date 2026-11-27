import MindFormal.Example.A641Practice.PreparationCorridor
import MindFormal.Run.A641Practice.NativeBoundary

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable
namespace Corridor
variable {G : PhysicalGlobalData 6 2 Unit Unit} {ε noise : ℝ} {prep probe changed : Bool}
  (C : Corridor G ε noise prep probe changed)
include C

theorem action_guard (t : ℝ) (i : Fin 6) :
    G.reads.guards false (G.realPath t) i=
      if i=0 ∨ i=1 ∨ i=3 then G.reads.scores false (G.realPath t) i-1/4 else -1 := by
  rw [C.reads]
  fin_cases i <;> norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,scaledPresence,pageDrive,RationalMind.toInstance,Preparation.data,
    PhysicalNativeReads.guards,PhysicalNativeReads.scores]

theorem released : (G.native horizon false).release 1=1 := by
  have he := initial_events G prep C.initial C.reads horizon false
  have hr := (G.native horizon false).next_release 0 0 (favored prep) he
  simpa [C.pause] using hr

theorem diagnostic_bounds (hchanged : changed=true) (hsame : prep=probe)
    {t : ℝ} (ht : t∈Icc (1:ℝ) (3/2)) (i : Fin 6) (hi : i=2 ∨ i=3) :
    referenceActivity 10 (45/100) (mindActivity (G.state 1) i) (t-1)-4*ε ≤
      mindActivity (G.state t) i ∧ mindActivity (G.state t) i ≤
      referenceActivity 10 (47/100) (mindActivity (G.state 1) i) (t-1)+4*ε := by
  have hb := G.activity_from_bounds i (a:=1) (by norm_num) ht.1
    (by norm_num : (0:ℝ)≤45/100) (by norm_num : (0:ℝ)≤47/100) (by norm_num)
    (by linarith [C.positive] : 0 ≤ 2*ε)
    (fun r hr ↦ let h:=C.diagnostic_target hchanged hsame ⟨hr.1.le,hr.2.trans ht.2⟩ i hi
      ;⟨h.1.le,h.2.le⟩)
    (fun r hr ↦ C.driver_increment ⟨by norm_num,by norm_num⟩ ⟨by linarith [hr.1],hr.2.trans ht.2⟩ i)
  simpa only [C.nu,show 2*(2*ε)=4*ε by ring] using hb

theorem answer_qualifies (hchanged : changed=true) (hsame : prep=probe) :
    0 ≤ G.reads.guards false (G.realPath (11/10)) 3 := by
  have hl := (C.diagnostic_bounds hchanged hsame (t:=11/10) (by norm_num) 3 (Or.inr rfl)).1
  have hs := (abs_le.mp (C.diagnostic_score (t:=11/10) (by norm_num) false 3 (Or.inr rfl))).1
  have hn : 0 ≤ mindActivity (G.state 1) 3 := (G.realPath 1).property.1 3
  have he : Real.exp (-1) < 2/5 := by
    rw [Real.exp_neg]
    have hh : (5/2:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    simpa using (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ)<5/2)).mpr hh
  norm_num [referenceActivity] at hl
  have hp := mul_nonneg hn (Real.exp_pos (-1)).le
  rw [C.action_guard]
  norm_num
  nlinarith [C.small]

theorem answer_event (hchanged : changed=true) (hsame : prep=probe) :
    ∃ t∈Icc (1:ℝ) (11/10),((G.native horizon false).search 1).event=some (t,3) := by
  apply native_first_certificate ((G.native horizon false).search 1) 3
    (L:=1) (U:=11/10) (by rw [C.released];norm_num) (by norm_num [horizon])
  · intro t ht hlt _
    rw [C.released] at ht
    linarith
  · exact C.answer_qualifies hchanged hsame
  · intro t ht j hj hq
    rw [C.action_guard] at hq
    fin_cases j
    · norm_num at hq
      have hh := C.preparer_below ⟨ht.1,by linarith [ht.2]⟩ 0 (Or.inl rfl)
      linarith
    · norm_num at hq
      have hh := C.preparer_below ⟨ht.1,by linarith [ht.2]⟩ 1 (Or.inr rfl)
      linarith
    · norm_num at hq
    · exact False.elim (hj rfl)
    · norm_num at hq
    · norm_num at hq

theorem answer_start : G.reads.guards false (G.realPath 1) 3 < 0 := by
  have hx := C.before_onset 3 (Or.inr rfl)
  have hs := (abs_le.mp (C.diagnostic_score (t:=1) (by norm_num) false 3 (Or.inr rfl))).2
  rw [C.action_guard]
  norm_num
  linarith [C.small]

/-- The answer is scored at its actual first qualification; the calibrated
cue and interpretation are both above .21 at that very native event. -/
theorem answered (hchanged : changed=true) (hsame : prep=probe) :
    ∃ t∈Icc (1:ℝ) (11/10),((G.native horizon false).search 1).event=some (t,3) ∧
      (21/100:ℝ) ≤ mindActivity (G.state t) 2 ∧
      (21/100:ℝ) ≤ mindActivity (G.state t) 3 := by
  obtain ⟨t,ht,he⟩ := C.answer_event hchanged hsame
  have hz := native_guard_zero ((G.native horizon false).search 1) 3 he (by
    rw [C.released];exact C.answer_start)
  rw [C.action_guard] at hz
  norm_num at hz
  have hst : t∈Icc (0:ℝ) (3/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hs := abs_le.mp (C.diagnostic_score hst false 3 (Or.inr rfl))
  have hb2 := (C.diagnostic_bounds hchanged hsame ⟨ht.1,by linarith [ht.2]⟩ 2 (Or.inl rfl)).1
  have hb3 := (C.diagnostic_bounds hchanged hsame ⟨ht.1,by linarith [ht.2]⟩ 3 (Or.inr rfl)).2
  have hc0 : 0 ≤ mindActivity (G.state 1) 2 := (G.realPath 1).property.1 2
  have hm0 := C.before_onset 3 (Or.inr rfl)
  have he0 := (Real.exp_pos (-10*(t-1))).le
  have he1 : Real.exp (-10*(t-1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have hp0 := mul_nonneg hc0 he0
  have hp1 := mul_le_mul_of_nonneg_right hm0 he0
  have hp2 := mul_le_mul_of_nonneg_left he1 (by linarith [C.positive] : 0 ≤ 4*ε)
  dsimp only [referenceActivity] at hb2 hb3
  refine ⟨t,ht,he,?_,?_⟩ <;> nlinarith [C.small,hs.1,hs.2]

theorem no_interpretation (hmissing : changed=false ∨ prep≠probe) :
    ∀ t∈Icc (0:ℝ) (3/2),mindActivity (G.state t) 3 < 21/100 := by
  intro t ht
  have hx := C.zero_activity ht 3 (fun r hr ↦ by
    rw [(C.diagnostic r ⟨hr.1.le,hr.2.trans ht.2⟩).2.2.2]
    rcases hmissing with h | h <;> simp [h])
  have hinit : mindActivity (Preparation.initial prep).val 3=0 := rfl
  rw [C.initial,hinit,zero_mul,zero_add] at hx
  linarith [C.small]

end Corridor
end
end MindFormal.A641Practice.Preparation
