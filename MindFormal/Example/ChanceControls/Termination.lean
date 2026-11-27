import MindFormal.Example.ChanceControls.NativeClock
set_option linter.style.header false

/-! No unaccounted response follows the four hundredth query. The same
physical continuation includes the selected final payment and its inputs. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal

theorem after_response_off (p : Plan) {t : ℝ} (ht : queryStart 399 + 1 < t) (i : Fin 2) :
    displayed p t (command i) = 0 := by
  apply outside_query_response p
  intro j hj
  have h := query_mono (j := j) (k := 399) (by have := j.isLt; omega)
  linarith [hj.2]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω
local notation "S" => PhysicalGlobalData.native R horizon false

theorem after_quiet_score (hω : GoodRun G hG z p ω) {t : ℝ}
    (ht : t ∈ Icc (queryStart 399 + 10) (horizon : ℝ)) (i : Fin 2) :
    (R).reads.scores false ((R).realPath t) (command i) < 1/20 := by
  let a := queryStart 399+1
  have haH := trial_horizon 399 ⟨by dsimp [queryStart]; linarith, le_rfl⟩
  have htH : t ∈ Icc (0 : ℝ) horizon := ⟨by linarith [haH.1, ht.1], ht.2⟩
  have hx := decay_nine (R) (command i) (nu_eq G hG z p ω) haH.1 (by linarith [ht.1])
    (by norm_num [allowance] : 0 ≤ 2*allowance) (by norm_num [allowance])
    ((le_abs_self _).trans ((box_arrays (hω.2 a haH).1).2.1 _))
    (fun s hs ↦ quiet_response G hG z p ω hω
      ⟨haH.1.trans hs.1.le, hs.2.trans htH.2⟩ i (after_response_off p hs.1 i))
    (fun s hs ↦ noise_increment G hG z p ω hω haH
      ⟨haH.1.trans hs.1, hs.2.trans htH.2⟩ _)
  have hr := (abs_le.mp (read_error G hG z p ω hω htH (command i))).2
  linarith

theorem native_terminated (hω : GoodRun G hG z p ω) :
    ((S).search 400).event = none := by
  obtain ⟨_,_,t,ht,i,he⟩ := native_clock G hG z p ω hω 399
  have hpause : (R).pause false = 10 := by
    change mind.pause false = 10
    norm_num [mind, data, RationalMind.toInstance]
  have hr : (S).release 400 = t+10 := by
    exact ((S).next_release 399 t (command i) he).trans (by rw [hpause])
  cases hf : ((S).search 400).event with
  | none => rfl
  | some v =>
    obtain ⟨hv0,hvH,hv⟩ := ((S).search 400).attained v.1 v.2 hf
    rw [hr] at hv0
    change 0 ≤ if mind.reads.outputs v.2 then
      (R).reads.scores false ((R).realPath v.1) v.2-mind.reads.actionBar else -1 at hv
    by_cases hm : mind.reads.outputs v.2 = true
    · rw [ite_eq_left hm, action_bar] at hv
      obtain ⟨k,hk⟩ := (outputs_iff v.2).mp hm
      rw [← hk] at hv
      have hquiet := after_quiet_score G hG z p ω hω ⟨by linarith [ht.1], hvH⟩ k
      linarith
    · rw [ite_eq_right hm] at hv
      norm_num at hv

end
end MindFormal.ChanceControls.Native
