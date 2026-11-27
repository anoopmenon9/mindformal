import MindFormal.Example.Overlap.Cooldown
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The source's full finite zero-start teaching conclusion, before any
availability experiment. This proves acquisition; no prepared bank is supplied. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

def teachingWork (B : Bank) : List Stage := B.edges.flatMap (edgeStages B)
def workEnd (B : Bank) : ℝ := elapsed (teachingWork B)
def coolStart (B : Bank) : ℝ := workEnd B+L

theorem work_stage_positive (B : Bank) (s : Stage) (hs : s ∈ teachingWork B) : 0 < s.duration :=
  (training_stage_positive B s (List.mem_append_left _ hs)).1

theorem work_end_nonnegative (B : Bank) : 0 ≤ workEnd B :=
  elapsed_nonnegative _ (fun s hs ↦ (work_stage_positive B s hs).le)

theorem training_end_split (B : Bank) : trainEnd B = coolStart B+L := by
  simp [trainEnd,training,coolStart,workEnd,teachingWork,elapsed,primeStage,cooldown]
  ring

theorem final_prime_input (B : Bank) (t : ℝ) (ht : t ∈ Ioc (workEnd B) (coolStart B)) :
    calendarInput (training B) t = singleInput 16 U0 := by
  apply calendar_at_stage (teachingWork B) [cooldown] (primeStage 16)
    (fun s hs ↦ (work_stage_positive B s hs).le) t ht

theorem final_blank_input (B : Bank) (t : ℝ) (ht : t ∈ Ioc (coolStart B) (trainEnd B)) :
    calendarInput (training B) t = 0 := by
  have he : elapsed (teachingWork B++[primeStage 16]) = coolStart B := by
    simp [elapsed,coolStart,workEnd,primeStage]
  have hh := calendar_at_stage (teachingWork B++[primeStage 16]) [] cooldown
    (by
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact (work_stage_positive B s h).le
      · have hs' : s = primeStage 16 := by simpa using h
        rw [hs']
        exact L_pos.le) t (by
          rw [he]
          simpa only [cooldown,training_end_split] using ht)
  funext i
  simpa only [training,teachingWork,List.append_assoc,List.singleton_append,cooldown,Pi.zero_apply]
    using congrFun hh i

/-- The entire finite teaching certificate (16), with the live original
trajectory's all-row and trace estimates. DriverBound is discharged by the
measurable event theorem below; it is not a preparation hypothesis there. -/
theorem teaches_from_blank (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (hx0 : X.state 0 = 0) (B : Bank)
    {T : ℝ} (hξ : DriverBound X T) (htrain : trainEnd B ≤ T)
    (hin : ∀ u ∈ Ioc 0 (trainEnd B), X.input u = calendarInput (training B) u) :
    (∀ t ∈ Icc 0 (trainEnd B), ∀ i j, |mindRelation (X.state t) i j| < K) ∧
      (∀ l, |mindRelation (X.state (trainEnd B)) (receiver l) (sender l)-B.weight l| < gamma/4) ∧
      ∀ i, mindActivity (X.state (trainEnd B)) i < gamma ∧
        mindTrace (X.state (trainEnd B)) i () < gamma := by
  have hrows := training_rows_error X hd hx0 B hξ htrain hin
  have hmargin : 2+trainingError < K := by
    have he := training_error_small
    have hg := gamma_bounds.2.1
    norm_num [K] at *
    linarith
  have hW (t : ℝ) (ht : t ∈ Icc 0 (trainEnd B)) (i j : Fin 18) :
      |mindRelation (X.state t) i j| < K := by
    have hh := hrows t ht (edgeIndex i j)
    rw [(edge_decode i j).1,(edge_decode i j).2] at hh
    have hp := partial_bank_capped B B.edges B.edges_nodup t (edgeIndex i j)
    have ha := abs_sub_le (mindRelation (X.state t) i j) (partialBank B B.edges t (edgeIndex i j)) 0
    simp only [sub_zero,abs_of_nonneg hp.1] at ha
    linarith [hp.2]
  have hbox (t : ℝ) (ht : t ∈ Icc 0 (trainEnd B)) : teachingBox (X.state t) := by
    have hh := activity_trace_unit_box X hd hx0 hξ ⟨ht.1,ht.2.trans htrain⟩
    exact ⟨(X.realPath t).property,hh.1,hh.2,fun i j ↦ (hW t ht i j).le⟩
  have he := training_end_split B
  have hw := work_end_nonnegative B
  have hc : 0 ≤ coolStart B := by dsimp [coolStart]; linarith [L_pos]
  have hwc : workEnd B ≤ coolStart B := by dsimp [coolStart]; linarith [L_pos]
  have hce : coolStart B ≤ trainEnd B := by rw [he]; linarith [L_pos]
  have hcb : ∀ u ∈ Icc (coolStart B) (coolStart B+L), teachingBox (X.state u) := by
    intro u hu
    apply hbox
    exact ⟨hc.trans hu.1,by rw [he]; exact hu.2⟩
  have hcol (u : ℝ) (hu : u ∈ Icc (coolStart B) (coolStart B+L)) (i : Fin 18) :
      |mindRelation (X.state u) i 16| ≤ gamma/4 := by
    have hh := hrows u ⟨hc.trans hu.1,by rw [he]; exact hu.2⟩ (edgeIndex i 16)
    rw [(edge_decode i 16).1,(edge_decode i 16).2,partial_primary_column_zero,sub_zero] at hh
    exact hh.trans training_error_small.le
  have hpbox (u : ℝ) (hu : u ∈ Ioc (workEnd B) (coolStart B)) : teachingBox (X.state u) :=
    hbox u ⟨hw.trans hu.1.le,hu.2.trans hce⟩
  have hpin (u : ℝ) (hu : u ∈ Ioc (workEnd B) (coolStart B)) :
      X.input u = singleInput 16 U0 := by
    rw [hin u ⟨hw.trans_lt hu.1,hu.2.trans hce⟩]
    exact final_prime_input B u hu
  have hxprime (i : Fin 18) (hi : i ≠ 16) :
      mindActivity (X.state (coolStart B)) i ≤ Real.exp (-L)+4*bN := by
    have hh := prime_other_activity X hd 16 i hi hξ hw hwc (hce.trans htrain) hpbox hpin
    have hdiff : coolStart B-workEnd B = L := by dsimp [coolStart]; ring
    rw [hdiff] at hh
    have hstart := (hbox (workEnd B) ⟨hw,hwc.trans hce⟩).2.1 i
    have hb := (abs_le.mp hh).2
    have hm := mul_le_mul_of_nonneg_right hstart (Real.exp_pos (-L)).le
    dsimp [ReflectedLinear.settlingActivity] at hb
    nlinarith
  have hz := cooldown_targets_zero X hd hξ hc (by rw [← he]; exact htrain) hcb
    (fun u hu ↦ by
      rw [hin u ⟨hc.trans_lt hu.1,by rw [he]; exact hu.2⟩]
      exact final_blank_input B u (by rw [he]; exact hu)) hcol hxprime
  have hclear := zero_window_clear X hd hξ hc (by rw [← he]; exact htrain)
    (hbox (coolStart B) ⟨hc,hce⟩) hz
  rw [← he] at hclear
  refine ⟨hW,fun l ↦ ?_,hclear⟩
  have hh := hrows (trainEnd B) ⟨(training_duration_bounds B).1.le,le_rfl⟩ l
  rw [partial_bank_final] at hh
  exact hh.trans_lt training_error_small

end
end MindFormal.OverlapSource
