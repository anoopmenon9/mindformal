import MindFormal.Example.A641Practice.SymmetricCorridor

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

namespace Corridor
variable {G : PhysicalGlobalData 6 2 Unit Unit} {noise : ℝ} {changed : Bool}
  (C : Corridor G noise changed)
include C

theorem action_guard (t : ℝ) (i : Fin 6) :
    G.reads.guards false (G.realPath t) i=
      if i=3 then G.reads.scores false (G.realPath t) i-1/4 else -1 := by
  rw [C.reads]
  fin_cases i <;> norm_num [mind,A595Carried.Source.withGain,withDrive,Symmetric.data,
    Preparation.data,RationalMind.toInstance,PhysicalNativeReads.guards,PhysicalNativeReads.scores]

theorem focus_guard (t : ℝ) (i : Fin 6) :
    G.reads.guards true (G.realPath t) i=
      min (mindActivity (G.state t) i-1/10) (G.reads.scores true (G.realPath t) i-1/10) := by
  rw [C.reads]
  norm_num [mind,A595Carried.Source.withGain,withDrive,Symmetric.data,
    Preparation.data,RationalMind.toInstance,PhysicalNativeReads.guards,PhysicalNativeReads.scores,
    PhysicalGlobalData.state]

theorem qualified {t : ℝ} (ht : t∈Icc (0:ℝ) duration) (c : Bool) :
    0 ≤ G.reads.guards c (G.realPath t) 3 := by
  cases c
  · rw [C.action_guard]
    norm_num
    linarith [(C.output_margin ht false).1]
  · rw [C.focus_guard,le_min_iff]
    constructor <;> linarith [(C.output_margin ht true).1,(C.output_margin ht true).2]

/-- The short certificate determines actual IV and V events, including
unfinished focus pulses. The calendar itself extends beyond the probe. -/
theorem events (c : Bool) (H : ℝ≥0) (hH : duration ≤ (H:ℝ)) :
    ∀ m : ℕ,(m:ℝ)*G.pause c ≤ duration →
      ((G.native H c).search m).event=some ((m:ℝ)*G.pause c,3) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hprev : ∀ k < m,((G.native H c).search k).event=some ((k:ℝ)*G.pause c,3) := by
      intro k hk
      exact ih k hk ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le)
        (G.native H c).positive_pause.le).trans hm)
    have hr : (G.native H c).release m=(m:ℝ)*G.pause c := by
      cases m with
      | zero => simpa using (G.native H c).initial_release
      | succ k =>
        rw [(G.native H c).next_release k _ _ (hprev k (Nat.lt_succ_self k))]
        push_cast
        ring
    have ht : (m:ℝ)*G.pause c∈Icc (0:ℝ) duration :=
      ⟨mul_nonneg (Nat.cast_nonneg _) (G.native H c).positive_pause.le,hm⟩
    apply RetellingSeparation.event_at_release _ hr (hm.trans hH) 3 (C.qualified ht c)
    intro j hj _
    linarith [C.rival_margin ht c j hj,(C.output_margin ht c).1]

theorem action_at_deadline :
    ((G.native horizon false).search 1).event=some (duration,3) := by
  have he := C.events false horizon (by rfl) 1
    (by rw [C.pause_act];norm_num)
  simpa only [Nat.cast_one,one_mul,C.pause_act] using he

theorem focus_pulses :
    ∀ m : ℕ,m ≤ 3 → ((G.native horizon true).search m).event=
      some ((m:ℝ)*(duration/3),3) := by
  intro m hm
  have hm' : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  have he := C.events true horizon (by rfl) m
    (by rw [C.pause_focus];norm_num [duration];linarith [hm'])
  simpa only [C.pause_focus] using he

theorem implication_margins {t : ℝ} (ht : t∈Icc (0:ℝ) duration) :
    (15/100:ℝ) < mindActivity (G.state t) 1 ∧ mindActivity (G.state t) 2 < 5/100 := by
  have hh := abs_le.mp (C.movement t ht 1)
  have hl := abs_le.mp (C.movement t ht 2)
  rw [show mindActivity Symmetric.initial.val 1=(1/5:ℝ) from rfl] at hh
  rw [show mindActivity Symmetric.initial.val 2=(1/50:ℝ) from rfl] at hl
  norm_num [allowance] at hh hl
  have htmax : t ≤ 1/100000 := ht.2
  constructor <;> linarith

theorem control_target (hc : changed=false) {t : ℝ} (ht : t∈Icc (0:ℝ) duration) :
    G.target 0 t=0 := by
  change normalizedTarget G.data.activity.σ G.data.activity.g
      (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) 0=0
  rw [C.data]
  apply (cue_targets noise _ _ _ (C.activity t ht) (C.trace t ht) (C.relation t ht)
    (fun i ↦ (C.input t ht i).1) (C.other t ht) (G.pulse_mem t)).1
  simpa only [hc,Bool.false_eq_true,ite_false] using C.cue t ht

theorem changed_target (hc : changed=true) {t : ℝ} (ht : t∈Icc (0:ℝ) duration) :
    (1/2:ℝ) < G.target 0 t := by
  change (1/2:ℝ) < normalizedTarget G.data.activity.σ G.data.activity.g
      (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) 0
  rw [C.data]
  apply (cue_targets noise _ _ _ (C.activity t ht) (C.trace t ht) (C.relation t ht)
    (fun i ↦ (C.input t ht i).1) (C.other t ht) (G.pulse_mem t)).2
  simpa only [hc,ite_true] using C.cue t ht

theorem control_below (hc : changed=false) {t : ℝ} (ht : t∈Icc (0:ℝ) duration) :
    mindActivity (G.state t) 0 < 1/10 := by
  have hx := G.activity_from_bounds 0 (a:=0) (lo:=0) (hi:=0) (b:=allowance)
    le_rfl ht.1 le_rfl le_rfl le_rfl (by norm_num [allowance])
    (fun r hr ↦ by rw [C.control_target hc ⟨hr.1.le,hr.2.trans ht.2⟩];exact ⟨le_rfl,le_rfl⟩)
    (fun r hr ↦ by
      simpa only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] using
        C.noise r ⟨hr.1,hr.2.trans ht.2⟩ (.inr (.inl 0)))
  have he := Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith [ht.1])
  have he0 := (Real.exp_pos (-t)).le
  rw [C.nu,C.initial] at hx
  have hle := hx.2
  change mindActivity (G.state t) 0 ≤ referenceActivity 1 0 (1/10-duration/10) (t-0)+2*allowance at hle
  norm_num [referenceActivity,duration,allowance] at hle
  nlinarith

theorem cue_lower (hc : changed=true) {t : ℝ} (ht : t∈Icc (0:ℝ) duration) :
    (1/2:ℝ)+(1/10-duration/10-1/2)*Real.exp (-t)-2*allowance ≤ mindActivity (G.state t) 0 := by
  have hx := G.activity_from_bounds 0 (a:=0) (lo:=1/2) (hi:=9/10) (b:=allowance)
    le_rfl ht.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num [allowance])
    (fun r hr ↦ ⟨(C.changed_target hc ⟨hr.1.le,hr.2.trans ht.2⟩).le,by
      have hh := (G.target_bounds 0 r).2.le
      rw [C.data,g_eq] at hh
      linarith⟩)
    (fun r hr ↦ by
      simpa only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] using
        C.noise r ⟨hr.1,hr.2.trans ht.2⟩ (.inr (.inl 0)))
  rw [C.nu,C.initial] at hx
  simpa only [referenceActivity,Symmetric.initial,mindActivity,ite_true,one_mul,sub_zero,
    neg_mul,Sum.elim_inr,Sum.elim_inl] using hx.1

theorem cue_crosses_before (hc : changed=true) :
    ∃ t∈Ioo (0:ℝ) (3*duration/4),
      (1/10+duration/100:ℝ) < mindActivity (G.state t) 0 := by
  refine ⟨duration/2,by norm_num [duration],?_⟩
  have hx := C.cue_lower hc (t:=duration/2) (by norm_num [duration])
  have he := Real.add_one_le_exp (duration/2)
  rw [Real.exp_neg] at hx
  have hp := Real.exp_pos (duration/2)
  have hi := (inv_le_inv₀ hp (show 0 < duration/2+1 by norm_num [duration])).mpr he
  norm_num [duration,allowance] at hx hi ⊢
  linarith

theorem cue_crosses (hc : changed=true) :
    (1/10+duration/100:ℝ) < mindActivity (G.state (3*duration/4)) 0 ∧
      (1/10+duration/100:ℝ) < mindActivity (G.state duration) 0 := by
  constructor
  · have hx := C.cue_lower hc (t:=3*duration/4) (by norm_num [duration])
    have he := Real.add_one_le_exp (3*duration/4)
    rw [Real.exp_neg]
      at hx
    have hp := Real.exp_pos (3*duration/4)
    have hi := (inv_le_inv₀ hp (show 0 < 3*duration/4+1 by norm_num [duration])).mpr he
    norm_num [duration,allowance] at hx hi ⊢
    linarith
  · have hx := C.cue_lower hc (t:=duration) (by norm_num [duration])
    have he := Real.add_one_le_exp duration
    rw [Real.exp_neg] at hx
    have hp := Real.exp_pos duration
    have hi := (inv_le_inv₀ hp (show 0 < duration+1 by norm_num [duration])).mpr he
    norm_num [duration,allowance] at hx hi ⊢
    linarith

end Corridor
end
end MindFormal.A641Practice.Symmetric
