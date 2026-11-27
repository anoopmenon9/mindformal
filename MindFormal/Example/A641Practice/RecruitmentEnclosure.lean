import MindFormal.Example.A641Practice.RecruitmentStart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Recruitment
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (Coord State mind relationBank)

theorem state_enclosure (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hd : G.data=(mind scale noise).drift) (hi : G.state 0=initial.val)
    (hu : ∀ t∈Icc (0:ℝ) duration,∀ i,G.input t i∈Icc (0:ℝ) 10)
    (hnoise : ∀ t∈Icc (0:ℝ) (3/2),∀ c,|G.driver t.toNNReal c| ≤ allowance) :
    (∀ t∈Icc (0:ℝ) (3/2),∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)) ∧
    ∀ t∈Icc (0:ℝ) duration,∀ i j,
      |mindRelation (G.state t) i j-(if i=3 ∧ j=3 then 10 else 0)| ≤ 1/8000 := by
  have hxr := Preparation.activity_trace_enclosure G hd
    (fun i ↦ by rw [hi,initial_x];fin_cases i <;> norm_num [duration])
    (fun i ↦ by rw [hi];rfl)
    (fun t ht i ↦ (hnoise t ht _).trans (by norm_num [allowance]))
  have hf (t : ℝ) (ht : t∈Icc (0:ℝ) duration) (i j : Fin 6) :
      |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))| ≤
        12*scale+(501/500)*‖relationBank (G.state t)‖ := by
    rw [hd]
    have ht' : t∈Icc (0:ℝ) (3/2) := ⟨ht.1,by norm_num [duration] at ht;linarith [ht.2]⟩
    exact Preparation.relation_field_bound (by norm_num [scale]) (by norm_num [scale]) noise _ _ _
      (hxr t ht').1 (hxr t ht').2 (hu t ht) (G.pulse_mem t) i j
  have hW := coordinate_bound G (fun p : Fin 6×Fin 6 ↦ (.inl p : Coord)) (fun _ ↦ rfl)
    (H:=duration) (start:=10) (noise:=allowance) (forcing:=12*scale) (rate:=501/500)
    (by norm_num [duration]) (by norm_num) (by norm_num [allowance]) (by norm_num [scale]) (by norm_num)
    (fun p ↦ by
      change |mindRelation (G.state 0) p.1 p.2| ≤ 10
      rw [hi,initial_W]
      split_ifs <;> norm_num)
    (fun t ht p ↦ hnoise t ⟨ht.1,by norm_num [duration] at ht;linarith [ht.2]⟩ (.inl p))
    (fun t ht p ↦ hf t ht p.1 p.2)
  have hw11 (t : ℝ) (ht : t∈Icc (0:ℝ) duration) : ‖relationBank (G.state t)‖ < 11 := by
    have hh := hW t ht
    change ‖relationBank (G.state t)‖ ≤ _ at hh
    have he := Preparation.exp_small (show (501/500:ℝ)*t ≤ 1/10000 by
      norm_num [duration] at ht;linarith [ht.2])
    norm_num [allowance,scale,duration] at hh
    nlinarith
  refine ⟨fun t ht ↦ (hxr t ht).1,?_⟩
  intro t ht i j
  have hh := coordinate_movement G (.inl (i,j)) rfl ht.1
    (hnoise t ⟨ht.1,by norm_num [duration] at ht;linarith [ht.2]⟩ (.inl (i,j)))
    (forcing:=12*scale+(501/500)*11) (fun s hs ↦ by
      have hs' : s∈Icc (0:ℝ) duration := ⟨hs.1,hs.2.trans ht.2⟩
      exact (hf s hs' i j).trans (by linarith [hw11 s hs']))
  change |mindRelation (G.state t) i j-mindRelation (G.state 0) i j| ≤ _ at hh
  rw [hi,initial_W] at hh
  have htmax : t ≤ 1/100000 := ht.2
  norm_num [scale,allowance] at hh
  linarith

theorem lower_activity (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hd : G.data=(mind scale noise).drift) (hi : G.state 0=initial.val)
    (hnoise : ∀ t∈Icc (0:ℝ) (3/2),∀ c,|G.driver t.toNNReal c| ≤ allowance)
    {t : ℝ} (ht : t∈Icc (0:ℝ) duration) :
    (1999/10000:ℝ) < mindActivity (G.state t) 3 := by
  have hnu : G.data.activity.ν=10 := by
    rw [hd]
    norm_num [Preparation.mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,Preparation.scaledPresence,Preparation.pageDrive,
      EquationInstance.drift,RationalMind.toInstance,Preparation.data]
  have hg : G.data.activity.g=1/100 := by rw [hd];exact Preparation.g_eq scale noise
  have hh := G.activity_from_bounds 3 (a:=0) (lo:=0) (hi:=99/100) (b:=allowance)
    le_rfl ht.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num [allowance])
    (fun r _ ↦ ⟨(G.target_bounds 3 r).1,by
      have h := (G.target_bounds 3 r).2.le
      rw [hg] at h
      linarith⟩)
    (fun r hr ↦ by
      simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero]
      exact hnoise r ⟨hr.1,by norm_num [duration] at ht;linarith [hr.2,ht.2]⟩ _)
  have hs : mindActivity (G.state 0) 3=1/5-duration := by rw [hi];rfl
  have hl := hh.1
  rw [hnu,hs] at hl
  norm_num [referenceActivity,duration,allowance] at hl
  have he := Real.add_one_le_exp (-(10*t))
  have htmax : t ≤ 1/100000 := ht.2
  nlinarith

end
end MindFormal.A641Practice.Recruitment
