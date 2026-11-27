import MindFormal.Example.A641Practice.JointStart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Joint
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (Coord State mind relationBank)

theorem nu_eq (noise : ℝ) : (mind scale noise).drift.activity.ν=10 := by
  norm_num [Preparation.mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,Preparation.scaledPresence,Preparation.pageDrive,
    EquationInstance.drift,RationalMind.toInstance,Preparation.data]

theorem rate_eq (noise : ℝ) : (mind scale noise).drift.rate ()=10 := by
  norm_num [Preparation.mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,Preparation.scaledPresence,Preparation.pageDrive,
    EquationInstance.drift,RationalMind.toInstance,Preparation.data]

/-- A short full-state estimate from the original equations. Signed
coordinates have no artificial boundary, and every value enters the live gain. -/
theorem enclosure (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hd : G.data=(mind scale noise).drift) (hi : G.state 0=initial.val)
    (hu : ∀ t∈Icc (0:ℝ) duration,∀ i,G.input t i∈Icc (0:ℝ) 10)
    (hnoise : ∀ t∈Icc (0:ℝ) duration,∀ c,|G.driver t.toNNReal c| ≤ allowance) :
    ∀ t∈Icc (0:ℝ) duration,
      (∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)) ∧
      (∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) (1001/1000)) ∧
      ‖relationBank (G.state t)‖ < 1/1000000000 ∧
      mindActivity (G.state t) 0 ≤ 1/1000 ∧
      (∀ j : Fin 6,j=1 ∨ j=2 → (2/5:ℝ) ≤ mindTrace (G.state t) j ()) := by
  have hnu : G.data.activity.ν=10 := by rw [hd,nu_eq]
  have hrate : G.data.rate ()=10 := by rw [hd,rate_eq]
  have hg : G.data.activity.g=1/100 := by rw [hd];exact Preparation.g_eq scale noise
  have hx : ∀ t∈Icc (0:ℝ) duration,∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000) := by
    intro t ht i
    have hh := G.activity_from_bounds i (a:=0) (lo:=0) (hi:=99/100) (b:=allowance)
      le_rfl ht.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num [allowance])
      (fun s _ ↦ ⟨(G.target_bounds i s).1,by
        have h := (G.target_bounds i s).2.le
        rw [hg] at h
        linarith⟩)
      (fun s hs ↦ by
        simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero]
        exact hnoise s ⟨hs.1,hs.2.trans ht.2⟩ _)
    have hs : mindActivity (G.state 0) i ≤ 1/2 := by
      rw [hi]
      fin_cases i <;> norm_num [initial,mindActivity]
    have he : 0 ≤ Real.exp (-G.data.activity.ν*(t-0)) := (Real.exp_pos _).le
    have he₁ : Real.exp (-G.data.activity.ν*(t-0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos,ht.1])
    dsimp only [referenceActivity,PhysicalGlobalData.x] at hh
    refine ⟨(G.realPath t).property.1 i,?_⟩
    have hm := mul_le_mul_of_nonneg_right hs he
    norm_num [allowance] at hh
    simp only [sub_zero,neg_mul] at he he₁ hm
    nlinarith [hh.2]
  have hr : ∀ t∈Icc (0:ℝ) duration,∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) (1001/1000) := by
    intro t ht i
    have hh := physical_trace_window G i () le_rfl ht.1
      (fun s hs ↦ (hx s ⟨hs.1,hs.2.trans ht.2⟩ i).2)
    have hs : mindTrace (G.state 0) i () ≤ 1/2 := by
      rw [hi]
      fin_cases i <;> norm_num [initial,mindTrace]
    rw [hrate] at hh
    refine ⟨(G.realPath t).property.2 i (),?_⟩
    have htmax : t ≤ 1/100000 := ht.2
    linarith [hh.2]
  have hW := coordinate_bound G (fun p : Fin 6×Fin 6 ↦ (.inl p : Coord)) (fun _ ↦ rfl)
    (H:=duration) (start:=0) (noise:=allowance) (forcing:=12*scale) (rate:=501/500)
    (by norm_num [duration]) le_rfl (by norm_num [allowance]) (by norm_num [scale]) (by norm_num)
    (fun p ↦ by change |mindRelation (G.state 0) p.1 p.2| ≤ 0;rw [hi];norm_num [initial,mindRelation])
    (fun t ht p ↦ hnoise t ht (.inl p))
    (fun t ht p ↦ by
      rw [hd]
      exact Preparation.relation_field_bound (by norm_num [scale]) (by norm_num [scale]) noise _ _ _
        (hx t ht) (hr t ht) (hu t ht) (G.pulse_mem t) p.1 p.2)
  intro t ht
  refine ⟨hx t ht,hr t ht,?_,?_,?_⟩
  · have hh := hW t ht
    change ‖relationBank (G.state t)‖ ≤ _ at hh
    have he := Preparation.exp_small (show (501/500:ℝ)*t ≤ 1/10000 by
      have htmax : t ≤ 1/100000 := ht.2
      linarith)
    norm_num [allowance,scale,duration] at hh
    nlinarith
  · have hh := G.activity_from_bounds 0 (a:=0) (lo:=0) (hi:=99/100) (b:=allowance)
      le_rfl ht.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num [allowance])
      (fun s _ ↦ ⟨(G.target_bounds 0 s).1,by
        have h := (G.target_bounds 0 s).2.le
        rw [hg] at h
        linarith⟩)
      (fun s hs ↦ by
        simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero]
        exact hnoise s ⟨hs.1,hs.2.trans ht.2⟩ _)
    have hs : mindActivity (G.state 0) 0=0 := by rw [hi];rfl
    have hb := hh.2
    rw [hnu,hs] at hb
    norm_num [referenceActivity,allowance] at hb
    have he := Real.add_one_le_exp (-(10*t))
    have htmax : t ≤ 1/100000 := ht.2
    nlinarith
  · intro j hj
    have hh := (physical_trace_window G j () le_rfl ht.1
      (fun s hs ↦ (hx s ⟨hs.1,hs.2.trans ht.2⟩ j).2)).1
    have hs : mindTrace (G.state 0) j ()=1/2 := by
      rw [hi]
      rcases hj with rfl | rfl <;> rfl
    rw [hs,hrate] at hh
    norm_num only [sub_zero] at hh
    have he := Real.add_one_le_exp (-10*t)
    have htmax : t ≤ 1/100000 := ht.2
    nlinarith

end
end MindFormal.A641Practice.Joint
