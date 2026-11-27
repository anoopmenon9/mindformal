import MindFormal.Example.A641Practice.SymmetricFields

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (relationBank valueBank)

theorem enclosure (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hd : G.data=(mind noise).drift) (hi : G.state 0=initial.val)
    (hu : ∀ t∈Icc (0:ℝ) duration,∀ i,G.input t i∈Icc (0:ℝ) 10)
    (hp : ∀ t∈Icc (0:ℝ) duration,∀ b,|G.input t (if b=(0:Fin 2) then 4 else 5)| ≤ 1/5)
    (hnoise : ∀ t∈Icc (0:ℝ) duration,∀ c,|G.driver t.toNNReal c| ≤ allowance) :
    ∀ t∈Icc (0:ℝ) duration,
      (∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)) ∧
      (∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) (1001/1000)) ∧
      ‖relationBank (G.state t)‖ < 1/1000 ∧ ‖valueBank (G.state t)‖ < 1/1000 ∧
      ∀ i,|mindActivity (G.state t) i-mindActivity initial.val i| ≤ t+2*allowance := by
  have hν : G.data.activity.ν=1 := by rw [hd,nu_eq]
  have hm (t : ℝ) (ht : t∈Icc (0:ℝ) duration) (i : Fin 6) :
      |mindActivity (G.state t) i-mindActivity initial.val i| ≤ t+2*allowance := by
    have hh := A595Carried.activity_short_change G hν i ht.1 (by norm_num [allowance])
      (by rw [hi];fin_cases i <;> norm_num [initial,mindActivity,duration])
      (fun s hs ↦ hnoise s ⟨hs.1,hs.2.trans ht.2⟩ _)
    rwa [hi] at hh
  have hx : ∀ t∈Icc (0:ℝ) duration,∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000) := by
    intro t ht i
    refine ⟨(G.realPath t).property.1 i,?_⟩
    have hh := (abs_le.mp (hm t ht i)).2
    have hs : mindActivity initial.val i ≤ 1/2 := by fin_cases i <;> norm_num [initial,mindActivity,duration]
    have htmax : t ≤ 1/100000 := ht.2
    norm_num [allowance] at hh
    linarith
  have hr : ∀ t∈Icc (0:ℝ) duration,∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) (1001/1000) := by
    intro t ht i
    refine ⟨(G.realPath t).property.2 i (),?_⟩
    have hh := actual_trace_upper G i () le_rfl ht.1 (by rw [hi];rfl)
      (fun s hs ↦ (hx s ⟨hs.1,hs.2.trans ht.2⟩ i).2)
    nlinarith [Real.exp_pos (-G.data.rate ()*(t-0))]
  have hW := coordinate_bound G (fun p : Fin 6×Fin 6 ↦ (.inl p : Coord)) (fun _ ↦ rfl)
    (H:=duration) (start:=0) (noise:=allowance) (forcing:=13) (rate:=8)
    (by norm_num [duration]) le_rfl (by norm_num [allowance]) (by norm_num) (by norm_num)
    (fun p ↦ by change |mindRelation (G.state 0) p.1 p.2| ≤ 0;rw [hi];norm_num [initial,mindRelation])
    (fun t ht p ↦ hnoise t ht (.inl p))
    (fun t ht p ↦ by
      rw [hd]
      exact relation_field_bound noise _ _ _ (hx t ht) (hr t ht)
        (hu t ht) (G.pulse_mem t) p.1 p.2)
  have hV := coordinate_bound G (fun p : Fin 6×Fin 2 ↦ (.inr (.inr (.inl (p.1,p.2,()))) : Coord))
    (fun _ ↦ rfl) (H:=duration) (start:=0) (noise:=allowance) (forcing:=1) (rate:=27)
    (by norm_num [duration]) le_rfl (by norm_num [allowance]) (by norm_num) (by norm_num)
    (fun p ↦ by change |mindValue (G.state 0) p.1 p.2 ()| ≤ 0;rw [hi];norm_num [initial,mindValue])
    (fun t ht p ↦ hnoise t ht _)
    (fun t ht p ↦ by rw [hd];exact value_field_bound noise _ _ _ (hx t ht) (hr t ht) (hp t ht) p.1 p.2)
  intro t ht
  refine ⟨hx t ht,hr t ht,?_,?_,hm t ht⟩
  · have hh := hW t ht
    change ‖relationBank (G.state t)‖ ≤ _ at hh
    have he := (Real.exp_le_exp.mpr (show 8*t ≤ 1503/1000 by
      have htmax : t ≤ 1/100000 := ht.2
      linarith)).trans_lt Preparation.exp_1503
    norm_num [duration,allowance] at hh
    nlinarith
  · have hh := hV t ht
    change ‖valueBank (G.state t)‖ ≤ _ at hh
    have he := (Real.exp_le_exp.mpr (show 27*t ≤ 1503/1000 by
      have htmax : t ≤ 1/100000 := ht.2
      linarith)).trans_lt Preparation.exp_1503
    norm_num [duration,allowance] at hh
    nlinarith

end
end MindFormal.A641Practice.Symmetric
