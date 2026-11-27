import MindFormal.Example.A640Arithmetic.HistoryFields
import MindFormal.Run.TraceWindowBounds
import MindFormal.Run.A595Carried.ShortWindow

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem preliminary (G : PhysicalGlobalData 8 2 Unit Unit)
    (hd : G.data=sourceMind.drift) (hi : G.state 0=initial.val)
    (hu : ∀ t∈Icc (0:ℝ) 111,∀ i,G.input t i∈Icc (0:ℝ) (164/tiny))
    (hp : ∀ t∈Icc (0:ℝ) 111,∀ b,|G.data.reward (G.input t) b| ≤ 2)
    (hnoise : ∀ t∈Icc (0:ℝ) 111,∀ c,|G.driver t.toNNReal c| ≤ tiny) :
    ∀ t∈Icc (0:ℝ) 111,
      (∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)) ∧
      (∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) 2) ∧
      ‖relationBank (G.state t)‖ < 120000 ∧ ‖valueBank (G.state t)‖ < 10000*tiny := by
  have heps := tiny_pos
  have hν : G.data.activity.ν=1 := by rw [hd,nu]
  have hx (t : ℝ) (ht : t∈Icc (0:ℝ) 111) (i : Fin 8) :
      mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000) := by
    refine ⟨(G.realPath t).property.1 i,?_⟩
    have hb := G.activity_from_bounds i (a:=0) (lo:=0) (hi:=1) (b:=tiny)
      le_rfl ht.1 le_rfl (by norm_num) (by norm_num) tiny_pos.le
      (fun r _ ↦ ⟨(G.target_bounds i r).1,(G.target_bounds i r).2.le.trans
        (by linarith [G.data.activity.g_pos])⟩)
      (fun r hr ↦ by
        simpa only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] using
          hnoise r ⟨hr.1,hr.2.trans ht.2⟩ (.inr (.inl i)))
    have hs : mindActivity (G.state 0) i ≤ 1 := by
      rw [hi]
      fin_cases i <;> norm_num [initial,prepared,mindActivity,activities]
    have he := (Real.exp_pos (-t)).le
    have hh := hb.2
    rw [hν] at hh
    dsimp only [referenceActivity] at hh
    norm_num only [sub_zero,one_mul] at hh
    norm_num [tiny] at hh
    nlinarith
  have hr (t : ℝ) (ht : t∈Icc (0:ℝ) 111) (i : Fin 8) :
      mindTrace (G.state t) i ()∈Icc (0:ℝ) 2 := by
    refine ⟨(G.realPath t).property.2 i (),?_⟩
    have hh := (physical_trace_window G i () (X:=1001/1000) le_rfl ht.1
      (fun r hr ↦ (hx r ⟨hr.1,hr.2.trans ht.2⟩ i).2)).2
    have hs : mindTrace (G.state 0) i () ≤ 1 := by
      rw [hi]
      fin_cases i <;> norm_num [initial,prepared,mindTrace,checkingTrace]
    rw [hd,rate] at hh
    norm_num [tiny] at hh
    linarith [ht.2]
  have hW := A641Practice.coordinate_bound G (fun p : Fin 8×Fin 8 ↦ (.inl p : Coord)) (fun _ ↦ rfl)
    (H:=111) (start:=200) (noise:=tiny) (forcing:=331) (rate:=20*tiny)
    (by norm_num) (by norm_num) tiny_pos.le (by norm_num) (by positivity)
    (fun p ↦ by
      change |mindRelation (G.state 0) p.1 p.2| ≤ 200
      rw [hi]
      rcases p with ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [initial,prepared,mindRelation,links,checkingLinks])
    (fun t ht p ↦ hnoise t ht (.inl p))
    (fun t ht p ↦ by
      rw [hd]
      exact relation_field _ _ _ (hx t ht) (hr t ht) (hu t ht) (G.pulse_mem t) p.1 p.2)
  have hV := A641Practice.coordinate_bound G
    (fun p : Fin 8×Fin 2 ↦ (.inr (.inr (.inl (p.1,p.2,()))) : Coord)) (fun _ ↦ rfl)
    (H:=111) (start:=0) (noise:=tiny) (forcing:=8*tiny) (rate:=70*tiny)
    (by norm_num) le_rfl tiny_pos.le (by positivity) (by positivity)
    (fun p ↦ by
      change |mindValue (G.state 0) p.1 p.2 ()| ≤ 0
      rw [hi]
      norm_num [initial,prepared,mindValue])
    (fun t ht p ↦ hnoise t ht _)
    (fun t ht p ↦ by
      rw [hd]
      exact value_field _ _ _ (hx t ht) (hr t ht) (by simpa only [← hd] using hp t ht) p.1 p.2)
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  intro t ht
  refine ⟨hx t ht,hr t ht,?_,?_⟩
  · have hh := hW t ht
    change ‖relationBank (G.state t)‖ ≤ _ at hh
    have he := (Real.exp_le_exp.mpr (show 20*tiny*t ≤ 1 by norm_num [tiny];linarith [ht.2])).trans_lt he3
    norm_num [tiny] at hh he
    nlinarith
  · have hh := hV t ht
    change ‖valueBank (G.state t)‖ ≤ _ at hh
    have he := (Real.exp_le_exp.mpr (show 70*tiny*t ≤ 1 by norm_num [tiny];linarith [ht.2])).trans_lt he3
    norm_num [tiny] at hh he ⊢
    nlinarith

end
end MindFormal.A640Arithmetic.History
