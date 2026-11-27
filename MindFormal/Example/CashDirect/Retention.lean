import MindFormal.Example.CashDirect.Box
import MindFormal.Run.ActualWriting
import MindFormal.Tools.CashDirect.ScalarComparison

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)

local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω

theorem run_start : (R).state 0 = start.val := physicalGlobal_state_zero R

theorem run_inputs (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) : (R).input t ∈ inputSet :=
  (box G hG changed).input_mem hω.1 (mem_univ _) ht

/-- D4 is paid over the entire carried horizon, using its literal zero
innovation and the original increment equation. -/
theorem trace_retention (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Content) :
    |mindTrace ((R).state t) i ()-mindTrace start.val i ()| ≤ small := by
  let c : Coord := .inr (.inr (.inr (i,())))
  have hi := physicalGlobal_increment R c rfl (t0 := 0) le_rfl ht.1
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) horizon) :
      |assembledDrift (R).data ((R).input s) ((R).pulse s) ((R).state s) c| ≤ 4*small := by
    obtain ⟨_,hx,hr,_,_⟩ := box_arrays (hω.2 s hs).1
    change |(R).data.rate ()*(mindActivity ((R).state s) i-mindTrace ((R).state s) i ())| ≤ _
    have he : (R).data.rate () = small := by
      change mind.drift.rate () = small
      norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift,small]
    rw [he]
    rw [abs_mul,abs_of_nonneg (by norm_num [small])]
    exact (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hx i) (hr i)))
      (by norm_num [small])).trans_eq (by ring)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := 4*small)
    (f := fun s ↦ assembledDrift (R).data ((R).input s) ((R).pulse s) ((R).state s) c)
    (by
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      simpa only [Real.norm_eq_abs] using hd s ⟨hs.1.le,hs.2.trans ht.2⟩)
  change mindTrace ((R).state t) i ()-mindTrace ((R).state 0) i () = _ at hi
  have hz : (R).driver t.toNNReal c = 0 := (R).driver_trace _ i ()
  rw [run_start, hz,Real.toNNReal_zero,(R).driver_zero] at hi
  simp only [Pi.zero_apply,sub_zero,add_zero] at hi
  rw [hi]
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left ht.2
    (by norm_num [small])).trans (by norm_num [horizon,small]))

theorem other_trace (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Content) (hi : i ≠ 1) :
    |mindTrace ((R).state t) i ()| ≤ small := by
  have h := trace_retention G hG changed ω hω ht i
  simpa only [start_arrays.2.2.1,ite_eq_right hi,sub_zero] using h

theorem other_value_drift (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Content) (hi : i ≠ 1) (b : Fin 2) :
    |assembledDrift (R).data ((R).input t) ((R).pulse t) ((R).state t)
      (.inr (.inr (.inl (i,b,()))))| ≤ 4*small := by
  obtain ⟨hphys,hx,hr,_,hv⟩ := box_arrays (hω.2 t ht).1
  have hc (j : Content) : |assembledPresenceRate mind.drift ((R).state t) j-
      mind.drift.presence (mindTrace ((R).state t) j)/mind.drift.τ ()| ≤ 3001/1000 := by
    rw [presence_rate _ hphys,presence_eq]
    have he : mind.drift.τ () = 1 := by
      norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift]
    rw [he,div_one]
    have hb : |small*(mindActivity ((R).state t) j-mindTrace ((R).state t) j ())| ≤ 1/1000 := by
      rw [abs_mul,abs_of_nonneg (by norm_num [small])]
      exact (mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hx j) (hr j)))
        (by norm_num [small])).trans (by norm_num [small])
    exact (abs_sub _ _).trans (by linarith [hr j])
  have hδ : |assembledResidual mind.drift ((R).input t) ((R).state t) () b| ≤ 27 := by
    rw [assembledResidual,reward_silent _ (run_inputs G hG changed ω hω ht).2,zero_add]
    calc
      _ ≤ ∑ j, |(assembledPresenceRate mind.drift ((R).state t) j-
          mind.drift.presence (mindTrace ((R).state t) j)/mind.drift.τ ())*
          mindValue ((R).state t) j b ()| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Content, (3001/1000:ℝ)*(221/100) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hc j) (hv j b) (abs_nonneg _) (by norm_num)
      _ ≤ 27 := by norm_num [Content]
  change |mind.drift.presence (mindTrace ((R).state t) i)*mind.drift.η b*
    mind.drift.response (assembledResidual mind.drift ((R).input t) ((R).state t) ()) b| ≤ _
  rw [presence_eq,response_eq,abs_mul,abs_mul]
  have hr' := other_trace G hG changed ω hω ht i hi
  exact (mul_le_mul (mul_le_mul hr' (eta_bound b) (abs_nonneg _)
    (by norm_num [small])) hδ (abs_nonneg _) (by norm_num [small])).trans
      (by norm_num [small])

theorem residual_linear (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) (b : Fin 2) :
    |assembledResidual mind.drift ((R).input t) ((R).state t) () b+
      3*mindValue ((R).state t) 1 b ()| ≤ 50*small := by
  obtain ⟨hphys,hx,hr,_,hv⟩ := box_arrays (hω.2 t ht).1
  let a (j : Content) := assembledPresenceRate mind.drift ((R).state t) j-
    mind.drift.presence (mindTrace ((R).state t) j)/mind.drift.τ ()
  have hc (j : Content) : |a j+(if j=1 then 3 else 0)| ≤ 5*small := by
    have htrace := trace_retention G hG changed ω hω ht j
    rw [start_arrays.2.2.1] at htrace
    have he : mind.drift.τ () = 1 := by
      norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift]
    dsimp only [a]
    rw [presence_rate _ hphys,presence_eq,he,div_one]
    have heq : small*(mindActivity ((R).state t) j-mindTrace ((R).state t) j ())-
        mindTrace ((R).state t) j ()+(if j=1 then 3 else 0) =
        small*(mindActivity ((R).state t) j-mindTrace ((R).state t) j ())-
          (mindTrace ((R).state t) j ()-(if j=1 then 3 else 0)) := by ring
    rw [heq]
    have hrate : |small*(mindActivity ((R).state t) j-mindTrace ((R).state t) j ())| ≤ 4*small := by
      rw [abs_mul,abs_of_nonneg (by norm_num [small])]
      exact (mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hx j) (hr j)))
        (by norm_num [small])).trans_eq (by ring)
    exact (abs_sub _ _).trans (by linarith)
  rw [assembledResidual,reward_silent _ (run_inputs G hG changed ω hω ht).2,zero_add]
  change |(∑ j, a j*mindValue ((R).state t) j b ())+
    3*mindValue ((R).state t) 1 b ()| ≤ _
  have heq : (∑ j, a j*mindValue ((R).state t) j b ())+
      3*mindValue ((R).state t) 1 b () =
      ∑ j, (a j+(if j=1 then 3 else 0))*mindValue ((R).state t) j b () := by
    simp [add_mul,Finset.sum_add_distrib,ite_mul]
  rw [heq]
  calc
    _ ≤ ∑ j, |(a j+(if j=1 then 3 else 0))*mindValue ((R).state t) j b ()| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Content, (5*small)*(221/100) := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hc j) (hv j b) (abs_nonneg _) (by norm_num [small])
    _ ≤ 50*small := by norm_num [Content,small]

def referenceRate (b : Fin 2) : ℝ := if b=0 then 1 else 1001/1000

theorem own_value_linear (hω : GoodRun G hG changed ω) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) horizon) (b : Fin 2) :
    |assembledDrift (R).data ((R).input t) ((R).pulse t) ((R).state t)
        (.inr (.inr (.inl (1,b,()))))+
      referenceRate b*mindValue ((R).state t) 1 b ()| ≤ 20*small := by
  obtain ⟨_,_,hr,_,hv⟩ := box_arrays (hω.2 t ht).1
  have hη := eta_bound b
  have hδ := residual_linear G hG changed ω hω ht b
  have hc := trace_retention G hG changed ω hω ht 1
  rw [start_arrays.2.2.1,ite_eq_left rfl] at hc
  have hc' : |3-mindTrace ((R).state t) 1 ()| ≤ small := by
    simpa only [abs_sub_comm] using hc
  have hk : referenceRate b = 9*mind.drift.η b := by
    fin_cases b <;>
      norm_num [referenceRate,mind,data,RationalMind.toInstance,EquationInstance.drift]
  change |mind.drift.presence (mindTrace ((R).state t) 1)*mind.drift.η b*
    mind.drift.response (assembledResidual mind.drift ((R).input t) ((R).state t) ()) b+
      referenceRate b*mindValue ((R).state t) 1 b ()| ≤ _
  rw [presence_eq,response_eq]
  have heq : mindTrace ((R).state t) 1 ()*mind.drift.η b*
      assembledResidual mind.drift ((R).input t) ((R).state t) () b+
      referenceRate b*mindValue ((R).state t) 1 b () =
      mindTrace ((R).state t) 1 ()*mind.drift.η b*
        (assembledResidual mind.drift ((R).input t) ((R).state t) () b+
          3*mindValue ((R).state t) 1 b ())+
      (3-mindTrace ((R).state t) 1 ())*3*mind.drift.η b*mindValue ((R).state t) 1 b () := by
    rw [hk]
    ring
  rw [heq]
  calc
    _ ≤ |mindTrace ((R).state t) 1 ()*mind.drift.η b*
        (assembledResidual mind.drift ((R).input t) ((R).state t) () b+
          3*mindValue ((R).state t) 1 b ())|+
        |(3-mindTrace ((R).state t) 1 ())*3*mind.drift.η b*mindValue ((R).state t) 1 b ()| :=
      abs_add_le _ _
    _ ≤ 3*(1/8)*(50*small)+small*3*(1/8)*(221/100) := by
      simp only [abs_mul,show |(3:ℝ)| = 3 by norm_num]
      gcongr <;> first | exact hr 1 | exact hc' | exact hv 1 b | norm_num [small]
    _ ≤ 20*small := by norm_num [small]

end
end MindFormal.CashDirect
