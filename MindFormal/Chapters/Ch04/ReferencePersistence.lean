import MindFormal.Chapters.Ch04.EvaluatedAnswer
import MindFormal.Chapters.ReferenceDoseData
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal
noncomputable section
open Set
open scoped BigOperators

/-- EW13's persistence alternative has an admitted preimage with all
writers present. The held value reference uses the admitted positive
delivery, rates and linear presence. Its surprise, hence its gain, changes;
the decreasing attention score remains above the admitted threshold.
No world, experiment, trajectory certificate or native event is built. -/
theorem movingExamination_reference_family_persistence_identified :
    ∃ I : EquationInstance 3 1 Unit Unit Unit,
      InstanceAdmission I ∧
      (let C : Fin 3 → ℝ := fun _ ↦ 1/4
       let v0 : Fin 3 → Fin 1 → Unit → ℝ := fun _ _ _ ↦ 2
       let u : Fin 3 → ℝ := fun _ ↦ 1/4
       (∀ r : Fin 3, I.presence (fun _ ↦ 1/4) = C r) ∧
       (∀ t : ℝ, 0 ≤ t → I.reads.attentionBar <
         deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
           (fun _ _ ↦ 1) (1/4) 0 t) ∧
       I.gain (fun _ _ ↦ (3/4 : ℝ)) ≠ I.gain 0 ∧
       (∀ b, I.drift.reward u b = 3/4) ∧
       (∀ z, I.response z = z) ∧
       (∀ s : NativeReadState 1 Unit,
         I.reads.attention s = s.val.1 + s.val.2 0 ()) ∧
       (∀ t : ℝ,
         I.reads.attention ⟨((1/4 : ℝ), fun b a ↦
           deliveredReferenceBank C (fun j ↦ v0 j b a) (I.η b) (I.τ a)
             (I.drift.reward u b) t 0), by norm_num⟩ =
           deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
             (fun _ _ ↦ 1) (1/4) 0 t) ∧
       (∀ b, 0 < I.drift.reward u b) ∧
       (∀ t, deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
         (fun _ _ ↦ 1) (1/4) 0 t = 5/4+Real.exp (-(3/16)*t)) ∧
       StrictAnti (deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
         (fun _ _ ↦ 1) (1/4) 0)) := by
  let hb := practiceDoseData_admissible (beta := 1/2) (by norm_num) (by norm_num)
  let I := (practiceDoseData (1/2)).toInstance hb 1
  have hd : ∀ b, I.drift.reward (fun _ ↦ 1/4) b = 3/4 := by
    intro b
    dsimp only [I,EquationInstance.drift]
    unfold RationalMind.toInstance
    norm_num [practiceDoseData,SilentExample.data,Fin.sum_univ_succ]
  have curve (t : ℝ) : deliveredReferenceScore (fun _ : Fin 3 ↦ (1/4 : ℝ))
      (fun _ _ _ ↦ (2 : ℝ)) I.η I.τ (I.drift.reward (fun _ ↦ 1/4))
      (fun _ _ ↦ 1) (1/4) 0 t = 5/4+Real.exp (-(3/16)*t) := by
    rw [movingExamination_reference_one_rate (rate := 3/16)]
    · simp only [hd]
      norm_num [deliveredReferenceLimit,I,practiceDoseData,RationalMind.toInstance,
        SilentExample.data,Fin.sum_univ_succ]
    · intro b a _
      fin_cases b
      cases a
      norm_num [I,practiceDoseData,RationalMind.toInstance,SilentExample.data,Fin.sum_univ_succ]
  refine ⟨I,(practiceDoseData (1/2)).admission hb one_pos,?_,?_,?_,hd,?_,?_,?_,?_,curve,?_⟩
  · intro r
    norm_num [I,practiceDoseData,RationalMind.toInstance,SilentExample.data,Fin.sum_univ_succ]
  · have hp := movingExamination_delivered_persistence
      (fun _ : Fin 3 ↦ (1/4 : ℝ)) (fun _ _ _ ↦ (2 : ℝ))
      I.η I.τ (I.drift.reward (fun _ ↦ 1/4)) (fun _ _ ↦ 1) (1/4) 0 (3/16) I.reads.attentionBar
      (by intro b a h; fin_cases b; cases a; norm_num [I,practiceDoseData,RationalMind.toInstance,SilentExample.data,Fin.sum_univ_succ])
      (by norm_num)
      (by simp only [deliveredReferenceLimit,hd]
          norm_num [I,practiceDoseData,RationalMind.toInstance,SilentExample.data,Fin.sum_univ_succ])
      (by simp only [deliveredReferenceLimit,hd]
          norm_num [I,practiceDoseData,RationalMind.toInstance,SilentExample.data,Fin.sum_univ_succ])
    exact hp.1
  · norm_num [I,practiceDoseData,RationalMind.toInstance,SilentExample.data,Fin.sum_univ_succ]
  · intro z
    funext b
    fin_cases b
    simp [I,practiceDoseData,RationalMind.toInstance,SilentExample.data]
  · intro s
    simp [I,practiceDoseData,RationalMind.toInstance,SilentExample.data,
      RationalMind.readMap,linearRead_apply]
  · intro t
    simp [I,practiceDoseData,RationalMind.toInstance,SilentExample.data,
      RationalMind.readMap,linearRead_apply,deliveredReferenceScore]
  · intro b
    rw [hd]
    norm_num
  · intro x y hxy
    rw [curve,curve]
    have he : Real.exp (-(3/16)*y) < Real.exp (-(3/16)*x) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith

/-- The original reference-family statement, retained with exactly its original type.
The L55 repair exports the delivery and actual read identifications in the theorem above. -/
theorem movingExamination_reference_family_persistence :
    ∃ I : EquationInstance 3 1 Unit Unit Unit,
      InstanceAdmission I ∧
      (let C : Fin 3 → ℝ := fun _ ↦ 1/4
       let v0 : Fin 3 → Fin 1 → Unit → ℝ := fun _ _ _ ↦ 2
       let u : Fin 3 → ℝ := fun _ ↦ 1/4
       (∀ r : Fin 3, I.presence (fun _ ↦ 1/4) = C r) ∧
       (∀ t : ℝ, 0 ≤ t → I.reads.attentionBar <
         deliveredReferenceScore C v0 I.η I.τ (I.drift.reward u)
           (fun _ _ ↦ 1) (1/4) 0 t) ∧
       I.gain (fun _ _ ↦ (3/4 : ℝ)) ≠ I.gain 0) := by
  obtain ⟨I,hi,hp,hq,hg,_⟩ := movingExamination_reference_family_persistence_identified
  exact ⟨I,hi,hp,hq,hg⟩

end
end MindFormal
