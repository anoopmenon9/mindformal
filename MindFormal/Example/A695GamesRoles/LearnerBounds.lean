import MindFormal.Example.A695GamesRoles.LearnerRows
import MindFormal.Example.A695GamesRoles.LearnerPreparation
import MindFormal.Run.A695GamesRoles.PreparedPath
import MindFormal.Run.A695GamesRoles.FiniteRows
import MindFormal.Run.A695GamesRoles.RetainedValue
import MindFormal.Tools.A695GamesRoles.RelationGrowth

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory CountableContinuationRepair RetainedEligibility
open scoped BigOperators

variable (G : SharpPath 7 2 Unit Unit) {a : Fin 2} {K : ℕ} {arm : Bool}
    {epsilon H noise : ℝ} (he : epsilon ∈ Ioc (0 : ℝ) 1)
    (hd : G.data = nativeData a K epsilon he.1) (hs : G.state 0 = start arm a)
    (hn : noise ∈ Icc (0 : ℝ) (1 / 10))
    (hnoise : ∀ t ∈ Icc 0 H, ∀ c, |G.driver t.toNNReal c| ≤ noise)

include he hd hs hn hnoise in
theorem activity_trace_bound : ∀ t ∈ Icc 0 H,
    (∀ i, mindActivity (G.state t) i ∈ Icc (0 : ℝ) 2) ∧
      (∀ i l, mindTrace (G.state t) i l ∈ Icc (0 : ℝ) 2) := by
  have hstart : ∀ i, mindActivity (G.state 0) i ≤ 2-2*noise := by
    intro i
    rw [hs]
    linarith [start_activity_bound arm a i,hn.2]
  have htarget : 1-G.data.activity.g ≤ 2-2*noise := by
    rw [hd,(native_parameters a K epsilon he.1).2.2.1]
    linarith [hn.2]
  have htrace : ∀ i l, mindTrace (G.state 0) i l ≤ 2 := by
    intro i l
    rw [hs]
    linarith [start_trace_bound arm a i l]
  exact prepared_activity_trace G hstart htarget htrace le_rfl
    (fun t ht i ↦ hnoise t ht _)

include he hd hs hn hnoise in
theorem trace_displacement : ∀ t ∈ Icc 0 H, ∀ i l,
    |mindTrace (G.state t) i l-mindTrace (G.state 0) i l| ≤ 2*epsilon^3*t := by
  have hh := prepared_trace_displacement G (rate := epsilon^3) (R := 2)
    (pow_nonneg he.1.le 3)
    (fun l ↦ by rw [hd,(native_parameters a K epsilon he.1).2.2.2.1])
    (fun t ht i ↦ (activity_trace_bound G he hd hs hn hnoise t ht).1 i)
    (fun t ht i l ↦ (activity_trace_bound G he hd hs hn hnoise t ht).2 i l)
  intro t ht i l
  simpa only [mul_comm (epsilon^3) 2] using hh t ht i l

include he hd hs hn hnoise in
theorem relation_displacement (hH : 0 ≤ H)
    (hu : ∀ t ∈ Icc 0 H, ∀ i, G.input t i ≤ 128) :
    ∀ t ∈ Icc 0 H, ∀ i j,
      |mindRelation (G.state t) i j-mindRelation (G.state 0) i j| ≤
        (H*(4000*epsilon^6)+noise)*Real.exp (50*epsilon^6*t) := by
  let row : Fin 7×Fin 7 → Coord := fun ij ↦ .inl ij
  have hbound : ∀ s ∈ Icc 0 H, ∀ ij : Fin 7×Fin 7,
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (row ij)| ≤
        (50*epsilon^6)*‖rowDisplacement G row s‖+4000*epsilon^6 := by
    intro s hst ij
    rw [hd,native_relation]
    have he6 : 0 ≤ epsilon^6 := pow_nonneg he.1.le 6
    apply retained_relation_growth he6
      (A630GameLearning.Source.gain_bounds he6 _ (fun _ _ ↦ abs_nonneg _)) (norm_nonneg _)
    · intro i
      have hb := A630GameLearning.Source.drive_bounds he6 (G.input_nonneg s i)
        (G.pulse_mem s i) (mindValue (G.state s) i)
      rw [abs_of_nonneg ((G.input_nonneg s i).trans hb.1)]
      have he61 : epsilon^6 ≤ 1 := pow_le_one₀ he.1.le he.2
      linarith [hu s hst i,hb.2]
    · intro i
      rw [abs_of_nonneg ((G.physical s).1 i)]
      exact ((activity_trace_bound G he hd hs hn hnoise s hst).1 i).2
    · intro i
      rw [abs_of_nonneg ((G.physical s).2 i ())]
      exact ((activity_trace_bound G he hd hs hn hnoise s hst).2 i ()).2
    · intro i j
      have hb : |mindRelation (G.state 0) i j| ≤ 80 := by
        rw [hs]
        exact start_relation_bound arm a i j
      have heq : mindRelation (G.state s) i j=
          (mindRelation (G.state s) i j-mindRelation (G.state 0) i j)+
            mindRelation (G.state 0) i j := by ring
      rw [heq]
      apply (abs_add_le _ _).trans
      have hh : |mindRelation (G.state s) i j-mindRelation (G.state 0) i j| ≤
          ‖rowDisplacement G row s‖ := by
        simpa only [rowDisplacement,row,mindRelation,Real.norm_eq_abs] using
          norm_le_pi_norm (rowDisplacement G row s) (i,j)
      linarith
  intro t ht i j
  exact finite_rows_bound G row (fun _ ↦ rfl) hH (by positivity) (by positivity) hn.1
    (fun s hst ij ↦ hnoise s hst (row ij)) hbound t ht (i,j)

end
end MindFormal.A695GamesRoles.Learner
