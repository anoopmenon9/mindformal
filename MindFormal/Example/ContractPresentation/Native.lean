import MindFormal.Example.ContractPresentation.Paths
import MindFormal.Example.ContractPresentation.NativeStart
import MindFormal.Example.ContractPresentation.CommonEvent

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The exact twelve-content native reversal, in both directions. Every path
estimate and clock used below is derived from the primitive instance and world. -/
namespace MindFormal.ContractPresentation
noncomputable section
open Set MeasureTheory
open scoped NNReal

def winner (reverse expanded : Bool) : Fin 12 :=
  if expanded then favored reverse else opposed reverse

theorem output_pair (reverse : Bool) (i : Fin 12) (hi : i=0 ∨ i=1) :
    i=favored reverse ∨ i=opposed reverse := by
  cases reverse <;> simpa [favored,opposed,or_comm] using hi

theorem comparison_margins {ε : ℝ} (hsmall : ε ≤ 1/10000000) (reverse expanded : Bool) :
    (3/10:ℝ)+6642*ε < referenceScore reverse expanded horizon (winner reverse expanded) ∧
    ∀ j, (mind ε).reads.outputs j = true → j ≠ winner reverse expanded →
      13284*ε < referenceScore reverse expanded horizon (winner reverse expanded)-
        referenceScore reverse expanded horizon j := by
  have hf := (reference_scores reverse expanded).1
  have ho := (reference_scores reverse expanded).2
  constructor
  · cases expanded <;> simp only [winner,Bool.false_eq_true,ite_false,ite_true] at * <;> linarith
  · intro j hj hne
    rcases output_pair reverse j ((output_iff ε j).mp hj) with rfl | rfl
    · cases expanded
      · simp only [winner,Bool.false_eq_true,ite_false] at *
        linarith
      · exact False.elim (hne rfl)
    · cases expanded
      · exact False.elim (hne rfl)
      · simp only [winner,ite_true] at *
        linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_on_event (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (reverse expanded : Bool) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (hω : (experiment ε hε reverse expanded G hG).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ∈ Icc (0:ℝ) horizon, InCorridorBox (start reverse).val 1 1 (20*ε) (4/5)
      (((experiment ε hε reverse expanded G hG).supportHistory ω).state t))
    (hn : ∀ t ∈ Icc (0:ℝ) horizon, ∀ c,
      |((experiment ε hε reverse expanded G hG).supportHistory ω).driver t.toNNReal c| ≤ ε) :
    let E := experiment ε hε reverse expanded G hG
    E.supportRecord 3 false 1 ω = (horizon,Sum.inl (winner reverse expanded)) ∧
      ∀ t ∈ Icc (0:ℝ) horizon, ∀ i : Fin 12, 2 ≤ i.val → i.val < 10 →
        mindActivity ((E.supportHistory ω).state t) i < E.mind.reads.awarenessBar := by
  let E := experiment ε hε reverse expanded G hG
  let R := E.supportHistory ω
  have hu := test_input ε hε reverse expanded G hG ω hω
  have hx0 := actual_start ε hε reverse expanded G hG ω
  have he (i : Fin 12) : |R.reads.scores false (R.realPath horizon) i-
      referenceScore reverse expanded horizon i| ≤ 6642*ε := by
    rw [actual_output]
    exact score_error hε reverse expanded R rfl hx0 hb hn hu horizon ⟨horizon_pos.le,le_rfl⟩ i
  have hm := comparison_margins hsmall reverse expanded
  have hw : E.mind.reads.outputs (winner reverse expanded) = true := by
    apply (output_iff ε _).mpr
    cases reverse <;> cases expanded <;> simp [winner,favored,opposed]
  have hbar : E.mind.reads.actionBar = (3/10:ℝ) := by
    norm_num [E,experiment,mind,RationalMind.toInstance,data]
  constructor
  · apply TaskPreparations.act_at_release E ω 3 1 horizon (winner reverse expanded)
      (test_release ε hε reverse expanded G hG ω 3) horizon_lt_three.le hw
    · rw [hbar]
      linarith [(abs_le.mp (he (winner reverse expanded))).1,hm.1]
    · intro j hj ho
      have hdiff := hm.2 j ho hj
      linarith [(abs_le.mp (he j)).2,(abs_le.mp (he (winner reverse expanded))).1]
  · intro t ht i hlo hhi
    exact terms_unaware hε reverse expanded R rfl hx0 hb hn hu hsmall t ht i ⟨hlo,hhi⟩

/-- No supplied event, enclosure, value hold, native mark or probability enters this theorem. -/
theorem native_family (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (reverse : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ expanded : Bool,
        let E := experiment ε hε reverse expanded G hG
        E.supportRecord 3 false 0 ω = (0,Sum.inl (favored reverse)) ∧
        E.supportRecord 3 true 0 ω = (0,Sum.inl (favored reverse)) ∧
        E.supportRecord 3 false 1 ω = (horizon,Sum.inl (winner reverse expanded)) ∧
        ∀ t ∈ Icc (0:ℝ) horizon, ∀ i : Fin 12, 2 ≤ i.val → i.val < 10 →
          mindActivity ((E.supportHistory ω).state t) i < E.mind.reads.awarenessBar := by
  obtain ⟨good,hm,hp,hgood⟩ := common_event ε hε hsmall reverse G hG
  refine ⟨good,hm,hp,fun ω hω expanded ↦ ?_⟩
  have hh := hgood ω hω expanded
  have hH (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) : t ∈ Icc (0:ℝ) 3 :=
    ⟨ht.1,ht.2.trans horizon_lt_three.le⟩
  have he := native_on_event ε hε hsmall reverse expanded G hG ω hh.1
    (fun t ht ↦ (hh.2 t (hH t ht)).1) (fun t ht c ↦ ((hh.2 t (hH t ht)).2 c).le)
  exact ⟨first_act ε hε reverse expanded G hG ω 3,
    first_focus ε hε reverse expanded G hG ω 3,he⟩

end
end MindFormal.ContractPresentation
