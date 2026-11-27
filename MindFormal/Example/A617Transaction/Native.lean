import MindFormal.Example.A617Transaction.World
set_option linter.style.header false

/-! The actual native exclusion on one all-horizon event. No quiet focus,
specified winning record, or symmetric solved state is assumed. -/

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem realized_symmetry {ε : ℝ} (hε : 0 < ε) (G : EquationGround Ω (Fin 5))
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      state swap ((run hε G hG ω).state t) = (run hε G hG ω).state t := by
  let S := (data hε G hG).toPhysicalNoiseData
  filter_upwards [physicalBrownian_global_identification S] with ω hi t ht
  let R := run hε G hG ω
  apply global_symmetry R (⟨t,ht⟩ : ℝ≥0) (by rfl) _ _ _ t ⟨ht,le_rfl⟩
  · intro u _
    change state swap ((S.globalData ω).driver u) = (S.globalData ω).driver u
    rw [hi.1 u]
    funext c
    change (∑ j, (constantNoise ε).matrix (coord swap c) j * G.brownian j u ω) =
      ∑ j, (constantNoise ε).matrix c j * G.brownian j u ω
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rcases c with ⟨i,k⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩)) <;> rfl
  · intro u _ i
    change (S.globalData ω).read _ _ (swap i) = (S.globalData ω).read _ _ i
    rw [hi.2.1]
    exact menu_invariant _ i
  · intro u _ i
    exact pulse_invariant R rfl u i

theorem readState_equal {R : PhysicalGlobalData 3 2 Unit (Fin 2)} {t : ℝ}
    (hs : state swap (R.state t) = R.state t) :
    physicalReadState 2 (R.realPath t) = physicalReadState 1 (R.realPath t) := by
  apply Subtype.ext
  apply Prod.ext
  · have h := congrFun hs (.inr (.inl 1))
    exact h
  · funext b a
    exact congrFun hs (.inr (.inr (.inl (1,b,a))))

theorem action_qualified {ε : ℝ} (R : PhysicalGlobalData 3 2 Unit (Fin 2))
    (hread : R.reads = (mind ε).reads) (t : ℝ) (i : Fin 3) (hi : i ≠ 0) :
    0 ≤ R.reads.guards false (R.realPath t) i := by
  have ho := (A595Trade.Exclusion.output_bounds (physicalReadState i (R.realPath t))).1
  change 0 ≤ _
  simp only [hread, PhysicalNativeReads.guards, ContinuousMap.coe_mk,
    Bool.false_eq_true, ite_false, mind, RationalMind.toInstance, base,
    decide_eq_true_eq]
  rw [ite_eq_left hi]
  norm_num only [Rat.cast_one]
  linarith

theorem action_winner {ε : ℝ} (R : PhysicalGlobalData 3 2 Unit (Fin 2))
    (hread : R.reads = (mind ε).reads) {t : ℝ}
    (hs : state swap (R.state t) = R.state t) :
    0 ≤ R.reads.guards false (R.realPath t) 1 ∧
    (∀ j, 0 ≤ R.reads.guards false (R.realPath t) j →
      R.reads.scores false (R.realPath t) j ≤ R.reads.scores false (R.realPath t) 1) ∧
    (∀ j, 0 ≤ R.reads.guards false (R.realPath t) j →
      R.reads.scores false (R.realPath t) j = R.reads.scores false (R.realPath t) 1 →
        (1 : Fin 3) ≤ j) := by
  have h0 : ¬ 0 ≤ R.reads.guards false (R.realPath t) 0 := by
    simp [hread, PhysicalNativeReads.guards, mind, RationalMind.toInstance, base]
  have he : R.reads.scores false (R.realPath t) 2 =
      R.reads.scores false (R.realPath t) 1 := by
    change R.reads.output (physicalReadState 2 (R.realPath t)) =
      R.reads.output (physicalReadState 1 (R.realPath t))
    rw [readState_equal hs]
  refine ⟨action_qualified R hread t 1 (by decide), ?_, ?_⟩
  · intro j hj
    fin_cases j
    · exact False.elim (h0 hj)
    · exact le_rfl
    · exact he.le
  · intro j hj _
    fin_cases j
    · exact False.elim (h0 hj)
    · exact le_rfl
    · decide

theorem action_label {ε : ℝ} (R : PhysicalGlobalData 3 2 Unit (Fin 2))
    (hread : R.reads = (mind ε).reads) (H : ℝ) (j : ℕ) (t : ℝ) (i : Fin 3)
    (hs : state swap (R.state t) = R.state t)
    (he : ((R.native H false).search j).event = some (t, i)) : i=1 := by
  have hw := action_winner R hread hs
  have ha := ((R.native H false).search j).attained t i he
  have hmax := ((R.native H false).search j).maximal t i he 1 hw.1
  have hi := hw.2.1 i ha.2.2
  have heq := le_antisymm hi hmax
  exact le_antisymm (((R.native H false).search j).priority t i he 1 hw.1 heq.symm)
    (hw.2.2 i ha.2.2 heq)

end
end MindFormal.A617Transaction.Symmetric
