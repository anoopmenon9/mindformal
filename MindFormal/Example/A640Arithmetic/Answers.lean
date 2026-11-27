import MindFormal.Example.A640Arithmetic.Ordinary
import MindFormal.Example.A640Arithmetic.Margins

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic
noncomputable section
open Set MeasureTheory TaskPreparations
variable {Ω : Type*} [MeasurableSpace Ω]

theorem ordinary_first_answer (strength bar : ℚ) (hs : (strength:ℝ) ∈ Icc (0:ℝ) (3/2))
    (χ : ℝ) (hχ : χ ∈ Icc (0:ℝ) (1/7))
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)
    (w : Fin 8) (hw : w=3 ∨ w=4) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 10)
    (hqual : (bar:ℝ)+1/1000000 < checkingRef strength χ u w)
    (hrival : ∀ t ∈ Icc (0:ℝ) u, ∀ j : Fin 8, j≠w → (j=3 ∨ j=4) →
      checkingRef strength χ t j < (bar:ℝ)-1/1000000) :
    let E := ordinaryExperiment strength bar χ hχ G hG
    ∃ good : Set Ω, MeasurableSet good ∧ 1-fullFailure 8 ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∃ t ∈ Icc (0:ℝ) u, E.supportRecord 10 false 0 ω=(t,Sum.inl w) := by
  obtain ⟨good,hm,hp,hg⟩ := ordinary_event strength bar hs χ hχ G hG
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  let E := ordinaryExperiment strength bar χ hχ G hG
  have hb : E.mind.reads.actionBar=(bar:ℝ) := rfl
  apply first_act_by_margins E ω 10 u hu w (checkingRef strength χ)
  · rcases hw with rfl|rfl <;> rfl
  · intro t ht
    exact ((hg ω hω).2 t ⟨ht.1,ht.2.trans hu.2⟩).2
  · rw [hb]
    exact hqual
  · intro t ht j hj ho
    change (j == 3 || j == 4)=true at ho
    simp only [Bool.or_eq_true,beq_iff_eq] at ho
    rw [hb]
    exact hrival t ht j hj ho

theorem ordinary_answer_probability (strength bar : ℚ) (hs : (strength:ℝ) ∈ Icc (0:ℝ) (3/2))
    (χ : ℝ) (hχ : χ ∈ Icc (0:ℝ) (1/7))
    (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)
    (w : Fin 8) (hw : w=3 ∨ w=4) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 10)
    (hqual : (bar:ℝ)+1/1000000 < checkingRef strength χ u w)
    (hrival : ∀ t ∈ Icc (0:ℝ) u, ∀ j : Fin 8, j≠w → (j=3 ∨ j=4) →
      checkingRef strength χ t j < (bar:ℝ)-1/1000000) :
    let E := ordinaryExperiment strength bar χ hχ G hG
    1-fullFailure 8 ≤ G.μ.real {ω | (E.supportRecord 10 false 0 ω).2=Sum.inl w} := by
  let := G.probability
  obtain ⟨good,_,hp,hg⟩ := ordinary_first_answer strength bar hs χ hχ G hG w hw u hu hqual hrival
  apply hp.trans (measureReal_mono (μ:=G.μ) ?_)
  intro ω hω
  obtain ⟨t,_,ht⟩ := hg ω hω
  exact congrArg Prod.snd ht

end
end MindFormal.A640Arithmetic
