import MindFormal.Run.HomogeneousActWorld

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n K : ℕ} {T Λ J : Type*}

def finiteMenuRead (menu : Fin K → Fin N → ℝ)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (t : ℝ) (h : FiniteActionHistory (Fin N)) : Fin N → ℝ := menu (select t h)

theorem finiteMenuRead_measurable (menu : Fin K → Fin N → ℝ)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (hs : Measurable (Function.uncurry select)) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
      finiteMenuRead menu select p.1 (actionPast p.1 p.2)) :=
  (measurable_of_finite menu).comp
    (hs.comp (measurable_fst.prodMk actionPast_measurable))

theorem finiteMenuRead_bound (menu : Fin K → Fin N → ℝ)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (t : ℝ) (h : FiniteActionHistory (Fin N)) :
    ‖finiteMenuRead menu select t h‖ ≤ ∑ k, ‖menu k‖ :=
  Finset.single_le_sum (fun k _ ↦ norm_nonneg (menu k)) (Finset.mem_univ _)

/-- A primitive finite input menu gives a causal constructed world for any
admitted instance. Its bound covers wrong records and all times as well. -/
def finiteMenuWorld (I : EquationInstance N n T Λ J) (G : EquationGround Ω J)
    (hfull : ∀ i, i ∈ I.sensed) (menu : Fin K → Fin N → ℝ) (hm : ∀ k, 0 ≤ menu k)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (hs : Measurable (Function.uncurry select)) : ConstructedWorld I G where
  world := fun t h _ ↦ finiteMenuRead menu select t h
  causal := {
    joint := (finiteMenuRead_measurable menu select hs).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (finiteMenuRead_measurable menu select hs).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨∑ k, ‖menu k‖, Finset.sum_nonneg (fun k _ ↦ norm_nonneg (menu k)),
        fun t _ ↦ finiteMenuRead_bound menu select t (actionPast t h)⟩ }
  nonnegative := fun _ h _ t _ ↦ hm (select t (actionPast t h))
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (hfull i))

end
end MindFormal.A617PaperConsumers
