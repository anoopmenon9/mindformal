import MindFormal.Example.ResponsiveSearch.Mind
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.SupportHistory

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Two separate D10 mechanisms on the original strict-past history: a received
F0 reply draw at a fixed delay, and a deterministic first-act timestamp test. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- Before return, useful return, competing return; u_j remains one. -/
def presentation (k : Fin 3) : Fin 3 → ℝ :=
  if k = 0 then ![0,1,0] else if k = 1 then ![4,1,0] else ![0,1,4]

theorem presentation_nonnegative (k : Fin 3) : 0 ≤ presentation k := by
  intro i
  fin_cases k <;> fin_cases i <;> norm_num [presentation]

theorem presentation_bound (k : Fin 3) : ‖presentation k‖ ≤ 4 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  fin_cases k <;> fin_cases i <;> norm_num [presentation]

/-- Only slot zero (the first action) triggers this retained returned presentation. -/
def delayedSelect (delay : ℝ) (loss useful : Bool) (t : ℝ)
    (h : FiniteActionHistory (Fin 3)) : Fin 3 :=
  if (h.val 0).2 = Sum.inl 1 ∧ (h.val 0).1+delay ≤ t
  then if useful then 1 else 2
  else if loss then 1 else 0

theorem delayedSelect_measurable (delay : ℝ) (loss useful : Bool) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦
      delayedSelect delay loss useful p.1 p.2) := by
  have hh : Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦ p.2.val 0) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_eq_fun hh.snd measurable_const).inter
    (measurableSet_le (hh.fst.add_const delay) measurable_fst)

/-- The second world contains no random reply draw: the native first timestamp decides. -/
def discontinuousSelect (tstar t : ℝ) (h : FiniteActionHistory (Fin 3)) : Fin 3 :=
  if (1/4:ℝ) ≤ t ∧ (h.val 0).2 = Sum.inl 1
  then if (h.val 0).1 < tstar then 1 else 2
  else 0

theorem discontinuousSelect_measurable (tstar : ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦ discontinuousSelect tstar p.1 p.2) := by
  have hh : Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦ p.2.val 0) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)
  apply Measurable.ite _ (Measurable.ite _ measurable_const measurable_const) measurable_const
  · exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_eq_fun hh.snd measurable_const)
  · exact measurableSet_lt hh.fst measurable_const

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A constructor over the existing world, for two declared strict-past stream rules
and one F0 response draw. Setting the two rules equal gives a deterministic world. -/
def world (χ : ℝ) (a : ℚ) (G : EquationGround Ω Coord)
    (select : Bool → ℝ → FiniteActionHistory (Fin 3) → Fin 3)
    (hs : ∀ b, Measurable (Function.uncurry (select b)))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :
    ConstructedWorld (mind χ a) G := by
  have hm (b : Bool) : Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦
      presentation (select b p.1 (actionPast p.1 p.2))) :=
    (measurable_of_finite presentation).comp
      ((hs b).comp (measurable_fst.prodMk actionPast_measurable))
  have hr : Measurable (fun p : (ℝ × FiniteActionHistory (Fin 3)) × Bool ↦
      presentation (select p.2 p.1.1 (actionPast p.1.1 p.1.2))) := by
    apply measurable_from_prod_countable_left
    intro b
    exact hm b
  refine {
    world := fun t h ω ↦ presentation (select (draw ω) t h)
    causal := { joint := ?_, history_progressive := ?_, common_bound := ?_ }
    nonnegative := fun _ _ _ _ _ ↦ presentation_nonnegative _
    off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i)) }
  · exact hr.comp (((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
      (measurable_subtype_coe.comp measurable_fst.snd)).prodMk
        ((hd.mono (G.filtration.le 0) le_rfl).comp measurable_snd))
  · intro H
    exact hr.comp (((measurable_coe_nnreal_real.comp
      (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd)).prodMk
          ((hd.mono (G.filtration.mono (show (0:ℝ≥0) ≤ H from zero_le)) le_rfl).comp
            measurable_snd))
  · exact Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨4,by norm_num,fun _ _ ↦ presentation_bound _⟩

/-- The source random/deterministic useful-or-competing delayed-return family. -/
def delayedWorld (χ : ℝ) (G : EquationGround Ω Coord) (delay : ℝ)
    (loss : Bool) (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :=
  world χ (1/4) G (fun b ↦ delayedSelect delay loss b)
    (fun b ↦ delayedSelect_measurable delay loss b) draw hd

/-- The separately deterministic discontinuous world has no reply coin. -/
def discontinuousWorld (χ : ℝ) (a : ℚ) (G : EquationGround Ω Coord) (tstar : ℝ) :=
  world χ a G (fun _ ↦ discontinuousSelect tstar)
    (fun _ ↦ discontinuousSelect_measurable tstar) (fun _ ↦ false) measurable_const

/-- Original StateExperiment, complete admission and source preparation; truncation
fields do not cap the global own-noise path. -/
def experiment (χ : ℝ) (hχ : 0 < χ) (a : ℚ) (xj : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind χ a) G) : StateExperiment Ω 3 2 Unit Unit Coord where
  mind := mind χ a
  admission := admission hχ a
  ground := G
  completed := hG
  world := W
  start := ⟨fun _ ↦ start xj,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1
  radius := 2
  radius_pos := by norm_num
  inputBound := 4
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ χ
  bound_pos := fun _ ↦ hχ
  amp_bound := by
    intro c z _ _ _
    simp only [amplitude_eq]
    rcases c with c | (c | (c | c)) <;> simp [sq_nonneg]

end
end MindFormal.ResponsiveSearch
