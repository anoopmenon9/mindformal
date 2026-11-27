import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.NativeRecordSpace
import MindFormal.Run.Ground

set_option linter.style.header false

/-! A bounded physical return reads the complete strict-past native record.
The ordinary presentation is unchanged through the answer deadline. -/
namespace MindFormal.ConditionalRoutes
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N : ℕ}

def windowLabel (L U : ℝ) (w : Fin N) (h : FiniteActionHistory (Fin N)) : Prop :=
  ∃ k, (h.val k).1 ∈ Icc L U ∧ (h.val k).2 = Sum.inl w

theorem windowLabel_measurable (L U : ℝ) (w : Fin N) :
    MeasurableSet {h : FiniteActionHistory (Fin N) | windowLabel L U w h} := by
  unfold windowLabel
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hk : Measurable (fun h : FiniteActionHistory (Fin N) ↦ h.val k) :=
    (measurable_pi_apply k).comp measurable_subtype_coe
  exact (measurableSet_Icc.preimage hk.fst).inter
    ((measurableSet_singleton (Sum.inl w)).preimage hk.snd)

/-- Both answer labels have physical consequences. A return records both
if both occurred, without choosing a winner on the world's behalf. -/
def answerObservation (L U : ℝ) (yes no : Fin N)
    (h : FiniteActionHistory (Fin N)) : ℝ :=
  (if windowLabel L U yes h then 1 else 0) +
    (if windowLabel L U no h then 2 else 0)

theorem answerObservation_measurable (L U : ℝ) (yes no : Fin N) :
    Measurable (answerObservation L U yes no) :=
  (Measurable.ite (windowLabel_measurable L U yes) measurable_const measurable_const).add
    (Measurable.ite (windowLabel_measurable L U no) measurable_const measurable_const)

theorem answerObservation_bounds (L U : ℝ) (yes no : Fin N)
    (h : FiniteActionHistory (Fin N)) :
    0 ≤ answerObservation L U yes no h ∧ answerObservation L U yes no h ≤ 3 := by
  unfold answerObservation
  split_ifs <;> norm_num

def received (presentation : ℝ → Fin N → ℝ) (L U scale : ℝ)
    (yes no port : Fin N) (p : ℝ × FiniteActionHistory (Fin N)) (i : Fin N) : ℝ :=
  presentation p.1 i + if U < p.1 ∧ i = port then
    scale * answerObservation L U yes no p.2 else 0

theorem received_measurable {presentation : ℝ → Fin N → ℝ}
    (hp : Measurable presentation) (L U scale : ℝ) (yes no port : Fin N) :
    Measurable (received presentation L U scale yes no port) := by
  apply Measurable.of_eval
  intro i
  have hleft := ((measurable_pi_apply i).comp hp).comp
    (measurable_fst : Measurable (Prod.fst : ℝ × FiniteActionHistory (Fin N) → ℝ))
  have hpred : MeasurableSet {p : ℝ × FiniteActionHistory (Fin N) | U < p.1 ∧ i = port} := by
    by_cases hi : i = port
    · simpa only [hi,and_true] using
        (measurableSet_lt measurable_const
          (measurable_fst : Measurable (Prod.fst : ℝ × FiniteActionHistory (Fin N) → ℝ)))
    · simp only [hi,and_false,ofPred_false]
      exact MeasurableSet.empty
  exact hleft.add (Measurable.ite hpred
    ((answerObservation_measurable L U yes no).comp measurable_snd |>.const_mul scale)
    measurable_const)

theorem received_bounds {presentation : ℝ → Fin N → ℝ} {scale cap : ℝ}
    (hp : ∀ t i, 0 ≤ presentation t i ∧ presentation t i ≤ cap)
    (hs : 0 ≤ scale) (L U : ℝ) (yes no port : Fin N)
    (p : ℝ × FiniteActionHistory (Fin N)) (i : Fin N) :
    0 ≤ received presentation L U scale yes no port p i ∧
      received presentation L U scale yes no port p i ≤ cap + 3 * scale := by
  have ho := answerObservation_bounds L U yes no p.2
  have hpi := hp p.1 i
  unfold received
  split_ifs <;> constructor <;> nlinarith

theorem received_before_deadline (presentation : ℝ → Fin N → ℝ)
    (L U scale : ℝ) (yes no port : Fin N) (t : ℝ)
    (ht : t ≤ U) (h : FiniteActionHistory (Fin N)) :
    received presentation L U scale yes no port (t,h) = presentation t := by
  funext i
  simp [received,not_lt.mpr ht]

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- D10 admission holds for every finite history. The solver itself takes
the strict-past restriction, so no successful response is supplied. -/
def world (I : EquationInstance N n T Λ J) (G : EquationGround Ω J)
    (sensed : I.sensed = Finset.univ)
    (presentation : ℝ → Fin N → ℝ) (hp : Measurable presentation)
    (L U scale cap : ℝ) (yes no port : Fin N) (hs : 0 ≤ scale) (hcap : 0 ≤ cap)
    (hpres : ∀ t i, 0 ≤ presentation t i ∧ presentation t i ≤ cap) :
    ConstructedWorld I G where
  world := fun t h _ ↦ received presentation L U scale yes no port (t,h)
  causal := {
    joint := (received_measurable hp L U scale yes no port).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
            (measurable_subtype_coe.comp measurable_fst.snd))))
    history_progressive := fun _ ↦ (received_measurable hp L U scale yes no port).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (actionPast_measurable.comp
          ((measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd))))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨cap + 3*scale, by positivity, fun t _ ↦
        (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ cap+3*scale)).mpr fun i ↦ by
          change ‖received presentation L U scale yes no port (t,actionPast t h) i‖ ≤ _
          rw [Real.norm_eq_abs,abs_of_nonneg (received_bounds hpres hs L U yes no port _ i).1]
          exact (received_bounds hpres hs L U yes no port _ i).2⟩ }
  nonnegative := fun _ h _ t _ i ↦
    (received_bounds hpres hs L U yes no port (t,actionPast t h) i).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (sensed.symm ▸ Finset.mem_univ i))

end
end MindFormal.ConditionalRoutes
