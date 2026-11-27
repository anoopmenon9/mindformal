import MindFormal.Run.Ground

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}

def addWorld (I : EquationInstance N n T Λ J) (G : EquationGround Ω J)
    (W V : ConstructedWorld I G) : ConstructedWorld I G where
  world := fun t h ω ↦ W.world t h ω + V.world t h ω
  causal := {
    joint := W.causal.joint.add V.causal.joint
    history_progressive := fun H ↦ (W.causal.history_progressive H).add
      (V.causal.history_progressive H)
    common_bound := by
      filter_upwards [W.causal.common_bound, V.causal.common_bound] with ω hW hV
      intro h hh H hH
      obtain ⟨U, hU, hWU⟩ := hW h hh H hH
      obtain ⟨R, hR, hVR⟩ := hV h hh H hH
      exact ⟨U + R, add_nonneg hU hR, fun t ht ↦
        (norm_add_le _ _).trans (add_le_add (hWU t ht) (hVR t ht))⟩ }
  nonnegative := fun ω h hh t ht ↦ add_nonneg
    (W.nonnegative ω h hh t ht) (V.nonnegative ω h hh t ht)
  off_sensed := fun ω h hh t ht i hi ↦ by
    change W.world _ _ _ i + V.world _ _ _ i = 0
    rw [show W.world _ _ _ i = 0 from W.off_sensed ω h hh t ht i hi,
      show V.world _ _ _ i = 0 from V.off_sensed ω h hh t ht i hi]
    simp

/-- Bounded received pulse after every chronological act. The native
refractory clock controls overlap; the read itself is bounded for every
finite chronological code, including codes without that extra spacing. -/
def pulseReturn (ports : Finset (Fin N)) (ε θ t : ℝ)
    (h : FiniteActionHistory (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ ports ∧ ∃ k a, (h.val k).2 = Sum.inl a ∧ t < (h.val k).1 + θ / 2
  then ε else 0

theorem pulseReturn_measurable (ports : Finset (Fin N)) (ε θ : ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
      pulseReturn ports ε θ p.1 (actionPast p.1 p.2)) := by
  have he (t : ℝ) (h : FiniteActionHistory (Fin N)) :
      (∃ k a, ((actionPast t h).val k).2 = Sum.inl a ∧
        t < ((actionPast t h).val k).1 + θ / 2) ↔
      ∃ k a, (h.val k).2 = Sum.inl a ∧ (h.val k).1 < t ∧ t < (h.val k).1 + θ / 2 := by
    constructor
    · rintro ⟨k, a, ha, ht⟩
      dsimp only [actionPast] at ha ht
      split_ifs at ha ht with hk
      · exact ⟨k, a, ha, hk, ht⟩
      · simp [emptyActionSlot] at ha
    · rintro ⟨k, a, ha, hk, ht⟩
      exact ⟨k, a, by simpa only [actionPast, ite_eq_left hk] using ha,
        by simpa only [actionPast, ite_eq_left hk] using ht⟩
  have hset : MeasurableSet {p : ℝ × FiniteActionHistory (Fin N) |
      ∃ k a, (p.2.val k).2 = Sum.inl a ∧ (p.2.val k).1 < p.1 ∧
        p.1 < (p.2.val k).1 + θ / 2} := by
    simp_rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    apply MeasurableSet.iUnion
    intro a
    have hk : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦ p.2.val k) :=
      (measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)
    have hl : MeasurableSet {p : ℝ × FiniteActionHistory (Fin N) |
        (p.2.val k).2 = Sum.inl a} := by
      convert hk.snd ((measurableSet_singleton a).inl_image (β := Unit)) using 1
      ext p
      simp
    exact hl.inter
      ((measurableSet_lt hk.fst measurable_fst).inter
        (measurableSet_lt measurable_fst (hk.fst.add_const _)))
  apply Measurable.of_eval
  intro i
  simp only [pulseReturn, he]
  by_cases hi : i ∈ ports
  · simpa only [hi, true_and] using measurable_const.ite hset measurable_const
  · simp only [hi, false_and, ite_false]
    exact measurable_const

theorem pulseReturn_bounds (ports : Finset (Fin N)) {ε : ℝ} (hε : 0 ≤ ε)
    (θ t : ℝ) (h : FiniteActionHistory (Fin N)) :
    (∀ i, 0 ≤ pulseReturn ports ε θ t h i ∧ pulseReturn ports ε θ t h i ≤ ε) ∧
      ‖pulseReturn ports ε θ t h‖ ≤ ε := by
  have hb (i) : 0 ≤ pulseReturn ports ε θ t h i ∧ pulseReturn ports ε θ t h i ≤ ε := by
    dsimp [pulseReturn]
    split_ifs <;> simp_all
  exact ⟨hb, (pi_norm_le_iff_of_nonneg hε).2 fun i ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hb i).1] using (hb i).2⟩

def returnWorld (I : EquationInstance N n T Λ J) (G : EquationGround Ω J)
    (ports : Finset (Fin N)) (hs : ports ⊆ I.sensed) {ε : ℝ} (hε : 0 ≤ ε) (θ : ℝ) :
    ConstructedWorld I G where
  world := fun t h _ ↦ pulseReturn ports ε θ t h
  causal := {
    joint := (pulseReturn_measurable ports ε θ).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (pulseReturn_measurable ports ε θ).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := .of_forall fun _ _ _ _ _ ↦
      ⟨ε, hε, fun _ _ ↦ (pulseReturn_bounds ports hε _ _ _).2⟩ }
  nonnegative := fun _ _ _ _ _ i ↦ (pulseReturn_bounds ports hε _ _ _).1 i |>.1
  off_sensed := fun _ _ _ _ _ i hi ↦ by
    dsimp only [strictPastInput, pulseReturn]
    rw [ite_eq_right (fun h ↦ hi (hs h.1))]

end
end MindFormal.A617Choice
