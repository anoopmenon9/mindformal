import MindFormal.Example.SharedNoiseOptimizer.FirstAct
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.19 OC18--19: the exact equalities and strict inequalities asserted
at each time up to the actual first action. Values retain the positive gap;
all four relations, not merely simultaneous-permutation pairs, are equated. -/
def InvariantAt (P : Parameters) (s : PhysicalState 2 1 Unit Unit) : Prop :=
  mindActivity s.val 0 = mindActivity s.val 1 ∧
    mindTrace s.val 0 = mindTrace s.val 1 ∧
    (∀ i j, mindRelation s.val i j = mindRelation s.val 0 0) ∧
    mindValue s.val 0 0 () - mindValue s.val 1 0 () = P.Δ ∧
    mindValue s.val 1 0 () < mindValue s.val 0 0 () ∧
    score P.c₀ (physicalReadState 1 s) < score P.c₀ (physicalReadState 0 s)

/-- 03.19 OC18--19: the solved diagonal and III gap give the source's
strict optimizer and score order by the actual tanh read. -/
theorem invariant_of_diagonal (P : Parameters) (s : PhysicalState 2 1 Unit Unit)
    (hd : diagonal s.val = s.val)
    (hv : mindValue s.val 0 0 () - mindValue s.val 1 0 () = P.Δ) : InvariantAt P s := by
  have hx : mindActivity s.val 0 = mindActivity s.val 1 :=
    congrFun hd (.inr (.inl 1))
  have hr : mindTrace s.val 0 = mindTrace s.val 1 := by
    funext l
    exact congrFun hd (.inr (.inr (.inr (1, l))))
  have hW (i j : Fin 2) : mindRelation s.val i j = mindRelation s.val 0 0 :=
    (congrFun hd (.inl (i, j))).symm
  have hvg : mindValue s.val 1 0 () < mindValue s.val 0 0 () := by linarith [P.Δ_pos]
  exact ⟨hx, hr, hW, hv, hvg, score_strict P.c₀_pos hx hvg⟩

set_option maxHeartbeats 1000000 in
-- The wrapper unfolds the native coupled prefix and original admitted physical fields.
/-- 03.19 OC18--19: on ONE original-ground event, the actual native run
has the exact diagonal equalities and positive value/score gap through every
finite first action. Native focus exclusion proves its empty strict past;
causal fixed-history uniqueness transfers the independently derived quiet
invariants. No actual symmetry, quiet schedule or value gap is supplied. -/
theorem ae_first_invariants (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ (H : ℝ≥0) t i,
      (((global P G hG ω).native H false).search 0).event = some (t, i) →
        ∀ s ∈ Icc 0 t, InvariantAt P ((global P G hG ω).realPath s) := by
  filter_upwards [ae_fields P G hG] with ω hω H t i he
  let K := global P G hG ω
  let D := K.toFinite H
  let F := D.flow
  let h := D.coupledHistory
  have hh := physical_coupled_history_spec D
  have ht := ((K.native H false).search 0).attained t i he
  rw [(K.native H false).initial_release] at ht
  have hbefore : ∀ c k s j, ((F.schedule h c).search k).event = some (s, j) → t ≤ s := by
    intro c k s j hs
    have hsK : ((K.native H c).search k).event = some (s, j) := by
      rw [physicalGlobal_native_event]
      exact hs
    cases c
    · exact first_event_le (K.native H false) he hsK
    · exact (focus_after_action P G hG ω H t i he k s j hsK).le
  have hpath : ∀ s : HorizonTime H, s ≤ t →
      F.path h s = F.path (AccessibleOutcome.emptyClocks 2) s := by
    apply F.causal h (AccessibleOutcome.emptyClocks 2) ⟨t, ht.1, ht.2.1⟩
    intro c
    rw [hh c]
    exact AccessibleOutcome.past_empty _ (hbefore c)
  have hu : ∀ s ∈ Icc 0 (H : ℝ),
      D.world.input (emptyHistory (Fin 2)) s = fun _ ↦ P.input := by
    intro s _hs
    change K.read (max s 0) (actionPast (max s 0) (emptyHistory (Fin 2))) = _
    exact hω.2 _ _
  have hw : diagonalPath D.driver = D.driver := by
    ext s c
    have hs₀ : 0 ≤ (s : ℝ) := s.property.1
    change diagonal (K.driver ⟨s, hs₀⟩) c = K.driver ⟨s, hs₀⟩ c
    erw [hω.1]
    exact congrFun (diagonal_loading P G _ ω) c
  have hv : ∀ s, D.driver s (.inr (.inr (.inl (0, 0, ())))) =
      D.driver s (.inr (.inr (.inl (1, 0, ())))) := by
    intro s
    have hs₀ : 0 ≤ (s : ℝ) := s.property.1
    change K.driver ⟨s, hs₀⟩ _ = K.driver ⟨s, hs₀⟩ _
    erw [hω.1]
    simp [loading_formula, mindFloor, source, loading]
  have hdiag := quiet_diagonal P D rfl rfl hu hw
  have hgap := quiet_value_gap P D rfl rfl hu hw hv
  intro s hs
  let a : HorizonTime H := ⟨s, hs.1, hs.2.trans ht.2.1⟩
  have hstate : K.state s = D.response (AccessibleOutcome.emptyClocks 2) a := by
    rw [physicalGlobal_state_eq K H s a.property]
    change (D.response D.coupledHistory).IccExtend H.coe_nonneg s = _
    erw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg s =
        D.response D.coupledHistory a from
          Set.IccExtend_val H.coe_nonneg (D.response D.coupledHistory) a]
    exact congrArg Subtype.val (hpath a hs.2)
  apply invariant_of_diagonal P
  · change diagonal (K.state s) = K.state s
    rw [hstate]
    exact hdiag a
  · change mindValue (K.state s) 0 0 () - mindValue (K.state s) 1 0 () = P.Δ
    rw [hstate]
    exact hgap a

/-- 03.19 OC19: on the same original-ground event, every positive finite
first native action is H (label zero), and H is uniquely more valuable through
it. Existence of that finite action is proved separately from convolution
trials; this conditional helper does not assert certainty by itself. -/
theorem ae_first_label (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ (H : ℝ≥0) t i,
      (((global P G hG ω).native H false).search 0).event = some (t, i) →
        i = 0 ∧ 0 < t ∧
          ∀ s ∈ Icc 0 t, InvariantAt P ((global P G hG ω).realPath s) := by
  filter_upwards [ae_first_invariants P G hG] with ω hω H t i he
  have ht := first_action_positive P G hG ω H t i he
  refine ⟨?_, ht, hω H t i he⟩
  by_contra hn
  have hi : i = 1 := by omega
  subst i
  have hs := hω H t 1 he t ⟨ht.le, le_rfl⟩
  have hq := (((global P G hG ω).native H false).search 0).attained t 1 he |>.2.2
  have hn := guard_nonpos_first ((global P G hG ω).native H false)
    (global_initial_guard P G hG ω) he 0
  change 0 ≤ score P.c₀ (physicalReadState 1 ((global P G hG ω).realPath t)) - P.ω at hq
  change score P.c₀ (physicalReadState 0 ((global P G hG ω).realPath t)) - P.ω ≤ 0 at hn
  linarith [hs.2.2.2.2.2]

end
end MindFormal.SharedNoiseOptimizer
