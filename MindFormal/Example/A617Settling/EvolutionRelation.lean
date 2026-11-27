import MindFormal.Example.A617Settling.Relation
import MindFormal.Run.A617Settling.Evolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Estimates of the installed physical equations, including residual starts. -/
namespace MindFormal.A617Settling.Evolution
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

theorem relationDamping_integrable (ε : ℝ) (R : Evolution 1 2 Unit Unit)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ relationDamping ε (R.input t) (R.state t)) volume a b := by
  let H : ℝ≥0 := ⟨b + 1, by linarith⟩
  obtain ⟨u, hu, he⟩ := R.input_version H
  have hb := relationDamping_path_integrable ε u hu R.realPath a b
  apply hb.congr
  intro t ht
  rw [uIoc_of_le hab] at ht
  dsimp only
  rw [← he ⟨ha.trans ht.1.le, by change t < b + 1; linarith [ht.2]⟩]
  rfl

theorem relationSource_integrable (ε : ℝ) (R : Evolution 1 2 Unit Unit)
    (hR : R.data = coefficients ε) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ relationSource ε (R.input t) (R.pulse t) (R.state t))
      volume a b := by
  have hi := R.drift_coordinate_integrable (.inl (0, 0)) ha hab
  rw [hR] at hi
  have hd := (relationDamping_integrable ε R ha hab).mul_continuousOn
    ((continuous_apply (.inl (0, 0))).comp R.state.continuous).continuousOn
  apply (hi.add hd).congr
  intro t _
  dsimp only
  change mindRelation (assembledDrift (coefficients ε) (R.input t) (R.pulse t)
    (R.state t)) 0 0 + relationDamping ε (R.input t) (R.state t) * relation (R.state t) = _
  rw [relation_writer]
  ring

theorem relation_increment (ε : ℝ) (R : Evolution 1 2 Unit Unit)
    (hR : R.data = coefficients ε) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    relation (R.state t) - relation (R.state s) =
      (∫ u in s..t, relationSource ε (R.input u) (R.pulse u) (R.state u) -
        relationDamping ε (R.input u) (R.state u) * relation (R.state u)) +
      (R.driver t.toNNReal (.inl (0, 0)) - R.driver s.toNNReal (.inl (0, 0))) := by
  have he := R.increment (.inl (0, 0)) rfl hs hst
  rw [hR] at he
  change relation (R.state t) - relation (R.state s) =
    (∫ u in s..t, mindRelation
      (assembledDrift (coefficients ε) (R.input u) (R.pulse u) (R.state u)) 0 0) +
      (R.driver t.toNNReal (.inl (0, 0)) - R.driver s.toNNReal (.inl (0, 0))) at he
  simp_rw [relation_writer] at he
  exact he

theorem relation_block_bound (ε : ℝ) (R : Evolution 1 2 Unit Unit)
    (hR : R.data = coefficients ε) (s : ℝ) (hs : 0 ≤ s) (T : ℝ≥0)
    {K : ℝ} (hK : 0 ≤ K)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) T,
      |R.driver (s + t).toNNReal (.inl (0, 0)) - R.driver s.toNNReal (.inl (0, 0))| ≤ K) :
    |relation (R.state (s + T))| ≤
      |relation (R.state s)| /
        forwardFactor (fun t ↦ relationDamping ε (R.input (s + t)) (R.state (s + t))) T +
      3 * T + (1 - 1 /
        forwardFactor (fun t ↦ relationDamping ε (R.input (s + t)) (R.state (s + t))) T) +
      2 * K := by
  let d := fun t ↦ relationDamping ε (R.input (s + t)) (R.state (s + t))
  let b := fun t ↦ relationSource ε (R.input (s + t)) (R.pulse (s + t)) (R.state (s + t))
  let Z := fun t ↦ relation (R.state (s + t))
  let N := fun t : ℝ ↦ R.driver (s + t).toNNReal (.inl (0, 0))
  have hst : s ≤ s + T := le_add_of_nonneg_right T.coe_nonneg
  have hd : IntervalIntegrable d volume 0 T := by
    simpa only [sub_self, add_sub_cancel_left] using
      (relationDamping_integrable ε R hs hst).comp_add_left s
  have hb : IntervalIntegrable b volume 0 T := by
    simpa only [sub_self, add_sub_cancel_left] using
      (relationSource_integrable ε R hR hs hst).comp_add_left s
  have hZ : Continuous Z := by unfold Z relation mindRelation; fun_prop
  have hN : Continuous N := by unfold N; fun_prop
  have heq : ∀ t ∈ Icc (0 : ℝ) T,
      Z t = Z 0 + (∫ u in (0 : ℝ)..t, b u - d u * Z u) + (N t - N 0) := by
    intro t ht
    have he := relation_increment ε R hR hs (le_add_of_nonneg_right ht.1)
    have hi := intervalIntegral.integral_comp_add_left
      (fun u ↦ relationSource ε (R.input u) (R.pulse u) (R.state u) -
        relationDamping ε (R.input u) (R.state u) * relation (R.state u)) s
      (a := 0) (b := t)
    simp only [add_zero] at hi
    dsimp only [Z, N, b, d]
    simp only [add_zero]
    rw [hi]
    linarith only [he]
  have hh := block_bound T d b Z N hd hb hZ hN heq (b0 := 3) (b1 := 1)
    (by norm_num) hK
    (fun t _ ↦ (relationDamping_envelope ε _ (R.realPath (s + t))).1)
    (fun t _ ↦ by
      have hr := relation_bounds ε (R.input (s + t)) (R.pulse (s + t))
        (R.realPath (s + t)) (R.input_nonneg _ 0) (R.pulse_mem _ 0)
      have hb0 : 0 ≤ b t := hr.2.1
      have hb1 : b t ≤ 3 + d t := hr.2.2
      simpa only [abs_of_nonneg hb0, one_mul] using hb1)
    (fun t ht ↦ by simpa only [N, add_zero] using hnoise t ht)
  simpa only [Z, d, add_zero, one_mul] using hh

end
end MindFormal.A617Settling.Evolution
