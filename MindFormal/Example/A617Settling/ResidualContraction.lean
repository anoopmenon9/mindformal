import MindFormal.Example.A617Settling.ResidualPredictable
import MindFormal.Run.A617Settling.Member
import MindFormal.Tools.A617Settling.BlockEvent
import Mathlib.MeasureTheory.Integral.Prod
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! ST10 on the actual original-noise finite-population run. The fresh
event is obtained from that member's original activity coordinate. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def relationBlockDose (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (prep : A595Continuing.GroupState A) (a : A) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t in (0 : ℝ)..4, relationDamping ε
    ((native ε hε G complete prep a ω).input (s + t))
    ((native ε hε G complete prep a ω).state (s + t))

def valueBlockDose (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (prep : A595Continuing.GroupState A) (a : A) (s : ℝ≥0) (η : ℝ) (ω : Ω) : ℝ :=
  ∫ t in (0 : ℝ)..4,
    valueDamping η ((native ε hε G complete prep a ω).state (s + t))

theorem relationBlockDose_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (prep : A595Continuing.GroupState A) (a : A) (s : ℝ≥0) :
    Measurable (relationBlockDose ε hε G complete prep a s) := by
  have hshift : Measurable (fun p : ℝ × Ω ↦ ((s : ℝ) + p.1, p.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  let H : ℝ≥0 := s + 5
  have hu := (finiteInput_joint ε hε G complete prep a H).comp hshift
  have hx := (native_path_joint ε hε G complete prep a).comp hshift
  have hm : Measurable (fun p : ℝ × Ω ↦ relationDamping ε
      (finiteInput ε hε G complete prep a H (s + p.1) p.2)
      ((native ε hε G complete prep a p.2).state (s + p.1))) := by
    change Measurable ((fun q : (Fin 1 → ℝ) × Physical ↦
      relationDamping ε q.1 q.2.val) ∘ (fun p : ℝ × Ω ↦
        (finiteInput ε hε G complete prep a H (s + p.1) p.2,
          (native ε hε G complete prep a p.2).realPath (s + p.1))))
    exact (relationDamping_continuous ε).measurable.comp (hu.prodMk hx)
  have he : relationBlockDose ε hε G complete prep a s = fun ω ↦
      ∫ t in (0 : ℝ)..4, relationDamping ε
        (finiteInput ε hε G complete prep a H (s + t) ω)
        ((native ε hε G complete prep a ω).state (s + t)) := by
    funext ω
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
    dsimp only
    rw [finiteInput_eq ε hε G complete prep a H (s + t)
      ⟨add_nonneg s.coe_nonneg ht.1, by
        dsimp only [H]
        simp only [NNReal.coe_add, NNReal.coe_ofNat]
        linarith only [ht.2]⟩ ω]
  rw [he]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem valueBlockDose_measurable (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (prep : A595Continuing.GroupState A) (a : A) (s : ℝ≥0) (η : ℝ) :
    Measurable (valueBlockDose ε hε G complete prep a s η) := by
  have hshift : Measurable (fun p : ℝ × Ω ↦ ((s : ℝ) + p.1, p.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  have hx := (native_path_joint ε hε G complete prep a).comp hshift
  have hm : Measurable (fun p : ℝ × Ω ↦
      valueDamping η ((native ε hε G complete prep a p.2).state (s + p.1))) := by
    change Measurable ((fun q : Physical ↦ valueDamping η q.val) ∘
      (fun p : ℝ × Ω ↦ (native ε hε G complete prep a p.2).realPath (s + p.1)))
    exact (valueDamping_continuous η).measurable.comp hx
  unfold valueBlockDose
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem blockTube_native_excitation (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (prep : A595Continuing.GroupState A) (a : A) (s : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ω ∈ blockTubeEvent ε G.brownian (a, .inr (.inl 0)) s →
      (∀ t ∈ Icc (1 : ℝ) 4,
        1 ≤ activity ((native ε hε G complete prep a ω).state (s + t))) ∧
      ∀ t ∈ Icc (2 : ℝ) 4,
        traceLevel ≤ trace ((native ε hε G complete prep a ω).state (s + t)) := by
  filter_upwards [native_activity_innovation ε hε G complete prep a,
    ((G.isBrownian (a, .inr (.inl 0))).shift s).cont] with ω hω hc he
  have htube := blockTubeSet_continuous hc he
  apply native_activity_trace_excitation (native ε hε G complete prep a ω)
    0 () rfl rfl s.coe_nonneg
  intro t ht
  rw [hω, hω]
  have hh := htube t.toNNReal (by simpa using Real.toNNReal_le_toNNReal ht.2)
  rw [Real.toNNReal_add s.coe_nonneg ht.1, Real.toNNReal_coe]
  rw [Real.coe_toNNReal t ht.1] at hh
  simpa only [mul_sub] using hh

theorem native_block_contractions (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (prep : A595Continuing.GroupState A) (a : A) (s : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    G.μ[fun ω ↦ Real.exp (-2 * relationBlockDose ε hε G complete prep a s ω) |
      G.filtration s] ≤ᵐ[G.μ] (fun _ ↦ contraction (blockProbability ε) (3 / 2)) ∧
    G.μ[fun ω ↦ Real.exp (-2 * valueBlockDose ε hε G complete prep a s η ω) |
      G.filtration s] ≤ᵐ[G.μ]
        (fun _ ↦ contraction (blockProbability ε) (2 * η * presenceLevel ^ 2)) := by
  let := G.probability
  let hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have hex := blockTube_native_excitation ε hε G complete prep a s
  constructor
  · apply fresh_block_contraction hB (a, .inr (.inl 0)) s ε _
      (relationBlockDose_measurable ε hε G complete prep a s)
    · apply Filter.Eventually.of_forall
      intro ω
      apply intervalIntegral.integral_nonneg_of_forall (by norm_num : (0 : ℝ) ≤ 4)
      intro t
      exact (relationDamping_envelope ε _
        ((native ε hε G complete prep a ω).realPath (s + t))).1
    · filter_upwards [hex] with ω hω he
      exact relation_excitation_dose ε (native ε hε G complete prep a ω)
        s.coe_nonneg (hω he).1
  · apply fresh_block_contraction hB (a, .inr (.inl 0)) s ε _
      (valueBlockDose_measurable ε hε G complete prep a s η)
    · apply Filter.Eventually.of_forall
      intro ω
      apply intervalIntegral.integral_nonneg_of_forall (by norm_num : (0 : ℝ) ≤ 4)
      intro t
      exact (valueDamping_bounds hη.le
        ((native ε hε G complete prep a ω).realPath (s + t))).1
    · filter_upwards [hex] with ω hω he
      exact value_excitation_dose η hη.le (native ε hε G complete prep a ω) (hω he).2

end
end MindFormal.A617Settling.Residual
