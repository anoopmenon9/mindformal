import MindFormal.Example.A641Awareness.ParameterPrefix
import MindFormal.Run.A641Awareness.PositivePrefix
import MindFormal.Run.A641Awareness.ReadBar

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem initial_quiet (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hq : (x:ℝ)+(Real.tanh (v 0)+Real.tanh (v 1))/10 < 10) (ω : Ω) :
    ∃ H : ℝ≥0,0 < H ∧ H < 1 ∧
      ∀ t ∈ Icc (0:ℝ) H,∀ i,
        (global P G hG x r W v ω).reads.attention
          (physicalReadState i ((global P G hG x r W v ω).realPath t)) <
            (global P G hG x r W v ω).reads.attentionBar := by
  apply initial_attention_quiet
  intro i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  change mindActivity ((global P G hG x r W v ω).state 0) 0+
    (Real.tanh (mindValue ((global P G hG x r W v ω).state 0) 0 0 ())+
      Real.tanh (mindValue ((global P G hG x r W v ω).state 0) 0 1 ()))/10 < 10
  rw [global_start]
  exact hq

/-- Every coordinate of matched native preparations has the derivative of
the difference of its complete writers. A strict entering attention margin
derives the quiet prefix; V still acts at zero and returns primary input two
on that prefix. Neither the mode nor any native outcome is supplied. -/
theorem quiet_difference_derivative (P Q : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (hnoise : P.noise=Q.noise)
    (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hx : 0 < x) (hv : 0 ≤ v 0-v 1/2)
    (hq : (x:ℝ)+(Real.tanh (v 0)+Real.tanh (v 1))/10 < 10)
    (c : Coord) :
    ∀ᵐ ω ∂G.μ,HasDerivWithinAt
      (fun t ↦ (global P G hG x r W v ω).state t c-
        (global Q G hG x r W v ω).state t c)
      (assembledDrift (mind P).drift (fun _ ↦ 2) 0 (start x r W v).val c-
        assembledDrift (mind Q).drift (fun _ ↦ 2) 0 (start x r W v).val c)
      (Ici 0) 0 := by
  filter_upwards [ae_fields P G hG x r W v,ae_fields Q G hG x r W v] with ω hP hQ
  let R := global P G hG x r W v ω
  let S := global Q G hG x r W v ω
  obtain ⟨HR,hRp,hR1,hRq⟩ := initial_quiet P G hG x r W v hq ω
  obtain ⟨HS,hSp,hS1,hSq⟩ := initial_quiet Q G hG x r W v hq ω
  let H : ℝ := min HR HS
  have hH : 0 < H := lt_min hRp hSp
  have hi (D : Parameters) (hw : ∀ t h,(global D G hG x r W v ω).read t h=
      UnconfinedLearning.bitWorld t h ω) (t : ℝ) (ht : t ∈ Ioo 0 H) :
      (global D G hG x r W v ω).input t=fun _ ↦ 2 := by
    exact first_return D G hG x r W v hv ω hw
      ⟨ht.1,(ht.2.trans_le (min_le_left _ _)).trans hR1⟩
  have hpR (t : ℝ) (ht : t ∈ Ioo 0 H) : R.pulse t=0 :=
    pulse_zero_of_attention_quiet R HR hRq t
      ⟨ht.1.le,ht.2.le.trans (min_le_left _ _)⟩
  have hpS (t : ℝ) (ht : t ∈ Ioo 0 H) : S.pulse t=0 :=
    pulse_zero_of_attention_quiet S HS hSq t
      ⟨ht.1.le,ht.2.le.trans (min_le_right _ _)⟩
  have hd (t : ℝ≥0) : R.driver t c=S.driver t c := by
    rw [hP.1,hQ.1]
    dsimp [constantNoise,ConstantInstanceNoise.noise,ConstantNoise.driver,
      mind,UnconfinedLearning.mind]
    rw [hnoise]
  have hh := native_coordinate_difference_derivative R S c (fun _ ↦ 2) 0
    (by intro i;norm_num) (by intro i;simp) hH
    (hi P hP.2) (hi Q hQ.2) hpR hpS
    (by rw [global_start,global_start])
    (fun i ↦ by rw [global_start];exact hx)
    (fun i ↦ by rw [global_start];exact hx) hd
  simpa only [R,S,global_drift,global_start] using hh

end
end MindFormal.A641Awareness.ParameterFamily
