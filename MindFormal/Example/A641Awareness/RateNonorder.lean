import MindFormal.Example.A641Awareness.ParameterDifference
import MindFormal.Run.A641Awareness.BarSelection
import MindFormal.Tools.A641Awareness.DerivativeOrder

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

def withRate (P : Parameters) (ν : ℝ) (hν : 0 < ν) : Parameters :=
  {P with rate:=ν,rate_pos:=hν}

def initialTarget (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  normalizedTarget 1 (1/4)
    (assembledInputs (UnconfinedLearning.mind 1).drift (fun _ ↦ 2) 0 (start x r W v).val) 0

theorem rate_activity_derivative (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hx : 0 < x) (hv : 0 ≤ v 0-v 1/2)
    (hq : (x:ℝ)+(Real.tanh (v 0)+Real.tanh (v 1))/10 < 10) :
    ∀ᵐ ω ∂G.μ,HasDerivWithinAt
      (fun t ↦ mindActivity ((global (withRate P 2 (by norm_num)) G hG x r W v ω).state t) 0-
        mindActivity ((global (withRate P 1 (by norm_num)) G hG x r W v ω).state t) 0)
      (initialTarget x r W v-x) (Ici 0) 0 := by
  filter_upwards [quiet_difference_derivative
    (withRate P 2 (by norm_num)) (withRate P 1 (by norm_num)) G hG rfl
    x r W v hx hv hq (.inr (.inl 0))] with ω hd
  have he : assembledDrift (mind (withRate P 2 (by norm_num))).drift
      (fun _ ↦ 2) 0 (start x r W v).val (.inr (.inl 0))-
      assembledDrift (mind (withRate P 1 (by norm_num))).drift
        (fun _ ↦ 2) 0 (start x r W v).val (.inr (.inl 0))=initialTarget x r W v-x := by
    change 2*(initialTarget x r W v-x)-1*(initialTarget x r W v-x)=initialTarget x r W v-x
    ring
  rw [he] at hd
  exact hd

theorem initialTarget_small : (1/4:ℝ) < initialTarget (1/4) 1 100 0 := by
  have hφ2 : 1 ≤ UnconfinedLearning.transform.ψ 2 := by
    rw [UnconfinedLearning.transform_formula]
    norm_num
    nlinarith [Real.add_one_le_exp (-1/2:ℝ)]
  have hφ : 1 < UnconfinedLearning.transform.ψ (157/6) :=
    hφ2.trans_lt (UnconfinedLearning.transform.increasing
      (by norm_num : (2:ℝ) ∈ Ioi 0)
      (by norm_num : (157/6:ℝ) ∈ Ioi 0) (by norm_num))
  have hp : 0 < 1+UnconfinedLearning.transform.ψ (157/6) := by linarith
  have hr : (1/2:ℝ) < UnconfinedLearning.transform.ψ (157/6)/
      (1+UnconfinedLearning.transform.ψ (157/6)) := by
    apply (lt_div_iff₀ hp).mpr
    linarith
  have he : initialTarget (1/4) 1 100 0=
      max (UnconfinedLearning.transform.ψ (157/6)/
        (1+UnconfinedLearning.transform.ψ (157/6))-1/4) 0 := by
    norm_num [initialTarget,assembledInputs,EquationInstance.drift,UnconfinedLearning.mind,
      rawInput,UnconfinedLearning.drive,mindValue,mindTrace,mindRelation,mindActivity,
      start,normalizedTarget,pool]
  rw [he]
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

theorem initialTarget_large : initialTarget 2 1 0 0 < (2:ℝ) := by
  have hb := (assembledTarget_bounds (UnconfinedLearning.mind 1).drift
    (fun _ ↦ 2) 0 (start 2 1 0 0).val 0).2
  change initialTarget 2 1 0 0 < 1-(1/4:ℝ) at hb
  linarith

/-- The two fixed native rates have both possible later-awareness
directions, on fixed positive bars and fixed finite times with nonnull
events. Each pair shares every original source, loading, world and entering
state. Only the activity rate changes. -/
theorem rate_membership_both_directions (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar
        (global (withRate P 1 (by norm_num)) G hG (1/4) 1 100 0 ω) q).state
          (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar
        (global (withRate P 2 (by norm_num)) G hG (1/4) 1 100 0 ω) q).state
          (1/((n:ℝ)+1))) 0}) ∧
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar
        (global (withRate P 2 (by norm_num)) G hG 2 1 0 0 ω) q).state
          (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar
        (global (withRate P 1 (by norm_num)) G hG 2 1 0 0 ω) q).state
          (1/((n:ℝ)+1))) 0}) := by
  let : IsProbabilityMeasure G.μ := G.probability
  have quiet (Q : Parameters) (x r : ℝ≥0) (W : ℝ) (hx : (x:ℝ) < 10) (ω : Ω) :
      ∃ H : ℝ≥0,0 < H ∧ ∀ t ∈ Icc (0:ℝ) H,∀ i,
        (global Q G hG x r W 0 ω).reads.attention
          (physicalReadState i ((global Q G hG x r W 0 ω).realPath t)) <
            (global Q G hG x r W 0 ω).reads.attentionBar := by
    obtain ⟨H,hH,_,hquiet⟩ := initial_quiet Q G hG x r W 0
      (by simpa only [Pi.zero_apply,Real.tanh_zero,zero_add,zero_div,add_zero] using hx) ω
    exact ⟨H,hH,hquiet⟩
  constructor
  · apply native_bar_selection G.μ
      (fun ω ↦ global (withRate P 2 (by norm_num)) G hG (1/4) 1 100 0 ω)
      (fun ω ↦ global (withRate P 1 (by norm_num)) G hG (1/4) 1 100 0 ω) 0
      (quiet (withRate P 2 (by norm_num)) (1/4) 1 100 (by norm_num))
      (quiet (withRate P 1 (by norm_num)) (1/4) 1 100 (by norm_num))
      (fun ω ↦ by rw [global_start];norm_num [mindActivity,start])
    filter_upwards [rate_activity_derivative P G hG (1/4) 1 100 0
      (by norm_num) (by norm_num) (by norm_num)] with ω hd
    obtain ⟨δ,hδ,hpos⟩ := right_positive_of_derivative hd
      (sub_pos.mpr initialTarget_small) (by rw [global_start,global_start,sub_self])
    exact ⟨δ,hδ,fun t ht ↦ sub_pos.mp (hpos t ht)⟩
  · apply native_bar_selection G.μ
      (fun ω ↦ global (withRate P 1 (by norm_num)) G hG 2 1 0 0 ω)
      (fun ω ↦ global (withRate P 2 (by norm_num)) G hG 2 1 0 0 ω) 0
      (quiet (withRate P 1 (by norm_num)) 2 1 0 (by norm_num))
      (quiet (withRate P 2 (by norm_num)) 2 1 0 (by norm_num))
      (fun ω ↦ by rw [global_start];norm_num [mindActivity,start])
    filter_upwards [rate_activity_derivative P G hG 2 1 0 0
      (by norm_num) (by norm_num) (by norm_num)] with ω hd
    have hn := hd.neg
    obtain ⟨δ,hδ,hpos⟩ := right_positive_of_derivative hn
      (neg_pos.mpr (sub_neg.mpr initialTarget_large)) (by
        change -(mindActivity _ 0-mindActivity _ 0)=0
        rw [global_start,global_start,sub_self,neg_zero])
    refine ⟨δ,hδ,fun t ht ↦ ?_⟩
    have hh := hpos t ht
    change 0 < -(mindActivity _ 0-mindActivity _ 0) at hh
    linarith only [hh]

end
end MindFormal.A641Awareness.ParameterFamily
