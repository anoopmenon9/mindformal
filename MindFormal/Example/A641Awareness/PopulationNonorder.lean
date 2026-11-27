import MindFormal.Example.A641Awareness.TargetDifference
import MindFormal.Run.A641Awareness.FixedTarget
import MindFormal.Run.A641Awareness.BarSelection
import MindFormal.Run.PhysicalGroupGlobal

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The receiver keeps its own responsive bit world. A single delivered
mark from the added sender changes its primary stream by the signed unit.
The apparent zero in this definition is identified below with the sender's
actual first native V mark, including strict-past exclusion at the mark. -/
def populationNative (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1) (ω : Ω) :
    PhysicalGlobalData 1 2 Unit Unit :=
  { global P G hG 2 1 1 0 ω with
    read := fun t h _ ↦ UnconfinedLearning.bitRead h+s*(if 0 < t then 1 else 0)
    measurable := by
      intro h _
      apply measurable_pi_iff.mpr
      intro i
      exact (UnconfinedLearning.strictBit_measurable.comp
        ((measurable_id.max measurable_const).prodMk measurable_const)).add
        (measurable_const.mul (Measurable.ite
          (measurableSet_lt measurable_const (measurable_id.max measurable_const))
          measurable_const measurable_const))
    nonnegative := by
      intro h _ t _ i
      dsimp
      rcases UnconfinedLearning.bitRead_bounds (actionPast t h) with he | he <;>
        rw [he] <;> split_ifs <;> norm_num <;> linarith [hs.1]
    bounded := by
      intro h _ H _
      refine ⟨3,by norm_num,fun t _ ↦ ?_⟩
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      change |UnconfinedLearning.bitRead (actionPast t h)+s*(if 0 < t then 1 else 0)| ≤ 3
      rcases UnconfinedLearning.bitRead_bounds (actionPast t h) with he | he <;>
        rw [he] <;> split_ifs <;> norm_num <;> rw [abs_le] <;>
        constructor <;> linarith [hs.1,hs.2] }

theorem population_start (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1) (ω : Ω) :
    (populationNative P G hG s hs ω).state 0=(start 2 1 1 0).val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem population_first_act (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1) (ω : Ω) (H : ℝ≥0) :
    (((populationNative P G hG s hs ω).native H false).search 0).event=some (0,0) := by
  let R := populationNative P G hG s hs ω
  have hg : 0 ≤ R.reads.guards false (R.realPath 0) 0 := by
    change 0 ≤ UnconfinedLearning.contrast (R.state 0)-0
    rw [population_start]
    norm_num [UnconfinedLearning.contrast,start,mindValue]
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H false).search 0) 0
    (L:=0) (U:=0) (by rw [(R.native H false).initial_release]) H.coe_nonneg
    (fun s hs _ _ ↦ by rw [(R.native H false).initial_release] at hs;linarith)
    hg (by intro s _ j hj;exact False.elim (hj (Subsingleton.elim _ _)))
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  exact he

def firstReceipt (h : FiniteActionHistory (Fin 1)) : ℝ :=
  match (h.val 0).2 with | .inl _ => 1 | .inr _ => 0

/-- The extra primary input is a receipt of an actual sender act, with
all later sender and recipient clocks still native. This identity holds
on every horizon, including the simultaneous-mark boundary. -/
theorem actual_first_receipt (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) (t : ℝ) :
    firstReceipt (actionPast t
      (((populationNative P G hG 0 (by norm_num) ω).toFinite H).coupledHistory false).val)=
      if 0 < t then 1 else 0 := by
  have he := population_first_act P G hG 0 (by norm_num) ω H
  rw [physicalGlobal_native_history]
  unfold firstReceipt actionPast
  simp [nativeActionHistory,he]
  split_ifs <;> rfl

theorem population_receipt_world (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1)
    (ω : Ω) (H : ℝ≥0) (t : ℝ) (h : FiniteActionHistory (Fin 1)) (i : Fin 1) :
    (populationNative P G hG s hs ω).read t h i=
      UnconfinedLearning.bitRead h+s*firstReceipt (actionPast t
        (((populationNative P G hG 0 (by norm_num) ω).toFinite H).coupledHistory false).val) := by
  rw [actual_first_receipt]
  rfl

theorem population_first_return (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1)
    (ω : Ω) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (populationNative P G hG s hs ω).input t=fun _ ↦ 2+s := by
  let R := populationNative P G hG s hs ω
  have hp : R.pause false=2 := rfl
  have hh : ((R.toFinite 1).coupledHistory false).val=
      recordAction (emptyHistory (Fin 1)) 0 0 0 := by
    rw [physicalGlobal_native_history]
    apply native_history_one_before_pause _ (by rw [hp];norm_num)
    exact population_first_act P G hG s hs ω 1
  rw [physicalGlobal_input_eq R 1 t ⟨ht.1.le,ht.2.le⟩]
  change (fun i ↦ UnconfinedLearning.bitRead (actionPast (max t 0)
    ((R.toFinite 1).coupledHistory false).val)+s*(if 0 < max t 0 then 1 else 0))=_
  rw [max_eq_left ht.1.le,hh,UnconfinedLearning.bitRead_at_and_after_zero.2 t ht.1]
  simp only [ht.1,↓reduceIte,mul_one]

theorem population_quiet (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1) (ω : Ω) :
    ∃ H : ℝ≥0,0 < H ∧ H < 1 ∧ ∀ t ∈ Icc (0:ℝ) H,∀ i,
      (populationNative P G hG s hs ω).reads.attention
        (physicalReadState i ((populationNative P G hG s hs ω).realPath t)) <
          (populationNative P G hG s hs ω).reads.attentionBar := by
  apply initial_attention_quiet
  intro i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  change mindActivity ((populationNative P G hG s hs ω).state 0) 0+
    (Real.tanh (mindValue ((populationNative P G hG s hs ω).state 0) 0 0 ())+
      Real.tanh (mindValue ((populationNative P G hG s hs ω).state 0) 0 1 ()))/10 < 10
  rw [population_start]
  norm_num [mindActivity,mindValue,start]

def scalarTarget (z : ℝ) : ℝ :=
  max (UnconfinedLearning.transform.ψ z/(1+UnconfinedLearning.transform.ψ z)-1/4) 0

theorem scalarTarget_strict {a b : ℝ} (ha : (3/2:ℝ) < a) (hab : a < b) :
    scalarTarget a < scalarTarget b := by
  have hraw (z : ℝ) : raw (start 1 0 (z-2/3) 0).val=z := by
    norm_num [raw,start]
  have hh := readTarget_strict (start 1 0 (a-2/3) 0).val (start 1 0 (b-2/3) 0).val
    (by rwa [hraw]) (by rwa [hraw,hraw])
  simpa only [readTarget,hraw,scalarTarget] using hh

theorem population_activity_order (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s t : ℝ) (hs : s ∈ Icc (-1) 1)
    (ht : t ∈ Icc (-1) 1)
    (h0 : ∀ ω,fixedTarget (populationNative P G hG t ht ω) (fun _ ↦ 2+t) 0 0 0 <
      fixedTarget (populationNative P G hG s hs ω) (fun _ ↦ 2+s) 0 0 0) (ω : Ω) :
    ∃ δ : ℝ,0 < δ ∧ ∀ u ∈ Ioo 0 δ,
      mindActivity ((populationNative P G hG t ht ω).state u) 0 <
        mindActivity ((populationNative P G hG s hs ω).state u) 0 := by
  let R := populationNative P G hG s hs ω
  let S := populationNative P G hG t ht ω
  let TR := fixedTarget R (fun _ ↦ 2+s) 0 0
  let TS := fixedTarget S (fun _ ↦ 2+t) 0 0
  have hcR : Continuous TR := fixedTarget_continuous R _ 0
    (fun _ ↦ by change 0 ≤ 2+s;linarith [hs.1]) (by simp) 0
  have hcS : Continuous TS := fixedTarget_continuous S _ 0
    (fun _ ↦ by change 0 ≤ 2+t;linarith [ht.1]) (by simp) 0
  have ho : ∀ᶠ u in 𝓝[Ici 0] (0:ℝ),TS u < TR u :=
    (hcS.continuousAt.eventually_lt hcR.continuousAt (h0 ω)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ha,hoa⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp ho
  obtain ⟨HR,hRp,hR1,hRq⟩ := population_quiet P G hG s hs ω
  obtain ⟨HS,hSp,hS1,hSq⟩ := population_quiet P G hG t ht ω
  let H : ℝ := min a (min HR HS)
  have hH : 0 < H := lt_min ha (lt_min hRp hSp)
  have hHR : H ≤ HR := (min_le_right _ _).trans (min_le_left _ _)
  have hHS : H ≤ HS := (min_le_right _ _).trans (min_le_right _ _)
  apply native_activity_strict_of_targets R S 0 P.rate P.rate_pos TR TS hcR hcS H hH
  · intro u hu
    rw [population_first_return P G hG s hs ω ⟨hu.1,(hu.2.trans_le hHR).trans hR1⟩,
      pulse_zero_of_attention_quiet R HR hRq u ⟨hu.1.le,hu.2.le.trans hHR⟩]
    rfl
  · intro u hu
    rw [population_first_return P G hG t ht ω ⟨hu.1,(hu.2.trans_le hHS).trans hS1⟩,
      pulse_zero_of_attention_quiet S HS hSq u ⟨hu.1.le,hu.2.le.trans hHS⟩]
    rfl
  · rw [population_start,population_start]
  · rw [population_start];norm_num [mindActivity,start]
  · rw [population_start];norm_num [mindActivity,start]
  · intro u;rfl
  · intro u hu
    exact hoa ⟨hu.1.le,hu.2.trans_le (min_le_left _ _)⟩

theorem population_target_start (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (s : ℝ) (hs : s ∈ Icc (-1) 1) (ω : Ω) :
    fixedTarget (populationNative P G hG s hs ω) (fun _ ↦ 2+s) 0 0 0=
      scalarTarget ((2+s)/(3+s)+5/2) := by
  unfold fixedTarget
  rw [population_start]
  change normalizedTarget 1 (1/4)
    (assembledInputs (mind P).drift (fun _ ↦ 2+s) 0 (start 2 1 1 0).val) 0=_
  norm_num [mind,EquationInstance.drift,
    UnconfinedLearning.mind,assembledInputs,rawInput,UnconfinedLearning.drive,
    mindValue,mindTrace,mindRelation,mindActivity,start,pool,normalizedTarget,
    scalarTarget]
  congr 3 <;> ring_nf

/-- Adding an actual sender can either admit or displace awareness in its
recipient. Every compared recipient shares its original noise and entering
state with the isolated mind. The signed receipt is identified with the
sender's actual native action by population_receipt_world. -/
theorem population_membership_both_directions (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar (populationNative P G hG 0 (by norm_num) ω) q).state
        (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar (populationNative P G hG 1 (by norm_num) ω) q).state
        (1/((n:ℝ)+1))) 0}) ∧
    (∃ (n : ℕ) (q : ℚ),0 < q ∧ 0 < G.μ {ω |
      mindActivity ((withReadBar (populationNative P G hG (-1) (by norm_num) ω) q).state
        (1/((n:ℝ)+1))) 0 < q ∧
      (q:ℝ) ≤ mindActivity ((withReadBar (populationNative P G hG 0 (by norm_num) ω) q).state
        (1/((n:ℝ)+1))) 0}) := by
  let : IsProbabilityMeasure G.μ := G.probability
  have quiet (s : ℝ) (hs : s ∈ Icc (-1) 1) (ω : Ω) :
      ∃ H : ℝ≥0,0 < H ∧ ∀ u ∈ Icc (0:ℝ) H,∀ i,
        (populationNative P G hG s hs ω).reads.attention
          (physicalReadState i ((populationNative P G hG s hs ω).realPath u)) <
            (populationNative P G hG s hs ω).reads.attentionBar := by
    obtain ⟨H,hp,_,hq⟩ := population_quiet P G hG s hs ω
    exact ⟨H,hp,hq⟩
  constructor
  · apply native_bar_selection G.μ
      (fun ω ↦ populationNative P G hG 1 (by norm_num) ω)
      (fun ω ↦ populationNative P G hG 0 (by norm_num) ω) 0
      (quiet 1 (by norm_num)) (quiet 0 (by norm_num))
      (fun ω ↦ by rw [population_start];norm_num [mindActivity,start])
    apply Filter.Eventually.of_forall
    apply population_activity_order P G hG 1 0 (by norm_num) (by norm_num)
    intro ω
    rw [population_target_start,population_target_start]
    apply scalarTarget_strict <;> norm_num
  · apply native_bar_selection G.μ
      (fun ω ↦ populationNative P G hG 0 (by norm_num) ω)
      (fun ω ↦ populationNative P G hG (-1) (by norm_num) ω) 0
      (quiet 0 (by norm_num)) (quiet (-1) (by norm_num))
      (fun ω ↦ by rw [population_start];norm_num [mindActivity,start])
    apply Filter.Eventually.of_forall
    apply population_activity_order P G hG 0 (-1) (by norm_num) (by norm_num)
    intro ω
    rw [population_target_start,population_target_start]
    apply scalarTarget_strict <;> norm_num

end
end MindFormal.A641Awareness.ParameterFamily
