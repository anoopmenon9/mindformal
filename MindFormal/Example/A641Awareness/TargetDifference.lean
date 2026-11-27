import MindFormal.Example.A641Awareness.RawDifference
import MindFormal.Run.A641Awareness.ActivityDifference

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

def readTarget (s : Coord → ℝ) : ℝ :=
  max (UnconfinedLearning.transform.ψ (raw s)/(1+UnconfinedLearning.transform.ψ (raw s))-1/4) 0

theorem target_from_raw (P : Parameters) (s : Coord → ℝ) :
    normalizedTarget (mind P).drift.activity.σ (mind P).drift.activity.g
      (assembledInputs (mind P).drift (fun _ ↦ 2) 0 s) 0=readTarget s := by
  norm_num [readTarget,raw,normalizedTarget,pool,assembledInputs,rawInput,mind,
    EquationInstance.drift,UnconfinedLearning.mind,UnconfinedLearning.drive,
    mindActivity,mindTrace,mindRelation,mindValue,Fin.sum_univ_two]

theorem raw_continuous (R : PhysicalGlobalData 1 2 Unit Unit) :
    Continuous (fun t ↦ raw (R.state t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hr : 1+R.state t cr ≠ 0 := ne_of_gt (by
    have hp := (R.realPath t).property.2 0 ()
    change 0 ≤ R.state t cr at hp
    linarith)
  exact (raw_smooth (R.state t) hr).continuousAt.comp R.state.continuous.continuousAt

theorem readTarget_continuous (R : PhysicalGlobalData 1 2 Unit Unit) :
    Continuous (fun t ↦ readTarget (R.state t)) := by
  have hJ := UnconfinedLearning.transform_smooth.continuous.comp (raw_continuous R)
  exact ((hJ.div (continuous_const.add hJ) (fun t ↦ show
      1+UnconfinedLearning.transform.ψ (raw (R.state t)) ≠ 0 from
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (UnconfinedLearning.transform.nonneg (raw (R.state t)))))).sub
      continuous_const).max continuous_const

theorem readTarget_strict (s r : Coord → ℝ) (hs : (3/2:ℝ) < raw s)
    (horder : raw s < raw r) : readTarget s < readTarget r := by
  have hφ : (1/2:ℝ) ≤ UnconfinedLearning.transform.ψ (3/2) := by
    rw [UnconfinedLearning.transform_formula]
    norm_num
    nlinarith [Real.add_one_le_exp (-2/3:ℝ)]
  have hJs : (1/2:ℝ) < UnconfinedLearning.transform.ψ (raw s) :=
    hφ.trans_lt (UnconfinedLearning.transform.increasing (by norm_num)
      (by change 0 < raw s;linarith) hs)
  have hJr : UnconfinedLearning.transform.ψ (raw s) < UnconfinedLearning.transform.ψ (raw r) :=
    UnconfinedLearning.transform.increasing (by change 0 < raw s;linarith)
      (by change 0 < raw r;linarith) horder
  have hds : 0 < 1+UnconfinedLearning.transform.ψ (raw s) := by linarith
  have hdr : 0 < 1+UnconfinedLearning.transform.ψ (raw r) := by linarith
  have hshare : UnconfinedLearning.transform.ψ (raw s)/(1+UnconfinedLearning.transform.ψ (raw s)) <
      UnconfinedLearning.transform.ψ (raw r)/(1+UnconfinedLearning.transform.ψ (raw r)) := by
    apply (div_lt_div_iff₀ hds hdr).mpr
    nlinarith
  have hpos : 0 < UnconfinedLearning.transform.ψ (raw s)/(1+UnconfinedLearning.transform.ψ (raw s))-1/4 := by
    have hh : (1/3:ℝ) < UnconfinedLearning.transform.ψ (raw s)/(1+UnconfinedLearning.transform.ψ (raw s)) := by
      apply (lt_div_iff₀ hds).mpr
      linarith
    linarith
  unfold readTarget
  rw [max_eq_left hpos.le,max_eq_left (by linarith)]
  linarith

/-- A primitive native preparation with a strict raw-support difference
has a corresponding actual activity difference on a shorter interval.
All quiet/input facts are obtained from the native clocks and returns. -/
theorem quiet_activity_order_of_raw (P Q : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (hnoise : P.noise=Q.noise) (hrate : P.rate=Q.rate)
    (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hx : 0 < x) (hv : 0 ≤ v 0-v 1/2)
    (hq : (x:ℝ)+(Real.tanh (v 0)+Real.tanh (v 1))/10 < 10)
    (hraw : (3/2:ℝ) < raw (start x r W v).val)
    (ordered : ∀ᵐ ω ∂G.μ,∃ δ : ℝ,0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      raw ((global Q G hG x r W v ω).state t) < raw ((global P G hG x r W v ω).state t)) :
    ∀ᵐ ω ∂G.μ,∃ δ : ℝ,0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      mindActivity ((global Q G hG x r W v ω).state t) 0 <
        mindActivity ((global P G hG x r W v ω).state t) 0 := by
  filter_upwards [ordered,ae_fields P G hG x r W v,ae_fields Q G hG x r W v] with ω hord hP hQ
  let R := global P G hG x r W v ω
  let S := global Q G hG x r W v ω
  obtain ⟨δ,hδ,ho⟩ := hord
  obtain ⟨HR,hRp,hR1,hRq⟩ := initial_quiet P G hG x r W v hq ω
  obtain ⟨HS,hSp,hS1,hSq⟩ := initial_quiet Q G hG x r W v hq ω
  have hl : ∀ᶠ t in 𝓝[Ici 0] (0:ℝ),(3/2:ℝ) < raw (S.state t) := by
    have h0 : (3/2:ℝ) < raw (S.state 0) := by rw [global_start];exact hraw
    exact ((raw_continuous S).continuousAt.eventually (eventually_gt_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ha,hla⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hl
  let H : ℝ := min δ (min HR (min HS a))
  have hH : 0 < H := lt_min hδ (lt_min hRp (lt_min hSp ha))
  have hHd : H ≤ δ := min_le_left _ _
  have hHR : H ≤ HR := (min_le_right _ _).trans (min_le_left _ _)
  have hHS : H ≤ HS := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hHa : H ≤ a := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hi (D : Parameters) (hw : ∀ t h,(global D G hG x r W v ω).read t h=UnconfinedLearning.bitWorld t h ω)
      (t : ℝ) (ht : t ∈ Ioo 0 H) : (global D G hG x r W v ω).input t=fun _ ↦ 2 :=
    first_return D G hG x r W v hv ω hw ⟨ht.1,(ht.2.trans_le hHR).trans hR1⟩
  apply native_activity_strict_of_targets R S 0 P.rate P.rate_pos
    (fun t ↦ readTarget (R.state t)) (fun t ↦ readTarget (S.state t))
    (readTarget_continuous R) (readTarget_continuous S) H hH
  · intro t ht
    rw [hi P hP.2 t ht,pulse_zero_of_attention_quiet R HR hRq t ⟨ht.1.le,ht.2.le.trans hHR⟩]
    change P.rate*(normalizedTarget (mind P).drift.activity.σ (mind P).drift.activity.g
      (assembledInputs (mind P).drift (fun _ ↦ 2) 0 (R.state t)) 0-mindActivity (R.state t) 0)=_
    rw [target_from_raw]
  · intro t ht
    rw [hi Q hQ.2 t ht,pulse_zero_of_attention_quiet S HS hSq t ⟨ht.1.le,ht.2.le.trans hHS⟩]
    change Q.rate*(normalizedTarget (mind Q).drift.activity.σ (mind Q).drift.activity.g
      (assembledInputs (mind Q).drift (fun _ ↦ 2) 0 (S.state t)) 0-mindActivity (S.state t) 0)=_
    rw [target_from_raw,hrate]
  · rw [global_start,global_start]
  · rw [global_start];exact hx
  · rw [global_start];exact hx
  · intro t
    rw [hP.1,hQ.1]
    dsimp [constantNoise,ConstantInstanceNoise.noise,ConstantNoise.driver,mind,UnconfinedLearning.mind]
    rw [hnoise]
  · intro t ht
    exact readTarget_strict _ _ (hla ⟨ht.1.le,ht.2.trans_le hHa⟩)
      (ho t ⟨ht.1,ht.2.trans_le hHd⟩)

end
end MindFormal.A641Awareness.ParameterFamily
