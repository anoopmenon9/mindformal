import MindFormal.Example.ContractPresentation.Native
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ContractPresentation
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem failure_small {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) :
    360*Real.exp (-(1/(6*ε^2))) < (1/4:ℝ) := by
  have hs : ε^2 ≤ (1/10000000:ℝ)^2 :=
    (sq_le_sq₀ hε.le (by norm_num)).mpr hsmall
  have ht : (12:ℝ) ≤ 1/(6*ε^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have he12 : (1440:ℝ) < Real.exp 12 := by
    have he : (2:ℝ)<Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp : (2:ℝ)^12 < (Real.exp 1)^12 := by gcongr
    have hid : Real.exp (12:ℝ) = Real.exp 1^12 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hid]
    norm_num at hp
    linarith
  have he := he12.trans_le (Real.exp_le_exp.mpr ht)
  rw [Real.exp_neg,← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem focus_available (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (reverse expanded : Bool) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (hω : (experiment ε hε reverse expanded G hG).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ∈ Icc (0:ℝ) horizon, InCorridorBox (start reverse).val 1 1 (20*ε) (4/5)
      (((experiment ε hε reverse expanded G hG).supportHistory ω).state t))
    (hn : ∀ t ∈ Icc (0:ℝ) horizon, ∀ c,
      |((experiment ε hε reverse expanded G hG).supportHistory ω).driver t.toNNReal c| ≤ ε)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) :
    let R := (experiment ε hε reverse expanded G hG).supportHistory ω
    R.reads.awarenessBar < mindActivity (R.state t) (favored reverse) ∧
    R.reads.attentionBar < R.reads.scores true (R.realPath t) (favored reverse) := by
  let R := (experiment ε hε reverse expanded G hG).supportHistory ω
  have hu := test_input ε hε reverse expanded G hG ω hω
  have hx := activity_error hε reverse expanded R rfl
    (actual_start ε hε reverse expanded G hG ω) hb hn hu t ht (favored reverse)
  have href : (7/60:ℝ) ≤ referenceActivity reverse expanded t (favored reverse) := by
    rw [referenceActivity,reference_favored]
    have he0 := (Real.exp_pos (-t)).le
    have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    cases reverse <;> cases expanded <;> norm_num [start,mindActivity,favored] <;> nlinarith
  have hval := (box_coefficients ε reverse _ (hb t ht)).2.2.2
  have hv0 := (abs_le.mp (hval (favored reverse) 0)).1
  have hv1 := (abs_le.mp (hval (favored reverse) 1)).2
  have hlo := (abs_le.mp hx).1
  constructor
  · change ((1/20:ℚ):ℝ) < _
    norm_num
    linarith
  · rw [actual_attention]
    change ((1/10:ℚ):ℝ) < _
    norm_num
    nlinarith

/-- Changing other contents' value bank cannot enter an output's own direct
read. Their indirect influence through the full equations remains. -/
theorem no_direct_added_value (ε : ℝ) (s t : PhysicalState 12 2 Unit Unit) (i : Fin 12)
    (hx : mindActivity s.val i = mindActivity t.val i)
    (hv : mindValue s.val i = mindValue t.val i) :
    (mind ε).reads.scores false s i = (mind ε).reads.scores false t i := by
  change (mind ε).reads.output _ = (mind ε).reads.output _
  rw [output_eq,output_eq]
  change mindActivity s.val i+mindValue s.val i 0 ()-mindValue s.val i 1 () =
    mindActivity t.val i+mindValue t.val i 0 ()-mindValue t.val i 1 ()
  rw [hx,hv]


/-- The complete fixed family: common coupled event, both native clocks,
all eight unaware additions, persistent native focus eligibility, the two
opposite test marks, and identical implemented primary returns. -/
theorem complete_family (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (reverse : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (∀ mark b, presentation reverse false mark (if b=(0:Fin 2) then 10 else 11) =
      presentation reverse true mark (if b=0 then 10 else 11)) ∧
    (∀ (s t : PhysicalState 12 2 Unit Unit) (i : Fin 12),
      mindActivity s.val i=mindActivity t.val i → mindValue s.val i=mindValue t.val i →
      (mind ε).reads.scores false s i=(mind ε).reads.scores false t i) ∧
    360*Real.exp (-(1/(6*ε^2))) < (1/4:ℝ) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ expanded : Bool,
        let E := experiment ε hε reverse expanded G hG
        E.supportRecord 3 false 0 ω = (0,Sum.inl (favored reverse)) ∧
        E.supportRecord 3 true 0 ω = (0,Sum.inl (favored reverse)) ∧
        E.supportRecord 3 false 1 ω = (horizon,Sum.inl (winner reverse expanded)) ∧
        (∀ t ∈ Icc (0:ℝ) horizon, ∀ i : Fin 12, 2 ≤ i.val → i.val < 10 →
          mindActivity ((E.supportHistory ω).state t) i < E.mind.reads.awarenessBar) ∧
        (∀ t ∈ Icc (0:ℝ) horizon,
          E.mind.reads.awarenessBar < mindActivity ((E.supportHistory ω).state t) (favored reverse) ∧
          E.mind.reads.attentionBar < (E.supportHistory ω).reads.scores true
            ((E.supportHistory ω).realPath t) (favored reverse)) := by
  refine ⟨same_material reverse,no_direct_added_value ε,failure_small hε hsmall,?_⟩
  obtain ⟨good,hm,hp,hgood⟩ := common_event ε hε hsmall reverse G hG
  refine ⟨good,hm,hp,fun ω hω expanded ↦ ?_⟩
  have hh := hgood ω hω expanded
  have hH (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) : t ∈ Icc (0:ℝ) 3 :=
    ⟨ht.1,ht.2.trans horizon_lt_three.le⟩
  have hb := fun t ht ↦ (hh.2 t (hH t ht)).1
  have hn := fun t ht c ↦ ((hh.2 t (hH t ht)).2 c).le
  have he := native_on_event ε hε hsmall reverse expanded G hG ω hh.1 hb hn
  exact ⟨first_act ε hε reverse expanded G hG ω 3,
    first_focus ε hε reverse expanded G hG ω 3,he.1,he.2,
    focus_available ε hε hsmall reverse expanded G hG ω hh.1 hb hn⟩


end
end MindFormal.ContractPresentation
