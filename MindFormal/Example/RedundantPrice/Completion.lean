import MindFormal.Example.RedundantPrice.Law
import MindFormal.Example.RedundantPrice.Dynamics
import MindFormal.Example.RedundantPrice.MovingBounds
import MindFormal.Example.RedundantPrice.Information

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! One specified family and one coupled original event, shared by 18.20.1/.5.
No successful event, native answer, or enclosure is an input to this completion. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

abbrev nativeRun (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :=
  (experiment ε hε expanded G hG).supportHistory ω

structure WitnessPath (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  good : (experiment ε hε expanded G hG).own.data.toPhysicalNoiseData.Good ω
  prepared : (nativeRun ε hε expanded G hG ω).state 0=start.val
  initially_aware : (23/100:ℝ) <
    mindActivity ((nativeRun ε hε expanded G hG ω).state 0) 2
  initial_focus : (experiment ε hε expanded G hG).supportRecord 3 true 0 ω=(0,Sum.inl 11)
  initial_act : (experiment ε hε expanded G hG).supportRecord 3 false 0 ω=(0,Sum.inl 0)
  release : ((nativeRun ε hε expanded G hG ω).native 3 false).release 1=horizon
  lockout : ∀ (K : ℝ≥0) (t : ℝ) (i : Fin 13),
    (((nativeRun ε hε expanded G hG ω).native K false).search 1).event=some (t,i) →
      horizon ≤ t
  link : writerBracket (nativeRun ε hε expanded G hG ω).data
    ((nativeRun ε hε expanded G hG ω).input 0) ((nativeRun ε hε expanded G hG ω).pulse 0)
    ((nativeRun ε hε expanded G hG ω).state 0) 1 2=761/5000 ∧
    0 < assembledDrift (nativeRun ε hε expanded G hG ω).data
      ((nativeRun ε hε expanded G hG ω).input 0) ((nativeRun ε hε expanded G hG ω).pulse 0)
      ((nativeRun ε hε expanded G hG ω).state 0) (.inl (1,2))
  value_write : assembledDrift (nativeRun ε hε expanded G hG ω).data
    ((nativeRun ε hε expanded G hG ω).input 0) ((nativeRun ε hε expanded G hG ω).pulse 0)
    ((nativeRun ε hε expanded G hG ω).state 0) (.inr (.inr (.inl (11,0,()))))=(27/250)*ε
  innovations : ∀ t ∈ Icc (0:ℝ) horizon,∀ c,
    |(nativeRun ε hε expanded G hG ω).driver t.toNNReal c| < ε
  original_noise : ∀ t : ℝ≥0,t ≤ 6 → ∀ c,
    (nativeRun ε hε expanded G hG ω).driver t c=
      loadedSum ((constantNoise ε).matrix c) G.brownian t ω
  box : ∀ t ∈ Icc (0:ℝ) horizon,InCorridorBox start.val 1 1 (30*ε) (4/5)
    ((nativeRun ε hε expanded G hG ω).state t)
  artificial_faces : ∀ t ∈ Icc (0:ℝ) horizon,∀ i,
    mindActivity ((nativeRun ε hε expanded G hG ω).state t) i < 1 ∧
      mindTrace ((nativeRun ε hε expanded G hG ω).state t) i () < 1
  cue : ∀ t ∈ Icc (0:ℝ) horizon,
    mindActivity ((nativeRun ε hε expanded G hG ω).state t) 2 ∈ Icc (17/100:ℝ) (31/100)
  relations : ∀ t ∈ Icc (0:ℝ) horizon,∀ i j,
    |mindRelation ((nativeRun ε hε expanded G hG ω).state t) i j-
      mindRelation start.val i j| < (289/10)*ε
  values : ∀ t ∈ Icc (0:ℝ) horizon,∀ i b,
    |mindValue ((nativeRun ε hε expanded G hG ω).state t) i b ()-
      mindValue start.val i b ()| < 159*ε
  surprise : ∀ t ∈ Icc (0:ℝ) horizon,∀ b,|assembledResidual (mind ε).drift
    ((nativeRun ε hε expanded G hG ω).input t)
    ((nativeRun ε hε expanded G hG ω).state t) () b| ≤ 105/4
  prediction : ∀ t ∈ Icc (0:ℝ) horizon,∀ i,
    |∑ j,mindRelation ((nativeRun ε hε expanded G hG ω).state t) i j*
      mindActivity ((nativeRun ε hε expanded G hG ω).state t) j| ≤ 1+390*ε
  raw_input : ∀ t ∈ Icc (0:ℝ) horizon,∀ i,
    |assembledInputs (mind ε).drift ((nativeRun ε hε expanded G hG ω).input t)
      ((nativeRun ε hε expanded G hG ω).pulse t) ((nativeRun ε hε expanded G hG ω).state t) i-
      baseInputs ((nativeRun ε hε expanded G hG ω).input t)
        (mindActivity ((nativeRun ε hε expanded G hG ω).state t) 2) i| ≤ 394*ε
  pool_input : ∀ t ∈ Icc (0:ℝ) horizon,
    |pool (1/2) (assembledInputs (mind ε).drift ((nativeRun ε hε expanded G hG ω).input t)
      ((nativeRun ε hε expanded G hG ω).pulse t) ((nativeRun ε hε expanded G hG ω).state t))-
      pool (1/2) (baseInputs ((nativeRun ε hε expanded G hG ω).input t)
        (mindActivity ((nativeRun ε hε expanded G hG ω).state t) 2))| ≤ 5122*ε
  target : ∀ t ∈ Icc (0:ℝ) horizon,∀ i,
    |(nativeRun ε hε expanded G hG ω).target i t-
      baseTarget expanded (mindActivity ((nativeRun ε hε expanded G hG ω).state t) 2) i| ≤
        11032*ε
  activity : ∀ t ∈ Icc (0:ℝ) horizon,∀ i,
    |mindActivity ((nativeRun ε hε expanded G hG ω).state t) i-
      expConv 1 (mindActivity start.val i) (fun s ↦
        baseTarget expanded (mindActivity ((nativeRun ε hε expanded G hG ω).state s) 2) i) t|
      ≤ 11036*ε
  positive_outputs : ∀ t ∈ Icc (0:ℝ) horizon,∀ i,i=0 ∨ i=1 →
    0 < mindActivity ((nativeRun ε hε expanded G hG ω).state t) i
  cue_endpoint : if expanded then
    mindActivity ((nativeRun ε hε expanded G hG ω).state horizon) 2 ≤
      259967/1307200+11036*ε
    else 269081/1009600-11036*ε ≤
      mindActivity ((nativeRun ε hε expanded G hG ω).state horizon) 2
  contrast_endpoint : if expanded then 2461/110800-22708*ε ≤
    score ((nativeRun ε hε expanded G hG ω).state horizon) 0-
      score ((nativeRun ε hε expanded G hG ω).state horizon) 1
    else score ((nativeRun ε hε expanded G hG ω).state horizon) 0-
      score ((nativeRun ε hε expanded G hG ω).state horizon) 1 ≤ -1919/246800+22708*ε
  clearance : if expanded then 23/100+8173/443200-11354*ε ≤
    score ((nativeRun ε hε expanded G hG ω).state horizon) 0
    else 23/100+64509/987200-11354*ε ≤
      score ((nativeRun ε hε expanded G hG ω).state horizon) 1
  test_act : (experiment ε hε expanded G hG).supportRecord 3 false 1 ω=
    (horizon,Sum.inl (winner expanded))
  awareness : if expanded then
    mindActivity ((nativeRun ε hε expanded G hG ω).state horizon) 2 < 23/100
    else 23/100 < mindActivity ((nativeRun ε hε expanded G hG ω).state horizon) 2
  executed_units : (executed ε hε expanded G hG ω).buyerUnits=if expanded then 1 else 0
  causal_return : ∀ t ∈ Ioc horizon (2*horizon),
    (nativeRun ε hε expanded G hG ω).input t=presentation expanded (some expanded)

/-- Every bound is derived after the common original event has closed the full box. -/
theorem witness_path (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (expanded : Bool) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (experiment ε hε expanded G hG).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ∈ Icc (0:ℝ) horizon,InCorridorBox start.val 1 1 (30*ε) (4/5)
      ((nativeRun ε hε expanded G hG ω).state t))
    (hn : ∀ t ∈ Icc (0:ℝ) horizon,∀ c,
      |(nativeRun ε hε expanded G hG ω).driver t.toNNReal c| < ε)
    (ho : ∀ t : ℝ≥0,t ≤ 6 → ∀ c,(nativeRun ε hε expanded G hG ω).driver t c=
      loadedSum ((constantNoise ε).matrix c) G.brownian t ω) :
    WitnessPath ε hε expanded G hG ω := by
  let R := nativeRun ε hε expanded G hG ω
  have hs := actual_start ε hε expanded G hG ω
  have hu := test_input ε hε expanded G hG ω hg
  have hn' := fun t ht c ↦ (hn t ht c).le
  have he := native_on_event ε hε hsmall expanded G hG ω hg hb hn'
  refine {
    good := hg
    prepared := hs
    initially_aware := by
      have hh := (cue_initially_aware ε hε expanded G hG ω).1
      change ((23/100:ℚ):ℝ) < _ at hh
      norm_num at hh
      exact hh
    initial_focus := first_focus ε hε hsmall expanded G hG ω 3
    initial_act := first_act ε hε expanded G hG ω 3
    release := test_release ε hε expanded G hG ω 3
    lockout := by
      intro K t i hevent
      have hh := (((R.native K false).search 1).attained t i hevent).1
      rw [test_release ε hε expanded G hG ω K] at hh
      exact hh
    link := actual_link_write ε hε hsmall expanded G hG ω hg
    value_write := actual_value_write ε hε expanded G hG ω hg
    innovations := hn
    original_noise := ho
    box := hb
    artificial_faces := activities_strict hε R rfl hs hn' hsmall
    cue := cue_interval hε expanded R rfl hs hb hn' hu hsmall
    relations := fun t ht i j ↦
      (relations_strict hε expanded R rfl hs hb hn' hu hsmall t ht i j).1
    values := values_strict hε expanded R rfl hs hb hn' hu
    surprise := actual_surprise expanded R hb hu
    prediction := fun t ht i ↦ prediction_bound hε.le _
      (box_coefficients ε _ (hb t ht)).1 (box_coefficients ε _ (hb t ht)).2.2.1 i
    raw_input := fun t ht i ↦ input_error hε _
      (box_coefficients ε _ (hb t ht)).1 (box_coefficients ε _ (hb t ht)).2.1
      (box_coefficients ε _ (hb t ht)).2.2.1 _ _ (R.input_nonneg t) (R.pulse_mem t) i
    pool_input := fun t ht ↦ pool_error hε _
      (box_coefficients ε _ (hb t ht)).1 (box_coefficients ε _ (hb t ht)).2.1
      (box_coefficients ε _ (hb t ht)).2.2.1 _ _ (R.input_nonneg t) (R.pulse_mem t)
    target := actual_target_error hε expanded R rfl hb hu
    activity := actual_activity_error hε expanded R rfl hs hb hn' hu
    positive_outputs := output_positive hε expanded R rfl hs hb hn' hu hsmall
    cue_endpoint := cue_endpoint hε hsmall expanded R rfl hs hb hn' hu
    contrast_endpoint := contrast_endpoint hε hsmall expanded R rfl hs hb hn' hu
    clearance := winner_endpoint hε hsmall expanded R rfl hs hb hn' hu
    test_act := he.1
    awareness := he.2
    executed_units := ?_
    causal_return := ?_ }
  · cases expanded
    · have hn : ω ∉ purchase ε hε false G hG := by
        intro hp
        change (experiment ε hε false G hG).supportRecord 3 false 1 ω=_ at hp
        rw [he.1] at hp
        norm_num [winner] at hp
      simp [executed,hn,settle]
    · exact (executed_iff ε hε true G hG ω).mpr he.1
  · intro t ht
    have hh := post_test_input ε hε expanded G hG ω hg (winner expanded) he.1 t ht
    cases expanded <;> simpa [winner] using hh

structure MovingFamily (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) : Prop where
  admitted : InstanceAdmission (mind ε)
  original_loadings : ∀ z c j,(mind ε).amplitude z c j=match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=c then ε^2 else 0
  copied_inputs : ∀ i,presentation true none (copyCarrier i)=priceCopies (1/4) i ∧
    presentation false none (copyCarrier i)=0
  quoted_information : (inferInstance : MeasurableSpace (ℝ × (Fin 8 → ℝ))).comap
      (fun _ : Ω ↦ ((1/4:ℝ),priceCopies (1/4)))=
    (inferInstance : MeasurableSpace ℝ).comap (fun _ : Ω ↦ (1/4:ℝ))
  gain_varies : (mind ε).gain 0 < (mind ε).gain (fun _ _ ↦ 1)
  execution_rule : ∀ expanded ω,(executed ε hε expanded G hG ω).buyerUnits=1 ↔
    ω ∈ purchase ε hε expanded G hG
  common : ∃ good : Set Ω,MeasurableSet good ∧ 1-failure ε ≤ G.μ.real good ∧
    ∀ ω ∈ good,∀ expanded : Bool,WitnessPath ε hε expanded G hG ω
  joint_measurable : MeasurableSet (joint ε hε G hG)
  joint_mass : 1-failure ε ≤ G.μ.real (joint ε hε G hG)
  plain_purchase : G.μ.real (purchase ε hε false G hG) ≤ failure ε
  expanded_purchase : 1-failure ε ≤ G.μ.real (purchase ε hε true G hG)
  positive_gap : 0 < 1-2*failure ε
  purchase_gap : 1-2*failure ε ≤ G.μ.real (purchase ε hε true G hG)-
    G.μ.real (purchase ε hε false G hG)
  realized : (joint ε hε G hG).Nonempty

/-- Uniform complete existence family at exactly the printed parameter range. -/
theorem moving_family (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) : MovingFamily ε hε G hG := by
  obtain ⟨good,hm,hp,he⟩ := common_event ε hε hsmall G hG
  have hj := joint_law ε hε hsmall G hG
  refine ⟨admission hε,amplitude_eq ε,copy_carriers,
    information_eq (fun _ : Ω ↦ (1/4:ℝ)) priceCopies priceCopies_measurable,
    gain_nonconstant hε,(fun expanded ω ↦ executed_iff ε hε expanded G hG ω),
    ⟨good,hm,hp,fun ω hω expanded ↦ witness_path ε hε hsmall expanded G hG ω
      (he ω hω expanded).1 (fun t ht ↦ ((he ω hω expanded).2.1 t ht).1)
      (fun t ht ↦ ((he ω hω expanded).2.1 t ht).2) (he ω hω expanded).2.2⟩,
    hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2.1,hj.2.2.2.2.2,?_⟩
  by_contra hn
  have hempty := Set.not_nonempty_iff_eq_empty.mp hn
  rw [hempty] at hj
  simp only [measureReal_empty] at hj
  linarith [failure_small hε hsmall,hj.2.1]

end
end MindFormal.RedundantPrice
