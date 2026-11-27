import MindFormal.Example.RedundantPrice.Coefficients
import MindFormal.Example.RedundantPrice.Worlds
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! A box around the nonzero entering cue link. All native modes and all later
bounded contractual returns satisfy the caps; the stochastic test ends at log 16. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

def duration : ℝ≥0 := ⟨horizon,horizon_pos.le⟩

theorem presentation_mem (expanded : Bool) (mark : Option Bool) :
    presentation expanded mark ∈ inputRange :=
  ⟨presentation_bounds expanded mark,presentation_primary_bound expanded mark⟩

theorem box_coefficients (ε : ℝ) (s : MindState (Fin 13) 2 Unit Unit)
    (hs : InCorridorBox start.val 1 1 (30*ε) (4/5) s) :
    (∀ i,mindActivity s i ∈ Icc (0:ℝ) 1) ∧
    (∀ i,mindTrace s i () ∈ Icc (0:ℝ) 1) ∧
    (∀ i j,|mindRelation s i j-mindRelation start.val i j| ≤ 30*ε) ∧
    (∀ i b,|mindValue s i b ()| ≤ 1) := by
  refine ⟨hs.1,fun i ↦ hs.2.1 i (),hs.2.2.1,?_⟩
  intro i b
  have hh := abs_le.mp (hs.2.2.2 i b ())
  dsimp only [mindValue,start] at hh ⊢
  split_ifs at hh <;> exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

def loading (ε : ℝ) : Coord → ℝ
  | .inr (.inr (.inr _)) => 0
  | _ => ε^2

def constantNoise (ε : ℝ) : ConstantInstanceNoise (mind ε) where
  matrix := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=c then ε^2 else 0
  constant := fun z ↦ by funext c j; exact amplitude_eq ε z c j

variable {Ω : Type*} [MeasurableSpace Ω]

def box (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    OwnBox (experiment ε hε expanded G hG) duration where
  starts := {start}
  inputs := inputRange
  X := 1
  Xr := 1
  ρW := 30*ε
  ρv := 4/5
  KW := (93/10)*ε
  Kv := 54*ε
  ϖx := ε
  ϖW := ε
  ϖv := ε
  lam := 1
  allowance := fun _ ↦ ε
  loading := loading ε
  allowance_pos := fun _ ↦ hε
  allowance_x := fun _ ↦ le_rfl
  allowance_W := fun _ _ ↦ le_rfl
  allowance_v := fun _ _ _ ↦ le_rfl
  trace_cap := le_rfl
  trace_start := by rintro _ rfl i l; dsimp [start,mindTrace]; split_ifs <;> norm_num
  rate_cap := by
    intro l; norm_num [experiment,mind,EquationInstance.drift,RationalMind.toInstance,data]
  KW_nonneg := by positivity
  Kv_nonneg := by positivity
  relation_cap := by
    rintro _ rfl s hb u q _ hu hq i j
    obtain ⟨hx,hr,hW,hv⟩ := box_coefficients ε s hb
    exact (writer_bounds hε hsmall s hx hr hW hv u q hu hq).1 i j
  value_cap := by
    rintro _ rfl s hb u q _ hu hq i b t
    obtain ⟨hx,hr,hW,hv⟩ := box_coefficients ε s hb
    cases t
    exact (writer_bounds hε hsmall s hx hr hW hv u q hu hq).2 i b
  loading_cap := by
    intro s0 _ s _ _ u q _ _ _ c
    change ∑ j, ((mind ε).amplitude (s,u,q) c j)^2 ≤ _
    simp only [amplitude_eq]
    rcases c with c | (c | (c | c)) <;> simp [loading]
  close_W := by
    change (93/10)*ε*horizon+ε < 30*ε
    nlinarith [horizon_lt_three]
  close_v := by
    change 54*ε*horizon+ε < 4/5
    nlinarith [horizon_lt_three]
  close_x := by
    rintro _ rfl i
    change max (mindActivity start.val i) (1-((1/20:ℚ):ℝ))+2*ε ≤ 1
    dsimp [start,mindActivity]
    split_ifs <;> norm_num <;> linarith
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by let := G.probability; simp [experiment]
  start_mem := fun _ _ ↦ rfl
  world_mem := fun _ _ _ _ _ _ ↦ presentation_mem _ _

def failure (ε : ℝ) : ℝ := 416*Real.exp (-(1/(6*ε^2)))

/-- 169 relations, thirteen activities and 26 values share one union bound. -/
theorem box_error (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (box ε hε hsmall expanded G hG).errorProbability ≤ failure ε := by
  unfold OwnBox.errorProbability
  change min 1 (0+∑ c ∈ Finset.univ.filter (fun c ↦ loading ε c ≠ 0),
    2*Real.exp (-(ε^2/(2*loading ε c^2*horizon)))) ≤ _
  apply (min_le_right _ _).trans
  have he : ε^2/(2*(ε^2)^2*horizon) = 1/(2*ε^2*horizon) := by
    field_simp [hε.ne',horizon_pos.ne']
  have hsum : (0+∑ c ∈ Finset.univ.filter (fun c ↦ loading ε c ≠ 0),
      2*Real.exp (-(ε^2/(2*loading ε c^2*horizon)))) =
      416*Real.exp (-(1/(2*ε^2*horizon))) := by
    simp [Finset.sum_filter,loading,hε.ne',Fintype.sum_sum_type,he]
    ring
  rw [hsum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hd : 0 < 2*ε^2*horizon := mul_pos (by positivity) horizon_pos
  have hD : 0 < 6*ε^2 := by positivity
  have hh := (one_div_le_one_div hD hd).mpr
    (show 2*ε^2*horizon ≤ 6*ε^2 by nlinarith [horizon_lt_three])
  exact neg_le_neg hh

theorem finite_event (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := experiment ε hε expanded G hG
    ∃ good : Set Ω, MeasurableSet good ∧ 1-failure ε ≤ G.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0:ℝ) horizon,
          InCorridorBox start.val 1 1 (30*ε) (4/5) ((E.supportHistory ω).state t) ∧
          ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < ε := by
  dsimp only
  obtain ⟨good,hm,_,hp,hgood⟩ := (box ε hε hsmall expanded G hG).event
    (show duration ≤ (experiment ε hε expanded G hG).horizon from
      horizon_lt_three.le.trans (by norm_num [experiment]))
  have he := box_error ε hε hsmall expanded G hG
  change 1-(box ε hε hsmall expanded G hG).errorProbability ≤ G.μ.real good at hp
  exact ⟨good,hm,(by linarith),hgood⟩

end
end MindFormal.RedundantPrice
