import MindFormal.Example.ContractPresentation.Coefficients
import MindFormal.Example.ContractPresentation.Worlds
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The primitive box closes through time three, beyond log 16. The complete
returned-input world and all native modes are included in its coefficient tests. -/
namespace MindFormal.ContractPresentation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

theorem presentation_mem (reverse expanded : Bool) (mark : Option Bool) :
    presentation reverse expanded mark ∈ inputRange :=
  ⟨presentation_bounds reverse expanded mark,presentation_primary_bound reverse expanded mark⟩

theorem box_coefficients (ε : ℝ) (reverse : Bool) (s : MindState (Fin 12) 2 Unit Unit)
    (hs : InCorridorBox (start reverse).val 1 1 (20*ε) (4/5) s) :
    (∀ i, mindActivity s i ∈ Icc (0:ℝ) 1) ∧
    (∀ i, mindTrace s i () ∈ Icc (0:ℝ) 1) ∧
    (∀ i j, |mindRelation s i j| ≤ 20*ε) ∧
    (∀ i b, |mindValue s i b ()| ≤ 1) := by
  refine ⟨hs.1,fun i ↦ hs.2.1 i (),?_,?_⟩
  · intro i j
    simpa [start,mindRelation] using hs.2.2.1 i j
  · intro i b
    have hv := hs.2.2.2 i b ()
    have hh := abs_le.mp hv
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

def box (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (reverse expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    OwnBox (experiment ε hε reverse expanded G hG) 3 where
  starts := {start reverse}
  inputs := inputRange
  X := 1
  Xr := 1
  ρW := 20*ε
  ρv := 4/5
  KW := 6*ε
  Kv := 50*ε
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
    obtain ⟨hx,hr,hW,hv⟩ := box_coefficients ε reverse s hb
    exact (writer_bounds hε hsmall s hx hr hW hv u q hu hq).1 i j
  value_cap := by
    rintro _ rfl s hb u q _ hu hq i b t
    obtain ⟨hx,hr,hW,hv⟩ := box_coefficients ε reverse s hb
    cases t
    exact (writer_bounds hε hsmall s hx hr hW hv u q hu hq).2 i b
  loading_cap := by
    intro s0 _ s _ _ u q _ _ _ c
    change ∑ j, ((mind ε).amplitude (s,u,q) c j)^2 ≤ _
    simp only [amplitude_eq]
    rcases c with c | (c | (c | c)) <;> simp [loading]
  close_W := by norm_num; linarith
  close_v := by norm_num; linarith
  close_x := by
    rintro _ rfl i
    change max (mindActivity (start reverse).val i) (1-((1/20:ℚ):ℝ))+2*ε ≤ 1
    dsimp [start,mindActivity]
    split_ifs <;> norm_num <;> linarith
  stream := univ
  stream_measurable := MeasurableSet.univ
  failure := 0
  stream_mass := by let := G.probability; simp [experiment]
  start_mem := fun _ _ ↦ rfl
  world_mem := fun _ _ _ _ _ _ ↦ presentation_mem _ _ _

/-- There are 144 relation, 12 activity, and 24 value bills, and no trace bill. -/
theorem box_error (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (reverse expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    (box ε hε hsmall reverse expanded G hG).errorProbability =
      min 1 (360*Real.exp (-(1/(6*ε^2)))) := by
  simp only [OwnBox.errorProbability]
  change min 1 (0+∑ c ∈ Finset.univ.filter (fun c ↦ loading ε c ≠ 0),
    2*Real.exp (-(ε^2/(2*loading ε c^2*3)))) = _
  simp only [zero_add]
  congr 1
  have he : ε^2/(2*(ε^2)^2*3) = 1/(6*ε^2) := by field_simp [hε.ne']; ring
  simp [Finset.sum_filter,loading,hε.ne',Fintype.sum_sum_type,he]
  ring

/-- The original own-noise enclosure is a conclusion, with the printed failure price. -/
theorem finite_event (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000) (reverse expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := experiment ε hε reverse expanded G hG
    ∃ good : Set Ω, MeasurableSet good ∧
      1-360*Real.exp (-(1/(6*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0:ℝ) 3,
          InCorridorBox (start reverse).val 1 1 (20*ε) (4/5) ((E.supportHistory ω).state t) ∧
          ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < ε := by
  dsimp only
  obtain ⟨good,hm,_,hp,hgood⟩ := (box ε hε hsmall reverse expanded G hG).event (by rfl)
  rw [box_error] at hp
  change 1-min 1 (360*Real.exp (-(1/(6*ε^2)))) ≤ G.μ.real good at hp
  exact ⟨good,hm,(by linarith [min_le_right (1:ℝ) (360*Real.exp (-(1/(6*ε^2))))]),hgood⟩

end
end MindFormal.ContractPresentation
