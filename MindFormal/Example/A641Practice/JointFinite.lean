import MindFormal.Example.A641Practice.JointComparison

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Joint
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (Coord State mind relationBank)
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (noise : ℝ) (hn : 0 < noise) (joint : Bool)

theorem actual_return {z : Ω} (hz : (experiment B hB noise hn joint).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3/2)) :
    let G := (experiment B hB noise hn joint).supportHistory z
    G.input t=returned joint (t,actionPast t (nativeActionHistory (G.native Preparation.horizon false))) := by
  dsimp only
  let G := (experiment B hB noise hn joint).supportHistory z
  rw [physicalGlobal_input_eq G Preparation.horizon t ht]
  change G.read (max t 0) (actionPast (max t 0) ((G.toFinite Preparation.horizon).coupledHistory false).val)=_
  rw [max_eq_left ht.1,A595Carried.finite_history_native]
  change (if (experiment B hB noise hn joint).own.data.toPhysicalNoiseData.Good z then
    returned joint (t,actionPast t (nativeActionHistory (G.native Preparation.horizon false))) else 0)=_
  simp only [hz,ite_true]
  rfl

theorem actual_bounds {z : Ω} (hz : (experiment B hB noise hn joint).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) duration) (i : Fin 6) :
    ((experiment B hB noise hn joint).supportHistory z).input t i∈Icc (0:ℝ) 10 := by
  rw [actual_return B hB noise hn joint hz ⟨ht.1,by norm_num [duration] at ht;linarith [ht.2]⟩]
  constructor
  · exact (program joint).nonnegative _ i
  · let G := (experiment B hB noise hn joint).supportHistory z
    let p := (t,actionPast t (nativeActionHistory (G.native Preparation.horizon false)))
    have hh := (norm_le_pi_norm (returned joint p) i).trans ((program joint).bounded p)
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans (by norm_num [program]))

theorem driver_event :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (108*Real.exp (-(allowance^2/(3*noise^2)))) ≤ B.μ.real good ∧
      ∀ z∈good,(experiment B hB noise hn joint).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) (3/2),∀ c,
          |((experiment B hB noise hn joint).supportHistory z).driver t.toNNReal c| < allowance := by
  let E := experiment B hB noise hn joint
  obtain ⟨good,hgm,hgp,hg⟩ := global_driver_event E (H:=Preparation.horizon)
    (by simp [E,experiment,A595Carried.episodeExperiment,A595Carried.EpisodeCalendar.boundary])
    (fun _ ↦ allowance) (Preparation.loadingBound noise) (fun _ ↦ by norm_num [allowance]) (by
      intro z c
      change ∑ j,((mind scale noise).amplitude z c j)^2 ≤ _
      rw [Preparation.amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,Preparation.loadingBound])
  refine ⟨good,hgm,?_,hg⟩
  change 1-min 1 _ ≤ B.μ.real good at hgp
  rw [Finset.sum_filter] at hgp
  have hs : 1 ≤ B.μ.real good+min 1
      (36*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2)))))+
        (6*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2)))))+
          12*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2))))))) := by
    simpa [Preparation.loadingBound,hn.ne',Fintype.sum_sum_type,Preparation.horizon] using hgp
  have he : 36*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2)))))+
        (6*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2)))))+
          12*(2*Real.exp (-(allowance^2/(2*noise^2*(3/2))))))=
      108*Real.exp (-(allowance^2/(3*noise^2))) := by
    rw [show 2*noise^2*(3/2)=3*noise^2 by ring]
    ring
  rw [he] at hs
  linarith only [hs]

/-- Both factors are separately presented in the control, and jointly
with the experienced consequence in the joint arm. The common zero relation
bank becomes separated at both cue links on actual full native histories. -/
def Claim (upper p : ℝ) : Prop :=
  ∃ noise,∃ hn : 0 < noise,noise < upper ∧ ∃ good : Set Ω,MeasurableSet good ∧
    1-p ≤ B.μ.real good ∧ ∀ z∈good,
      (∀ j : Fin 6,j=1 ∨ j=2 →
        mindRelation (((experiment B hB noise hn false).supportHistory z).state duration) 0 j <
          scale*duration/20 ∧ scale*duration/20 <
        mindRelation (((experiment B hB noise hn true).supportHistory z).state duration) 0 j) ∧
      ∀ joint : Bool,
        let G := (experiment B hB noise hn joint).supportHistory z
        G.state 0=initial.val ∧
        (∀ t∈Ioc (0:ℝ) duration,G.input t=teaching joint t) ∧
        ((G.native Preparation.horizon true).search 0).event=some (0,1) ∧
        ((G.native Preparation.horizon false).search 0).event=some (0,1)

theorem finite_comparison {upper p : ℝ} (hu : 0 < upper) (hp : 0 < p) : Claim B hB upper p := by
  let := B.probability
  obtain ⟨noise,hn,hupper,hprice⟩ := Preparation.noise_choice
    (by norm_num [allowance] : 0 < allowance) (half_pos hp) hu
  obtain ⟨gl,hlm,hlp,hl⟩ := driver_event B hB noise hn false
  obtain ⟨gh,hhm,hhp,hh⟩ := driver_event B hB noise hn true
  have hmass : 1-p ≤ B.μ.real (gl∩gh) := by
    have hi := measureReal_union_add_inter (μ:=B.μ) (s:=gl) hhm
    have hb : B.μ.real (gl∪gh) ≤ 1 := by simp
    have hmin := (min_le_right (1:ℝ) _).trans_lt hprice
    linarith
  have hg (z : Ω) (hz : z∈gl∩gh) (joint : Bool) :
      (experiment B hB noise hn joint).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) duration,∀ c,
          |((experiment B hB noise hn joint).supportHistory z).driver t.toNNReal c| ≤ allowance := by
    cases joint
    · exact ⟨(hl z hz.1).1,fun t ht c ↦ ((hl z hz.1).2 t
        ⟨ht.1,by norm_num [duration] at ht;linarith [ht.2]⟩ c).le⟩
    · exact ⟨(hh z hz.2).1,fun t ht c ↦ ((hh z hz.2).2 t
        ⟨ht.1,by norm_num [duration] at ht;linarith [ht.2]⟩ c).le⟩
  refine ⟨noise,hn,hupper,gl∩gh,hlm.inter hhm,hmass,fun z hz ↦ ⟨?_,?_⟩⟩
  · intro j hj
    constructor
    · exact learned_links ((experiment B hB noise hn false).supportHistory z) (noise:=noise)
        false rfl (actual_initial B hB noise hn false z)
        (fun t ht i ↦ actual_bounds B hB noise hn false (hg z hz false).1 ht i)
        (fun t ht ↦ actual_input B hB noise hn false (hg z hz false).1 ht)
        (fun t ht ↦ actual_focus B hB noise hn false z ht) (hg z hz false).2 j hj
    · exact learned_links ((experiment B hB noise hn true).supportHistory z) (noise:=noise)
        true rfl (actual_initial B hB noise hn true z)
        (fun t ht i ↦ actual_bounds B hB noise hn true (hg z hz true).1 ht i)
        (fun t ht ↦ actual_input B hB noise hn true (hg z hz true).1 ht)
        (fun t ht ↦ actual_focus B hB noise hn true z ht) (hg z hz true).2 j hj
  · intro joint
    let G := (experiment B hB noise hn joint).supportHistory z
    have hi := actual_initial B hB noise hn joint z
    exact ⟨hi,fun t ht ↦ actual_input B hB noise hn joint (hg z hz joint).1 ht,
      initial_events G hi rfl Preparation.horizon true,initial_events G hi rfl Preparation.horizon false⟩

end
end MindFormal.A641Practice.Joint
