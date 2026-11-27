import MindFormal.Example.A641Practice.RecruitmentTarget

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Recruitment
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (Coord State mind relationBank)
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (noise : ℝ) (hn : 0 < noise)

theorem actual_return {z : Ω} (hz : (experiment B hB noise hn).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3/2)) :
    let G := (experiment B hB noise hn).supportHistory z
    G.input t=returned (t,actionPast t (nativeActionHistory (G.native Preparation.horizon false))) := by
  dsimp only
  let G := (experiment B hB noise hn).supportHistory z
  rw [physicalGlobal_input_eq G Preparation.horizon t ht]
  change G.read (max t 0) (actionPast (max t 0) ((G.toFinite Preparation.horizon).coupledHistory false).val)=_
  rw [max_eq_left ht.1,A595Carried.finite_history_native]
  change (if (experiment B hB noise hn).own.data.toPhysicalNoiseData.Good z then
    returned (t,actionPast t (nativeActionHistory (G.native Preparation.horizon false))) else 0)=_
  simp only [hz,ite_true]
  rfl

theorem actual_bounds {z : Ω} (hz : (experiment B hB noise hn).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) duration) (i : Fin 6) :
    ((experiment B hB noise hn).supportHistory z).input t i∈Icc (0:ℝ) 10 := by
  rw [actual_return B hB noise hn hz ⟨ht.1,by norm_num [duration] at ht;linarith [ht.2]⟩]
  constructor
  · exact program.nonnegative _ i
  · let G := (experiment B hB noise hn).supportHistory z
    let p := (t,actionPast t (nativeActionHistory (G.native Preparation.horizon false)))
    have hh := (norm_le_pi_norm (returned p) i).trans (program.bounded p)
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans (by norm_num [program]))

theorem driver_event :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (108*Real.exp (-(allowance^2/(3*noise^2)))) ≤ B.μ.real good ∧
      ∀ z∈good,(experiment B hB noise hn).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) (3/2),∀ c,
          |((experiment B hB noise hn).supportHistory z).driver t.toNNReal c| < allowance := by
  let E := experiment B hB noise hn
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

theorem initial_prediction {z : Ω} (hz : (experiment B hB noise hn).own.data.toPhysicalNoiseData.Good z) :
    actualError ((experiment B hB noise hn).supportHistory z) 1 0=0 := by
  let G := (experiment B hB noise hn).supportHistory z
  have hd : G.data=(mind scale noise).drift := rfl
  have hi := actual_initial B hB noise hn z
  have he := initial_events G hi (noise:=noise) rfl Preparation.horizon true
  have hp : 0 < G.pause true := G.pause_pos true
  have hq := A595Carried.first_focus G Preparation.horizon 0 he
    (t:=0) ⟨le_rfl,Preparation.horizon.coe_nonneg⟩ hp
  have hu : G.input 0 1=0 := by
    rw [actual_return B hB noise hn hz (by norm_num)]
    change background 1+Preparation.returned 0 false false _ 1=0
    rw [Preparation.returned_core _ _ _ _ 1 (by decide)]
    norm_num [background,Preparation.diagnostic]
  unfold actualError
  rw [hu,hq,hi,hd]
  norm_num [initial,mindRelation,heldMode,Preparation.mind,A595Carried.Source.withOutput,
    A595Carried.Source.withAttention,A595Carried.Source.withGain,Preparation.scaledPresence,
    Preparation.pageDrive,EquationInstance.drift,PageFamily.drive,Preparation.data,RationalMind.toInstance,
    Saturation.ratio]

/-- A supplied retained self-relation recruits an initially unaware,
unpresented candidate with any prescribed finite confidence. An exact
current receiver prediction and a native search won by another content
coexist with that later recruitment. No external factual correctness or
acquisition of the self-relation is asserted. -/
def Claim (upper p : ℝ) : Prop :=
  ∃ noise,∃ hn : 0 < noise,noise < upper ∧∃ good : Set Ω,MeasurableSet good ∧
    1-p ≤ B.μ.real good ∧ ∀ z∈good,
      let G := (experiment B hB noise hn).supportHistory z
      mindRelation (G.state 0) 3 3=10 ∧ mindActivity (G.state 0) 3 < 1/5 ∧
      (1/5:ℝ) < mindActivity (G.state duration) 3 ∧
      (∀ t∈Ioc (0:ℝ) duration,G.input t=background) ∧
      ((G.native Preparation.horizon true).search 0).event=some (0,0) ∧
      ((G.native Preparation.horizon false).search 0).event=some (0,0) ∧
      actualError G 1 0=0

theorem finite_recruitment {upper p : ℝ} (hu : 0 < upper) (hp : 0 < p) : Claim B hB upper p := by
  obtain ⟨noise,hn,hupper,hprice⟩ := Preparation.noise_choice (by norm_num [allowance] : 0 < allowance) hp hu
  obtain ⟨good,hgm,hgp,hg⟩ := driver_event B hB noise hn
  refine ⟨noise,hn,hupper,good,hgm,?_,?_⟩
  · have hh := (min_le_right (1:ℝ) _).trans_lt hprice
    linarith
  · intro z hz
    let G := (experiment B hB noise hn).supportHistory z
    have hi := actual_initial B hB noise hn z
    have hc := recruitment G (noise:=noise) rfl hi
      (fun t ht i ↦ actual_bounds B hB noise hn (hg z hz).1 ht i)
      (fun t ht ↦ actual_input B hB noise hn (hg z hz).1 ht)
      (fun t ht c ↦ ((hg z hz).2 t ht c).le)
    refine ⟨?_,hc.1,hc.2,fun t ht ↦ actual_input B hB noise hn (hg z hz).1 ht,
      initial_events G hi rfl Preparation.horizon true,
      initial_events G hi rfl Preparation.horizon false,initial_prediction B hB noise hn (hg z hz).1⟩
    rw [hi,initial_W]
    norm_num

end
end MindFormal.A641Practice.Recruitment
