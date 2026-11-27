import MindFormal.Example.A641Practice.PreparationInitial
import MindFormal.Example.A641Practice.PreparationEnclosure

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem returned_primary {cost : ℝ} (hc : cost∈Icc (0:ℝ) 1)
    (probe changed : Bool) (p : ℝ × FiniteActionHistory (Fin 6)) (b : Fin 2) :
    |returned cost probe changed p (if b=0 then 4 else 5)| ≤ 1/5 := by
  change |primary cost (pulseLabel p.1 p.2) (if b=0 then 4 else 5)+
    diagnostic probe changed p.1 p.2 (if b=0 then 4 else 5)| ≤ _
  cases hl : pulseLabel p.1 p.2 with
  | inr _ => fin_cases b <;> dsimp [returned,primary,diagnostic] <;> split_ifs <;> norm_num
  | inl j => fin_cases b <;> dsimp [returned,primary,diagnostic] <;>
      split_ifs <;> norm_num at * <;> rw [abs_of_nonneg (by linarith [hc.1,hc.2])] <;>
        linarith [hc.1,hc.2]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (ε noise : ℝ) (he : 0 < ε) (hn : 0 < noise)
  (cost : ℝ) (hc : cost∈Icc (0:ℝ) 1) (prep probe changed : Bool)

theorem actual_initial (z : Ω) :
    ((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z).state 0=(initial prep).val :=
  physicalGlobal_state_zero _

theorem actual_input {z : Ω}
    (hz : (experiment B hB ε noise he hn cost hc prep probe changed).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (3/2)) :
    let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
    G.input t=returned cost probe changed
      (t,actionPast t (nativeActionHistory (G.native horizon false))) := by
  dsimp only
  let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
  rw [physicalGlobal_input_eq G horizon t ht]
  change G.read (max t 0) (actionPast (max t 0) ((G.toFinite horizon).coupledHistory false).val)=_
  rw [max_eq_left ht.1,A595Carried.finite_history_native]
  change (if (experiment B hB ε noise he hn cost hc prep probe changed).own.data.toPhysicalNoiseData.Good z
    then returned cost probe changed (t,actionPast t (nativeActionHistory (G.native horizon false))) else 0)=_
  simp only [hz,ite_true]
  rfl

def loadingBound (noise : ℝ) : Coord → ℝ
  | .inr (.inr (.inr _)) => 0
  | _ => noise

/-- The exact bill has 36 relation, 12 value and 6 activity rows.
All 54 nonzero original sources are paid, and only D4 rows are noiseless. -/
theorem driver_event {b : ℝ} (hb : 0 < b) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (108*Real.exp (-(b^2/(3*noise^2)))) ≤ B.μ.real good ∧
      ∀ z∈good,(experiment B hB ε noise he hn cost hc prep probe changed).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) (3/2),∀ c,
          |((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z).driver t.toNNReal c| < b := by
  let E := experiment B hB ε noise he hn cost hc prep probe changed
  obtain ⟨good,hgm,hgp,hg⟩ := global_driver_event E (H:=horizon)
    (by simp [E,experiment,A595Carried.episodeExperiment,A595Carried.EpisodeCalendar.boundary]) (fun _ ↦ b)
    (loadingBound noise) (fun _ ↦ hb) (by
      intro z c
      change ∑ j,((mind ε noise).amplitude z c j)^2 ≤ _
      rw [amplitude_eq]
      rcases c with c | (c | (c | c)) <;> simp [PageFamily.matrix,loadingBound])
  refine ⟨good,hgm,?_,hg⟩
  change 1-min 1 _ ≤ B.μ.real good at hgp
  rw [Finset.sum_filter] at hgp
  have hsum : 1 ≤ B.μ.real good+min 1
      (36*(2*Real.exp (-(b^2/(2*noise^2*(3/2)))))+
        (6*(2*Real.exp (-(b^2/(2*noise^2*(3/2)))))+
          12*(2*Real.exp (-(b^2/(2*noise^2*(3/2))))))) := by
    simpa [loadingBound,hn.ne',Fintype.sum_sum_type,horizon] using hgp
  have hprice :
      36*(2*Real.exp (-(b^2/(2*noise^2*(3/2)))))+
        (6*(2*Real.exp (-(b^2/(2*noise^2*(3/2)))))+
          12*(2*Real.exp (-(b^2/(2*noise^2*(3/2))))))=
      108*Real.exp (-(b^2/(3*noise^2))) := by
    rw [show 2*noise^2*(3/2)=3*noise^2 by ring]
    ring
  rw [hprice] at hsum
  linarith only [hsum]

/-- The all-moving enclosure is derived on this mind's actual support
history from its own original-driver allowance. -/
theorem actual_enclosure {z : Ω} (he₁ : ε ≤ 1/1000000)
    (hz : (experiment B hB ε noise he hn cost hc prep probe changed).own.data.toPhysicalNoiseData.Good z)
    (hnoise : ∀ t∈Icc (0:ℝ) (3/2),∀ c,
      |((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z).driver t.toNNReal c| ≤
        min ε (1/10000)) :
    let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
    ∀ t∈Icc (0:ℝ) (3/2),
      (∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)) ∧
      (∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) (1001/1000)) ∧
      ‖relationBank (G.state t)‖ < 86*ε ∧ ‖valueBank (G.state t)‖ < 2 ∧
      ∀ i b,|mindValue (G.state t) i b ()-mindValue (G.state 0) i b ()| < 3*ε := by
  dsimp only
  let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
  have hd : G.data=(mind ε noise).drift := rfl
  have hi := actual_initial B hB ε noise he hn cost hc prep probe changed z
  have hxr := activity_trace_enclosure G hd
    (fun i ↦ by rw [hi];fin_cases i <;> norm_num [initial,mindActivity])
    (fun i ↦ by rw [hi];rfl)
    (fun t ht i ↦ (hnoise t ht _).trans (min_le_right _ _))
  have hbank := signed_enclosure G he he₁ hd (fun t ht ↦ (hxr t ht).1) (fun t ht ↦ (hxr t ht).2)
    (fun i j ↦ by rw [hi];rfl)
    (fun i b ↦ by rw [hi];cases prep <;> fin_cases i <;> fin_cases b <;>
      norm_num [mindValue,initial,favored])
    (fun t ht i ↦ by
      rw [actual_input B hB ε noise he hn cost hc prep probe changed hz ht]
      exact returned_bounds hc probe changed _ i)
    (fun t ht b ↦ by
      rw [actual_input B hB ε noise he hn cost hc prep probe changed hz ht]
      exact returned_primary hc probe changed _ b)
    (fun t _ i ↦ G.pulse_mem t i)
    (fun t ht c _ ↦ (hnoise t ht c).trans (min_le_left _ _))
  intro t ht
  exact ⟨(hxr t ht).1,(hxr t ht).2,(hbank t ht).1,(hbank t ht).2⟩

end
end MindFormal.A641Practice.Preparation
