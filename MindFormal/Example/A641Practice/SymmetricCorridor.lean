import MindFormal.Example.A641Practice.SymmetricTargets

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
open Preparation (relationBank valueBank)

structure Corridor (G : PhysicalGlobalData 6 2 Unit Unit) (noise : ℝ) (changed : Bool) : Prop where
  data : G.data=(mind noise).drift
  reads : G.reads=(mind noise).reads
  pause_act : G.pause false=duration
  pause_focus : G.pause true=duration/3
  initial : G.state 0=Symmetric.initial.val
  activity : ∀ t∈Icc (0:ℝ) duration,∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)
  trace : ∀ t∈Icc (0:ℝ) duration,∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) (1001/1000)
  relation : ∀ t∈Icc (0:ℝ) duration,‖relationBank (G.state t)‖ < 1/1000
  value : ∀ t∈Icc (0:ℝ) duration,‖valueBank (G.state t)‖ < 1/1000
  movement : ∀ t∈Icc (0:ℝ) duration,∀ i,
    |mindActivity (G.state t) i-mindActivity Symmetric.initial.val i| ≤ t+2*allowance
  input : ∀ t∈Icc (0:ℝ) duration,∀ i,G.input t i∈Icc (0:ℝ) 10
  cue : ∀ t∈Icc (0:ℝ) duration,G.input t 0=(if changed then 10 else 0)
  other : ∀ t∈Icc (0:ℝ) duration,∀ i : Fin 6,i≠0 → G.input t i ≤ 1/5
  noise : ∀ t∈Icc (0:ℝ) duration,∀ c,|G.driver t.toNNReal c| ≤ allowance

theorem actual_corridor {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (changed : Bool) {z : Ω}
    (hz : (experiment B hB noise hn changed Preparation.horizon).own.data.toPhysicalNoiseData.Good z)
    (hnoise : ∀ t∈Icc (0:ℝ) duration,∀ c,
      |((experiment B hB noise hn changed Preparation.horizon).supportHistory z).driver t.toNNReal c| ≤ allowance) :
    Corridor ((experiment B hB noise hn changed Preparation.horizon).supportHistory z) noise changed := by
  let G := (experiment B hB noise hn changed Preparation.horizon).supportHistory z
  have hret (t : ℝ) (ht : t∈Icc (0:ℝ) duration) : ∃ label,G.input t=received changed label := by
    refine ⟨pulseLabel t (actionPast t (nativeActionHistory (G.native Preparation.horizon false))),?_⟩
    exact actual_return B hB noise hn changed Preparation.horizon hz
      ⟨ht.1,by norm_num [Preparation.horizon,duration] at ht ⊢;linarith [ht.2]⟩
  have hu (t : ℝ) (ht : t∈Icc (0:ℝ) duration) (i : Fin 6) : G.input t i∈Icc (0:ℝ) 10 := by
    obtain ⟨label,he⟩ := hret t ht
    rw [he]
    exact received_bounds changed label i
  have ho (t : ℝ) (ht : t∈Icc (0:ℝ) duration) (i : Fin 6) (hi : i≠0) : G.input t i ≤ 1/5 := by
    obtain ⟨label,he⟩ := hret t ht
    rw [he]
    fin_cases i
    · exact False.elim (hi rfl)
    · norm_num [received]
    · norm_num [received]
    · norm_num [received]
    · dsimp [received]
      split_ifs <;> norm_num
    · dsimp [received]
      split_ifs <;> norm_num
  have henc := enclosure G (noise:=noise) rfl (actual_initial B hB noise hn changed Preparation.horizon z)
    hu (fun t ht b ↦ by
      rw [abs_of_nonneg (hu t ht _).1]
      exact ho t ht _ (by fin_cases b <;> decide)) hnoise
  refine ⟨rfl,rfl,?_,?_,actual_initial B hB noise hn changed Preparation.horizon z,
    fun t ht ↦ (henc t ht).1,fun t ht ↦ (henc t ht).2.1,
    fun t ht ↦ (henc t ht).2.2.1,fun t ht ↦ (henc t ht).2.2.2.1,
    fun t ht ↦ (henc t ht).2.2.2.2,hu,?_,ho,hnoise⟩
  · change (mind noise).pause false=duration
    norm_num [mind,A595Carried.Source.withGain,withDrive,RationalMind.toInstance,data,Preparation.data,duration]
  · change (mind noise).pause true=duration/3
    norm_num [mind,A595Carried.Source.withGain,withDrive,RationalMind.toInstance,data,Preparation.data,duration]
  · intro t ht
    obtain ⟨label,he⟩ := hret t ht
    rw [he]
    rfl

namespace Corridor
variable {G : PhysicalGlobalData 6 2 Unit Unit} {noise : ℝ} {changed : Bool}
  (C : Corridor G noise changed)
include C

theorem nu : G.data.activity.ν=1 := by rw [C.data,nu_eq]

theorem score (c : Bool) (t : ℝ) (i : Fin 6) :
    G.reads.scores c (G.realPath t) i=mindActivity (G.state t) i+
      small*(mindValue (G.state t) i 0 ()-mindValue (G.state t) i 1 ()) := by
  rw [C.reads]
  cases c <;> norm_num [mind,A595Carried.Source.withGain,withDrive,Symmetric.data,Preparation.data,
    RationalMind.toInstance,PhysicalNativeReads.scores,physicalReadState,RationalMind.readMap,
    linearRead_apply,Fin.sum_univ_succ,PhysicalGlobalData.state,small] <;> ring

theorem score_error (c : Bool) {t : ℝ} (ht : t∈Icc (0:ℝ) duration) (i : Fin 6) :
    |G.reads.scores c (G.realPath t) i-mindActivity (G.state t) i| ≤ 1/1000000 := by
  rw [C.score]
  have hv (b : Fin 2) : |mindValue (G.state t) i b ()| < 1/1000 := by
    exact (show |mindValue (G.state t) i b ()| ≤ ‖valueBank (G.state t)‖ by
      simpa only [valueBank,Real.norm_eq_abs] using norm_le_pi_norm (valueBank (G.state t)) (i,b)).trans_lt
        (C.value t ht)
  have hs := abs_sub (mindValue (G.state t) i 0 ()) (mindValue (G.state t) i 1 ())
  norm_num [small,abs_mul] at hs ⊢
  linarith [hv 0,hv 1]

theorem output_margin {t : ℝ} (ht : t∈Icc (0:ℝ) duration) (c : Bool) :
    (39/100:ℝ) < G.reads.scores c (G.realPath t) 3 ∧
      (39/100:ℝ) < mindActivity (G.state t) 3 := by
  have hm := abs_le.mp (C.movement t ht 3)
  have hs := abs_le.mp (C.score_error c ht 3)
  rw [show mindActivity Symmetric.initial.val 3=(2/5:ℝ) from rfl] at hm
  norm_num [allowance] at hm
  have htmax : t ≤ 1/100000 := ht.2
  constructor <;> linarith [hm.1,hs.1]

theorem rival_margin {t : ℝ} (ht : t∈Icc (0:ℝ) duration) (c : Bool) (i : Fin 6) (hi : i≠3) :
    G.reads.scores c (G.realPath t) i < 21/100 := by
  have hm := (abs_le.mp (C.movement t ht i)).2
  have hs := (abs_le.mp (C.score_error c ht i)).2
  have hstart : mindActivity Symmetric.initial.val i ≤ 1/5 := by
    fin_cases i <;> norm_num [Symmetric.initial,mindActivity,duration] at *
  have htmax : t ≤ 1/100000 := ht.2
  norm_num [allowance] at hm
  linarith

end Corridor
end
end MindFormal.A641Practice.Symmetric
