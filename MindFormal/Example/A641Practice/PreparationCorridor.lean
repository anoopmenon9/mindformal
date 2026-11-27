import MindFormal.Example.A641Practice.PreparationTargets
import MindFormal.Example.A641Practice.PreparationInputs
import MindFormal.Example.TaskPreparations.DetectionMargins
import Mathlib.Topology.Order.DenselyOrdered

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Primitive identities and the proved full-state enclosure. No response,
crossing, winner, or prescribed native pulse is a field. -/
structure Corridor (G : PhysicalGlobalData 6 2 Unit Unit) (ε noise : ℝ)
    (prep probe changed : Bool) : Prop where
  positive : 0 < ε
  small : ε ≤ 1/1000000
  data : G.data=(mind ε noise).drift
  reads : G.reads=(mind ε noise).reads
  pause : G.pause false=1
  initial : G.state 0=(initial prep).val
  activity : ∀ t∈Icc (0:ℝ) (3/2),∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)
  relation : ∀ t∈Icc (0:ℝ) (3/2),‖relationBank (G.state t)‖ ≤ 86*ε
  value : ∀ t∈Icc (0:ℝ) (3/2),∀ i b,
    |mindValue (G.state t) i b ()-mindValue (G.state 0) i b ()| ≤ 3*ε
  input : ∀ t∈Icc (0:ℝ) (3/2),∀ i,G.input t i∈Icc (0:ℝ) 10
  primary : ∀ t∈Icc (0:ℝ) (3/2),∀ b : Fin 2,G.input t (if b=0 then 4 else 5) ≤ 1/5
  diagnostic : ∀ t∈Icc (0:ℝ) (3/2),G.input t 0=0 ∧ G.input t 1=0 ∧
    G.input t 2=(if changed ∧ 1 ≤ t then 10 else 0) ∧
    G.input t 3=(if changed ∧ 1 ≤ t ∧ prep=probe then 10 else 0)
  noise : ∀ t∈Icc (0:ℝ) (3/2),∀ c,|G.driver t.toNNReal c| ≤ ε

theorem actual_corridor {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (ε noise : ℝ) (he : 0 < ε) (hn : 0 < noise)
    (he₁ : ε ≤ 1/1000000) (cost : ℝ) (hc : cost∈Icc (0:ℝ) 1) (prep probe changed : Bool)
    {z : Ω} (hz : (experiment B hB ε noise he hn cost hc prep probe changed).own.data.toPhysicalNoiseData.Good z)
    (hnoise : ∀ t∈Icc (0:ℝ) (3/2),∀ c,
      |((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z).driver t.toNNReal c| ≤ ε) :
    Corridor ((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z)
      ε noise prep probe changed := by
  have henc := actual_enclosure B hB ε noise he hn cost hc prep probe changed he₁ hz
    (fun t ht c ↦ le_min (hnoise t ht c) ((hnoise t ht c).trans (by linarith)))
  refine ⟨he,he₁,rfl,rfl,?_,actual_initial B hB ε noise he hn cost hc prep probe changed z,
    fun t ht ↦ (henc t ht).1,fun t ht ↦ (henc t ht).2.2.1.le,
    fun t ht i b ↦ (henc t ht).2.2.2.2 i b |>.le,?_,?_,
    fun t ht ↦ actual_inputs B hB ε noise he hn cost hc prep probe changed hz ht,hnoise⟩
  · change (mind ε noise).pause false=1
    norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,scaledPresence,pageDrive,RationalMind.toInstance,data]
  · intro t ht i
    rw [actual_input B hB ε noise he hn cost hc prep probe changed hz ht]
    exact returned_bounds hc probe changed _ i
  · intro t ht b
    rw [actual_input B hB ε noise he hn cost hc prep probe changed hz ht]
    exact le_trans (le_abs_self _) (returned_primary hc probe changed _ b)

namespace Corridor
variable {G : PhysicalGlobalData 6 2 Unit Unit} {ε noise : ℝ} {prep probe changed : Bool}
  (C : Corridor G ε noise prep probe changed)
include C

theorem nu : G.data.activity.ν=10 := by
  rw [C.data]
  norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,Preparation.data]

theorem zero {t : ℝ} (ht : t∈Icc (0:ℝ) (3/2)) (i : Fin 6) (hi : G.input t i=0) :
    G.target i t=0 := by
  unfold PhysicalGlobalData.target
  rw [C.data]
  exact zero_target C.positive.le C.small noise _ _ _ (C.activity t ht) (C.relation t ht)
    (fun j ↦ (C.input t ht j).1) (G.pulse_mem t) i hi

theorem driver_increment {a t : ℝ} (ha : a∈Icc (0:ℝ) (3/2))
    (ht : t∈Icc (0:ℝ) (3/2)) (i : Fin 6) :
    |G.driver t.toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i))| ≤ 2*ε := by
  exact (abs_sub _ _).trans (by linarith [C.noise t ht (.inr (.inl i)),C.noise a ha (.inr (.inl i))])

theorem zero_activity {t : ℝ} (ht : t∈Icc (0:ℝ) (3/2)) (i : Fin 6)
    (hz : ∀ r∈Ioc (0:ℝ) t,G.input r i=0) :
    mindActivity (G.state t) i ≤ mindActivity (G.state 0) i*Real.exp (-10*t)+4*ε := by
  have hb := G.activity_from_bounds i (a:=0) (lo:=0) (hi:=0) (b:=2*ε) (by norm_num) ht.1 (by norm_num) (by norm_num)
    (by norm_num) (by linarith [C.positive])
    (fun r hr ↦ by rw [C.zero ⟨hr.1.le,hr.2.trans ht.2⟩ i (hz r hr)];exact ⟨le_rfl,le_rfl⟩)
    (fun r hr ↦ C.driver_increment ⟨le_rfl,by norm_num⟩ ⟨hr.1,hr.2.trans ht.2⟩ i)
  have hu := hb.2
  simp only [referenceActivity,C.nu,sub_zero,zero_add] at hu
  linarith

theorem before_onset (i : Fin 6) (hi : i=2 ∨ i=3) :
    mindActivity (G.state 1) i ≤ 4*ε := by
  have hclosed : IsClosed {t : ℝ | mindActivity (G.state t) i ≤ 4*ε} :=
    isClosed_le ((continuous_apply _).comp G.state.continuous) continuous_const
  have hs : Ico (0:ℝ) 1 ⊆ {t : ℝ | mindActivity (G.state t) i ≤ 4*ε} := by
    intro t ht
    have hb := C.zero_activity ⟨ht.1,by linarith [ht.2]⟩ i (fun r hr ↦ by
      rcases hi with rfl | rfl
      · rw [(C.diagnostic r ⟨hr.1.le,by linarith [hr.2,ht.2]⟩).2.2.1]
        simp [show ¬1 ≤ r by linarith [hr.2,ht.2]]
      · rw [(C.diagnostic r ⟨hr.1.le,by linarith [hr.2,ht.2]⟩).2.2.2]
        simp [show ¬1 ≤ r by linarith [hr.2,ht.2]])
    rw [C.initial] at hb
    rcases hi with rfl | rfl <;> simpa [Preparation.initial,mindActivity] using hb
  apply hclosed.closure_subset_iff.mpr hs
  rw [closure_Ico (by norm_num : (0:ℝ)≠1)]
  exact ⟨by norm_num,le_rfl⟩

theorem score (t : ℝ) (c : Bool) (i : Fin 6) :
    G.reads.scores c (G.realPath t) i=mindActivity (G.state t) i+
      (1/20)*(Real.tanh (mindValue (G.state t) i 0 ())-
        Real.tanh (mindValue (G.state t) i 1 ())) := by
  rw [C.reads]
  cases c <;> rfl

theorem score_upper (t : ℝ) (c : Bool) (i : Fin 6) :
    G.reads.scores c (G.realPath t) i < mindActivity (G.state t) i+1/10 := by
  rw [C.score]
  have h0 := abs_lt.mp (Real.abs_tanh_lt_one (mindValue (G.state t) i 0 ()))
  have h1 := abs_lt.mp (Real.abs_tanh_lt_one (mindValue (G.state t) i 1 ()))
  linarith [h0.2,h1.1]

theorem diagnostic_score {t : ℝ} (ht : t∈Icc (0:ℝ) (3/2)) (c : Bool) (i : Fin 6)
    (hi : i=2 ∨ i=3) :
    |G.reads.scores c (G.realPath t) i-mindActivity (G.state t) i| ≤ (3/10)*ε := by
  have hv (b : Fin 2) : |mindValue (G.state t) i b ()| ≤ 3*ε := by
    have hh := C.value t ht i b
    rw [C.initial] at hh
    rcases hi with rfl | rfl <;> cases prep <;> simpa [Preparation.initial,mindValue,favored] using hh
  have hh (b : Fin 2) : |Real.tanh (mindValue (G.state t) i b ())| ≤ 3*ε := by
    have hb := Saturation.tanh_lipschitz.dist_le_mul (mindValue (G.state t) i b ()) 0
    simpa [Real.dist_eq] using hb.trans (by simpa [Real.dist_eq] using hv b)
  rw [C.score,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/20)]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _ |>.trans (add_le_add (hh 0) (hh 1)))
    (by norm_num : (0:ℝ)≤1/20)).trans (by ring_nf;exact le_rfl)

theorem preparer_below {t : ℝ} (ht : t∈Icc (1:ℝ) (3/2)) (i : Fin 6) (hi : i=0 ∨ i=1) :
    G.reads.scores false (G.realPath t) i < 1/4 := by
  have hx := C.zero_activity ⟨by linarith [ht.1],ht.2⟩ i (fun r hr ↦ by
    rcases hi with rfl | rfl
    · exact (C.diagnostic r ⟨hr.1.le,hr.2.trans ht.2⟩).1
    · exact (C.diagnostic r ⟨hr.1.le,hr.2.trans ht.2⟩).2.1)
  have hs := C.score_upper t false i
  have he : Real.exp (-10*t) < 1/50 :=
    (Real.exp_le_exp.mpr (by linarith [ht.1])).trans_lt TaskPreparations.exp_neg_four
  have hinit : mindActivity (Preparation.initial prep).val i=1/2 := by
    rcases hi with rfl | rfl <;> rfl
  rw [C.initial,hinit] at hx
  linarith [C.small]

theorem diagnostic_target (hchanged : changed=true) (hsame : prep=probe)
    {t : ℝ} (ht : t∈Icc (1:ℝ) (3/2)) (i : Fin 6) (hi : i=2 ∨ i=3) :
    G.target i t∈Ioo (45/100:ℝ) (47/100) := by
  have ht' : t∈Icc (0:ℝ) (3/2) := ⟨by linarith [ht.1],ht.2⟩
  have hd := C.diagnostic t ht'
  unfold PhysicalGlobalData.target
  rw [C.data]
  apply diagnostic_targets C.positive.le C.small noise _ _ _ (C.activity t ht')
    (C.relation t ht') (fun j ↦ (C.input t ht' j).1) (G.pulse_mem t)
    hd.1 hd.2.1
  · simpa [hchanged,ht.1] using hd.2.2.1
  · simpa [hchanged,ht.1,hsame] using hd.2.2.2
  · simpa using C.primary t ht' 0
  · simpa using C.primary t ht' 1
  · exact hi

end Corridor
end
end MindFormal.A641Practice.Preparation
