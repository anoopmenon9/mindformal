import MindFormal.Example.A641Practice.SymmetricFields
import MindFormal.Run.A641Practice.Relabel

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def exchange : Equiv.Perm (Fin 6) := Equiv.swap 1 2

/-- Numerical Fin priority is interpreted in each mind's encoding. The
physical content names, including the meaning of the later probe, stay fixed. -/
def encoding (first : Bool) : Equiv.Perm (Fin 6) := if first then Equiv.refl _ else exchange

theorem exchange_ports : exchange 0=0 ∧ exchange 1=2 ∧ exchange 2=1 ∧
    exchange 3=3 ∧ exchange 4=4 ∧ exchange 5=5 := by decide +kernel

def semanticState (first : Bool) (s : State) : State := Relabel.state (encoding first) s
def semanticInput (first : Bool) (u : Fin 6 → ℝ) : Fin 6 → ℝ := u ∘ encoding first
def semanticPriority (first : Bool) (i j : Fin 6) : Prop := encoding first i ≤ encoding first j
def semanticLoading (first : Bool) (noise : ℝ) (z : InstanceArguments 6 2 Unit Unit) (c j : Coord) : ℝ :=
  (mind noise).amplitude z (Relabel.coordinate (encoding first) c) (Relabel.coordinate (encoding first) j)
def semanticEvent (first : Bool) (ev : Option (ℝ × Fin 6)) : Option (ℝ × Fin 6) :=
  ev.map (fun p ↦ (p.1,(encoding first).symm p.2))

theorem complete_state_transport (s : State) :
    semanticState false s=Relabel.state exchange (semanticState true s) := by
  simp [semanticState,encoding]

theorem complete_loading_transport (noise : ℝ) (z : InstanceArguments 6 2 Unit Unit) (c j : Coord) :
    semanticLoading false noise z c j=
      semanticLoading true noise z (Relabel.coordinate exchange c) (Relabel.coordinate exchange j) := by
  simp [semanticLoading,encoding]

theorem priority_transport (i j : Fin 6) :
    semanticPriority false i j ↔ semanticPriority true (exchange i) (exchange j) := Iff.rfl

/-- The transported order is exactly the order used by the installed
native search, including ties; it is never replaced by a supplied winner. -/
theorem actual_priority {guard score : ℝ → Fin 6 → ℝ} {r H t : ℝ}
    (S : NativeSearch guard score r H) (first : Bool) (i : Fin 6)
    (he : S.event=some (t,encoding first i)) (j : Fin 6)
    (hq : 0 ≤ guard t (encoding first j))
    (hs : score t (encoding first j)=score t (encoding first i)) : semanticPriority first i j :=
  S.priority t (encoding first i) he (encoding first j) hq hs

theorem common_semantic_initial :
    mindActivity (semanticState true initial.val) 1=1/5 ∧
    mindActivity (semanticState true initial.val) 2=1/50 ∧
    mindActivity (semanticState false initial.val) 1=1/50 ∧
    mindActivity (semanticState false initial.val) 2=1/5 ∧
    semanticState false initial.val=Relabel.state exchange initial.val := by
  norm_num [semanticState,encoding,Relabel.activity,exchange,initial,mindActivity,Relabel.state,
    Relabel.coordinate,Equiv.swap_apply_def]

theorem reward_invariant (noise : ℝ) (u : Fin 6 → ℝ) :
    (mind noise).drift.reward (u ∘ exchange)=(mind noise).drift.reward u := by
  funext b
  rw [reward_eq,reward_eq]
  simp only [Function.comp_apply]
  fin_cases b <;> norm_num [exchange,Equiv.swap_apply_def]

/-- This is the original full equation after the semantic swap, for any
state and input, without a probability event or a held writer. -/
theorem full_equivariance (noise : ℝ) (s : State) (u q : Fin 6 → ℝ) :
    assembledDrift (mind noise).drift (u ∘ exchange) (q ∘ exchange) (Relabel.state exchange s)=
      Relabel.state exchange (assembledDrift (mind noise).drift u q s) :=
  Relabel.drift exchange _ s u q (reward_invariant noise u)

def FixedPort := {i : Fin 6 // exchange i=i}
def FixedCoordinate := {c : Coord // Relabel.coordinate exchange c=c}

theorem fixed_encoding (first : Bool) (i : FixedPort) : encoding first i.val=i.val := by
  cases first
  · exact i.property
  · rfl

theorem fixed_coordinate_encoding (first : Bool) (c : FixedCoordinate) :
    Relabel.coordinate (encoding first) c.val=c.val := by
  cases first
  · exact c.property
  · exact Relabel.coordinate_refl c.val

theorem actual_output_fixed (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hr : G.reads=(mind noise).reads) (H : ℝ≥0) (k : ℕ) {t : ℝ} {i : Fin 6}
    (he : ((G.native H false).search k).event=some (t,i)) : i=3 := by
  have hq := (((G.native H false).search k).attained t i he).2.2
  rw [hr] at hq
  by_contra hi
  have hm : (mind noise).reads.outputs i=false := by
    simp [mind,A595Carried.Source.withGain,withDrive,data,Preparation.data,RationalMind.toInstance,hi]
  norm_num [PhysicalNativeReads.guards,hm] at hq

theorem action_record_transport (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hr : G.reads=(mind noise).reads) (H : ℝ≥0) (k : ℕ) :
    semanticEvent true ((G.native H false).search k).event=
      semanticEvent false ((G.native H false).search k).event := by
  cases he : ((G.native H false).search k).event with
  | none => simp [semanticEvent]
  | some p =>
    rcases p with ⟨t,i⟩
    have hi := actual_output_fixed G hr H k he
    subst i
    norm_num [semanticEvent,encoding,exchange,Equiv.swap_apply_def]

def observedSlot (ev : Option (ℝ × Fin 6)) : ActionSlot (Fin 6) :=
  match ev with
  | none => emptyActionSlot _
  | some p => (p.1,Sum.inl p.2)

abbrev BaselineRecordType :=
  (ℝ → FixedCoordinate → ℝ) × (ℝ → FixedPort → ℝ) × (ℕ → ActionSlot (Fin 6))

/-- The maximal record of coordinates fixed by the permutation, fixed
physical input ports, and every actual action. Latent exchanged contents
are outside the declared baseline observation instrument. -/
def baselineRecord (G : PhysicalGlobalData 6 2 Unit Unit) (H : ℝ≥0) (first : Bool) : BaselineRecordType :=
  ((fun (t : ℝ) (c : FixedCoordinate) ↦ semanticState first (G.state t) c.val),
    (fun (t : ℝ) (i : FixedPort) ↦ semanticInput first (G.input t) i.val),
    (fun k : ℕ ↦ observedSlot (semanticEvent first ((G.native H false).search k).event)))

/-- Exact pathwise equality for every calendar horizon and every native
path, including paths outside all finite excursion certificates. -/
theorem exact_baseline_record (G : PhysicalGlobalData 6 2 Unit Unit) {noise : ℝ}
    (hr : G.reads=(mind noise).reads) (H : ℝ≥0) :
    baselineRecord G H true=baselineRecord G H false := by
  apply Prod.ext
  · funext t c
    change G.state t (Relabel.coordinate (encoding true) c.val)=
      G.state t (Relabel.coordinate (encoding false) c.val)
    rw [fixed_coordinate_encoding,fixed_coordinate_encoding]
  · apply Prod.ext
    · funext t i
      change G.input t (encoding true i.val)=G.input t (encoding false i.val)
      rw [fixed_encoding,fixed_encoding]
    · funext k
      exact congrArg observedSlot (action_record_transport G hr H k)

def baselineLaw {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (H : ℝ≥0) (first : Bool) :
    Measure BaselineRecordType :=
  Measure.map (fun z ↦ baselineRecord ((experiment B hB noise hn false H).supportHistory z) H first) B.μ

theorem exact_baseline_law {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (H : ℝ≥0) :
    baselineLaw B hB noise hn H true=baselineLaw B hB noise hn H false := by
  unfold baselineLaw
  congr 1
  funext z
  exact exact_baseline_record _ (noise:=noise) rfl H

/-- Any four fixed tests of the declared measured law agree, whenever
those tests are defined. No test is asserted to pass an exact standard. -/
theorem four_tests_equal {Ω V : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (noise : ℝ) (hn : 0 < noise) (H : ℝ≥0)
    (test : Fin 4 → Measure BaselineRecordType → V) :
    (fun k ↦ test k (baselineLaw B hB noise hn H true))=
      (fun k ↦ test k (baselineLaw B hB noise hn H false)) := by
  rw [exact_baseline_law]

def semanticProbe : Readiness.Instrument 6 := {(0,1,3)}
def codedProbe (first : Bool) : Readiness.Instrument 6 :=
  semanticProbe.image (fun q ↦ (encoding first q.1,encoding first q.2.1,encoding first q.2.2))

theorem physical_probe_fixed :
    codedProbe true={(0,1,3)} ∧ codedProbe false={(0,2,3)} := by
  norm_num [codedProbe,semanticProbe,encoding,exchange,Equiv.swap_apply_def]

end
end MindFormal.A641Practice.Symmetric
