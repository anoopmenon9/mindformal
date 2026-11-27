import MindFormal.Example.A641Awareness.ZeroTargets
import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ParameterFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BigOperators
abbrev Coord := UnconfinedLearning.Coord
abbrev Parameters := ZeroTargets.Parameters

/-- The full smooth native family retains all original writers and reads;
only the declared rate, horizon, trace rate and awareness bar are parameters. -/
def mind (P : Parameters) : EquationInstance 1 2 Unit Unit Coord :=
  { UnconfinedLearning.mind P.noise with
    activity := ⟨P.rate,1,1/4,P.rate_pos,by norm_num,by norm_num,by norm_num⟩
    reads := { UnconfinedLearning.reads with
      awarenessBar := P.awareness
      attentionBar := 10 }
    τ := fun _ ↦ P.horizon
    rate := fun _ ↦ P.trace }

theorem admission (P : Parameters) : InstanceAdmission (mind P) := by
  refine { UnconfinedLearning.admission P.noise P.noise_pos with
    regular := { (UnconfinedLearning.admission P.noise P.noise_pos).regular with
      transform := (UnconfinedLearning.admission P.noise P.noise_pos).regular.transform }
    awareness_nonnegative := P.awareness.coe_nonneg
    horizon_positive := fun _ ↦ P.horizon_pos
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_positive := fun _ ↦ P.trace_pos
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _ }

def start (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ) : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => W
    | .inr (.inl _) => x
    | .inr (.inr (.inl (_,b,_))) => v b
    | .inr (.inr (.inr _)) => r,
   ⟨fun _ ↦ x.coe_nonneg,fun _ _ ↦ r.coe_nonneg⟩⟩

def constantNoise (P : Parameters) : ConstantInstanceNoise (mind P) :=
  ⟨(mind P).amplitude (0,0,0),fun _ ↦ rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def world (P : Parameters) (G : EquationGround Ω Coord) : ConstructedWorld (mind P) G :=
  let W := UnconfinedLearning.world P.noise P.noise_pos G
  { world := W.world
    causal := W.causal
    nonnegative := W.nonnegative
    off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i)) }

def data (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ) : ConstantAmplitudeData Ω 1 2 Unit Unit Coord :=
  admittedConstantData (mind P) (admission P) (constantNoise P) G hG (world P G)
    ⟨fun _ ↦ start x r W v,measurable_const⟩

def global (P : Parameters) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ) (ω : Ω) : PhysicalGlobalData 1 2 Unit Unit :=
  (data P G hG x r W v).toPhysicalNoiseData.globalData ω

theorem global_start (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ) (ω : Ω) :
    (global P G hG x r W v ω).state 0=(start x r W v).val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem ae_fields (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ) :
    ∀ᵐ ω ∂G.μ,
      (∀ t,(global P G hG x r W v ω).driver t=
        ((constantNoise P).noise G).driver.path t ω) ∧
      (∀ t h,(global P G hG x r W v ω).read t h=UnconfinedLearning.bitWorld t h ω) := by
  filter_upwards [physicalBrownian_global_identification
    (data P G hG x r W v).toPhysicalNoiseData] with ω hω
  refine ⟨hω.1,fun t h ↦ (hω.2.1 t h).trans ?_⟩
  exact congrFun (congrFun (congrFun
    (UnconfinedLearning.world_eq P.noise P.noise_pos G) t) h) ω

theorem first_act (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hv : 0 ≤ v 0-v 1/2) (ω : Ω) (H : ℝ≥0) :
    (((global P G hG x r W v ω).native H false).search 0).event=some (0,0) := by
  let R := global P G hG x r W v ω
  have hg : 0 ≤ R.reads.guards false (R.realPath 0) 0 := by
    change 0 ≤ UnconfinedLearning.contrast (R.state 0)-0
    rw [global_start]
    simpa only [UnconfinedLearning.contrast,start,mindValue,sub_zero] using hv
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H false).search 0) 0
    (L:=0) (U:=0) (by rw [(R.native H false).initial_release]) H.coe_nonneg
    (fun s hs hlt _ ↦ by rw [(R.native H false).initial_release] at hs;linarith)
    hg (by intro s hs j hj;exact False.elim (hj (Subsingleton.elim _ _)))
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  exact he

theorem first_focus (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hbar : P.awareness ≤ x)
    (hv : 0 ≤ (x:ℝ)+(Real.tanh (v 0)+Real.tanh (v 1))/10-10)
    (ω : Ω) (H : ℝ≥0) :
    (((global P G hG x r W v ω).native H true).search 0).event=some (0,0) := by
  let R := global P G hG x r W v ω
  have hg : 0 ≤ R.reads.guards true (R.realPath 0) 0 := by
    change 0 ≤ min (mindActivity (R.state 0) 0-P.awareness)
      (mindActivity (R.state 0) 0+
        (Real.tanh (mindValue (R.state 0) 0 0 ())+Real.tanh (mindValue (R.state 0) 0 1 ()))/10-10)
    rw [global_start]
    exact le_min (sub_nonneg.mpr hbar) hv
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H true).search 0) 0
    (L:=0) (U:=0) (by rw [(R.native H true).initial_release]) H.coe_nonneg
    (fun s hs hlt _ ↦ by rw [(R.native H true).initial_release] at hs;linarith)
    hg (by intro s hs j hj;exact False.elim (hj (Subsingleton.elim _ _)))
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  exact he

theorem initial_pulse (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (x r : ℝ≥0) (W : ℝ) (v : Fin 2 → ℝ)
    (hbar : P.awareness ≤ x)
    (hv : 0 ≤ (x:ℝ)+(Real.tanh (v 0)+Real.tanh (v 1))/10-10)
    (ω : Ω) {t : ℝ} (ht : t ∈ Ico 0 1) :
    (global P G hG x r W v ω).pulse t=fun _ ↦ 1 := by
  let R := global P G hG x r W v ω
  have hp : R.pause true=1 := rfl
  have hf := first_focus P G hG x r W v hbar hv ω ⟨t,ht.1⟩
  change ((R.native t true).search 0).event=some (0,0) at hf
  have hh := native_schedule_held_pulse (R.native t true) 0 (m:=1)
    (by
      intro k hk
      have hk0 : k=0 := by omega
      subst k
      simpa only [Nat.cast_zero,zero_mul] using hf) ht.1
    (by rw [hp];simpa only [Nat.cast_one,one_mul] using ht.2)
  change nativeFocusPulse (R.native t true) t=fun _ ↦ 1
  rw [hh]
  ext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  simp [heldMode]

end
end MindFormal.A641Awareness.ParameterFamily
