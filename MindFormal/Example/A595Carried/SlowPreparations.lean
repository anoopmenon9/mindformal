import MindFormal.Example.A595Carried.ScalarPreparations

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def slowData (m : ℚ) : RationalMind 1 1 Unit Unit (Fin 3) :=
  {scalarData with gainFloor := m, gainCap := m}

theorem slowData_admitted {m : ℚ} (hm : 0 < m) : (slowData m).Admissible :=
  {scalarData_admissible with gainFloor_pos := hm,gainCap_nonneg := hm.le}

def slowMind {m : ℚ} (hm : 0 < m) (ε : ℝ) : EquationInstance 1 1 Unit Unit (Fin 3) :=
  (slowData m).toInstance (slowData_admitted hm) ε

def settledState (a : ℝ) : MindState (Fin 1) 1 Unit Unit :=
  Sum.elim (fun _ ↦ 1/4) (Sum.elim (fun _ ↦ a)
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ a)))

def settledPreparation {a : ℝ} (ha : 0 ≤ a) : PhysicalState 1 1 Unit Unit :=
  ⟨settledState a,by constructor <;> intros <;> exact ha⟩

theorem slow_loading {m : ℚ} (hm : 0 < m) (ε : ℝ) (z : InstanceArguments 1 1 Unit Unit) :
    (slowMind hm ε).amplitude z = baseMatrix ε := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp [slowMind,slowData,scalarData,RationalMind.toInstance,baseMatrix] <;>
    split_ifs <;> norm_num

theorem slow_loading_bound {m : ℚ} (hm : 0 < m) (ε : ℝ)
    (z : InstanceArguments 1 1 Unit Unit) (c : CoordinateIndex (Fin 1) 1 Unit Unit) :
    (∑ j,((slowMind hm ε).amplitude z c j)^2) ≤ ε^2 := by
  rw [slow_loading]
  rcases c with c | (c | (c | c)) <;> simp [baseMatrix,sq_nonneg]

variable {Ω : Type*} [MeasurableSpace Ω]
  {m : ℚ} (hm : 0 < m) {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a)
  (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) (C : EpisodeCalendar)

def slowExperiment : StateExperiment Ω 1 1 Unit Unit (Fin 3) :=
  episodeExperiment (slowMind hm ε) ((slowData m).admission (slowData_admitted hm) hε)
    G hG (scalarProgram 0 le_rfl) (fun _ i hi ↦ False.elim (hi (Finset.mem_univ i)))
    (settledPreparation ha) C (fun _ ↦ ε) (fun _ ↦ hε)
    (fun z _ c ↦ slow_loading_bound hm ε z c)

local notation "E" => slowExperiment hm hε ha G hG C

theorem slow_initial (ω : Ω) : ((E).supportHistory ω).state 0 = settledState a := by
  rw [physicalGlobal_state_zero]
  rfl

theorem slow_input (ω : Ω) (t : ℝ) : ((E).supportHistory ω).input t = 0 := by
  classical
  unfold PhysicalGlobalData.input
  change (if (E).own.data.toPhysicalNoiseData.Good ω then (0 : Fin 1 → ℝ) else 0) = 0
  split_ifs <;> rfl

theorem slow_initial_pulse (ha1 : a < 1) (ω : Ω) : ((E).supportHistory ω).pulse 0 = 0 := by
  classical
  let R := (E).supportHistory ω
  let S := R.native 0 true
  have hs : R.realPath 0 = settledPreparation ha := Subtype.ext (slow_initial hm hε ha G hG C ω)
  funext i
  change nativeFocusPulse S 0 i = 0
  apply ite_eq_right
  rintro ⟨k,t,hk,_,_⟩
  have hat := (S.search k).attained t i hk
  have ht0 : t = 0 := le_antisymm hat.2.1
    ((mul_nonneg (Nat.cast_nonneg k) S.positive_pause.le).trans (native_event_time_lower S k t i hk))
  have hq := hat.2.2
  change 0 ≤ R.reads.guards true (R.realPath t) i at hq
  rw [ht0,hs] at hq
  change 0 ≤ (slowMind hm ε).reads.guards true (settledPreparation ha) i at hq
  norm_num [PhysicalNativeReads.guards,slowMind,slowData,scalarData,RationalMind.toInstance,
    RationalMind.readMap,linearRead,physicalReadState,settledPreparation,settledState,mindActivity] at hq
  linarith

theorem slow_gain (z : Unit → Fin 1 → ℝ) : (slowMind hm ε).gain z = m := by
  simp [slowMind,slowData,scalarData,RationalMind.toInstance]

theorem slow_trace_settled (ω : Ω) :
    HasDerivWithinAt (fun t ↦ mindTrace (((E).supportHistory ω).state t) 0 ()) 0 (Ici 0) 0 := by
  have hd := physicalGlobal_trace_derivative ((E).supportHistory ω) 0 le_rfl 0 ()
  rw [slow_initial hm hε ha G hG C ω] at hd
  simpa [settledState,mindActivity,mindTrace] using hd

theorem slow_native_mean (ha1 : a < 1) :
    G.μ[fun ω ↦ assembledDrift ((E).supportHistory ω).data
      (((E).supportHistory ω).input 0) (((E).supportHistory ω).pulse 0)
      (((E).supportHistory ω).state 0) (.inl (0,0)) | G.filtration 0] =ᵐ[G.μ]
      fun _ ↦ (m : ℝ)*((1/2)*a*(-a/4)+(1/2)*a*(a-1/4)) := by
  let := G.probability
  have he : (fun ω ↦ assembledDrift ((E).supportHistory ω).data
      (((E).supportHistory ω).input 0) (((E).supportHistory ω).pulse 0)
      (((E).supportHistory ω).state 0) (.inl (0,0))) =
      fun _ : Ω ↦ (m : ℝ)*((1/2)*a*(-a/4)+(1/2)*a*(a-1/4)) := by
    funext ω
    rw [slow_initial hm hε ha G hG C ω,slow_input hm hε ha G hG C ω 0,
      slow_initial_pulse hm hε ha G hG C ha1 ω]
    change assembledDrift (canonicalPresenceData (slowMind hm ε).drift) 0 0 (settledState a) _ = _
    simp [assembledDrift,canonicalPresenceData,slowMind,slowData,scalarData,settledState,
      RationalMind.toInstance,EquationInstance.drift,mindRelation,mindActivity,mindTrace]
    ring
  rw [he,condExp_const (G.filtration.le 0)]

theorem slow_noise_mean {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ C.boundary 4) :
    G.μ[fun ω ↦ (E).ownPath t ω (.inl (0,0))-(E).ownPath s ω (.inl (0,0)) |
      G.filtration s] =ᵐ[G.μ] 0 := by
  have hn := (E).ownPath_constant
    (show ConstantInstanceNoise (slowMind hm ε) from ⟨baseMatrix ε,slow_loading hm ε⟩)
  have he : (fun ω ↦ (E).ownPath t ω (.inl (0,0))-(E).ownPath s ω (.inl (0,0))) =ᵐ[G.μ]
      fun ω ↦ ε*(G.brownian 0 t ω-G.brownian 0 s ω) := by
    filter_upwards [hn] with ω hω
    rw [hω t ht,hω s (hst.trans ht)]
    change loadedSum (baseMatrix ε (.inl (0,0))) G.brownian t ω-
      loadedSum (baseMatrix ε (.inl (0,0))) G.brownian s ω = ε*(G.brownian 0 t ω-G.brownian 0 s ω)
    simp [loadedSum,baseMatrix]
    ring
  exact (condExp_congr_ae he).trans (original_increment_conditional_mean G 0 ε hst)

end
end MindFormal.A595Carried
