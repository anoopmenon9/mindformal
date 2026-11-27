import MindFormal.Example.CompanionTransactions.KernelWitness.Primitives
import MindFormal.Run.CompanionTransactions.StateSymmetries
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionTransactions.KernelWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory ContentPermutation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

def data (P : Parameters) (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind P) G) : ConstantAmplitudeData Ω 2 2 Unit Unit (Fin 3) :=
  admittedConstantData (mind P) (admission P) (constantNoise P) G hG W
    ⟨fun _ ↦ start,measurable_const⟩

def global (P : Parameters) (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind P) G) (ω : Ω) : PhysicalGlobalData 2 2 Unit Unit :=
  (data P G hG W).toPhysicalNoiseData.globalData ω

theorem global_start (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (W : ConstructedWorld (mind P) G) (ω : Ω) :
    (global P G hG W ω).state 0 = startValue := by
  rw [physicalGlobal_state_zero]
  rfl

theorem driver_coordinates (P : Parameters) (G : EquationGround Ω (Fin 3))
    (t : ℝ≥0) (ω : Ω) (c : Coord) :
    ((constantNoise P).noise G).driver.path t ω c =
      match c with
      | .inl _ => P.relationNoise * G.brownian 1 t ω
      | .inr (.inl _) => P.activityNoise * G.brownian 0 t ω
      | .inr (.inr (.inl _)) => P.valueNoise * G.brownian 2 t ω
      | .inr (.inr (.inr _)) => 0 := by
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩)) <;>
    simp [ConstantNoise.driver,constantLoading,ConstantInstanceNoise.noise,
      constantNoise,matrix,Fin.sum_univ_succ]

theorem ae_fields (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (W : ConstructedWorld (mind P) G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, (global P G hG W ω).driver t = ((constantNoise P).noise G).driver.path t ω) ∧
      (∀ t h, (global P G hG W ω).read t h = W.world t h ω) := by
  filter_upwards [physicalBrownian_global_identification
    (data P G hG W).toPhysicalNoiseData] with ω hω
  exact ⟨hω.1,hω.2.1⟩

theorem pulse_zero (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (W : ConstructedWorld (mind P) G)
    (ω : Ω) (t : ℝ) : (global P G hG W ω).pulse t = 0 := by
  apply native_schedule_quiet_pulse _ _ t
  apply native_schedule_quiet
  intro s _ _ i
  change min (_-1) ((0 : ℝ)-1) < 0
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)

theorem start_permutation (e : Equiv.Perm (Fin 2)) : state e startValue = startValue := by
  funext c
  rcases c with c | (c | (c | c)) <;> rfl

theorem driver_permutation (P : Parameters) (G : EquationGround Ω (Fin 3))
    (e : Equiv.Perm (Fin 2)) (t : ℝ≥0) (ω : Ω) :
    state e (((constantNoise P).noise G).driver.path t ω) =
      ((constantNoise P).noise G).driver.path t ω := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · change ((constantNoise P).noise G).driver.path t ω (.inl (e i,e j)) = _
    rw [driver_coordinates,driver_coordinates]
  · change ((constantNoise P).noise G).driver.path t ω (.inr (.inl (e i))) = _
    rw [driver_coordinates,driver_coordinates]
  · change ((constantNoise P).noise G).driver.path t ω (.inr (.inr (.inl (e i,b,a)))) = _
    rw [driver_coordinates,driver_coordinates]
  · change ((constantNoise P).noise G).driver.path t ω (.inr (.inr (.inr (e i,l)))) = _
    rw [driver_coordinates,driver_coordinates]

/-- The declared asymmetric primary stream is retained. Input-blind D=q
and the derived native absence of focus suffice for full content symmetry. -/
theorem ae_permutation (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (W : ConstructedWorld (mind P) G)
    (e : Equiv.Perm (Fin 2)) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      state e ((global P G hG W ω).state t) = (global P G hG W ω).state t := by
  filter_upwards [ae_fields P G hG W] with ω hω t ht
  apply input_blind_global_symmetry (global P G hG W ω) ⟨t,ht⟩ e
    (fun _ _ _ _ ↦ rfl) (start_permutation e)
    (fun s _ ↦ by rw [hω.1 s]; exact driver_permutation P G e s ω)
    (by intro s _ i; rw [pulse_zero]; rfl) t ⟨ht,le_rfl⟩

theorem ae_content_symmetry (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (W : ConstructedWorld (mind P) G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      mindActivity ((global P G hG W ω).state t) 1 =
        mindActivity ((global P G hG W ω).state t) 0 ∧
      mindTrace ((global P G hG W ω).state t) 1 =
        mindTrace ((global P G hG W ω).state t) 0 ∧
      mindValue ((global P G hG W ω).state t) 1 =
        mindValue ((global P G hG W ω).state t) 0 := by
  filter_upwards [ae_permutation P G hG W (Equiv.swap 0 1)] with ω hω t ht
  have he := hω t ht
  exact ⟨by simpa using congrArg (fun s ↦ mindActivity s 0) he,
    by simpa using congrArg (fun s ↦ mindTrace s 0) he,
    by simpa using congrArg (fun s ↦ mindValue s 0) he⟩

theorem trace_lower (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (W : ConstructedWorld (mind P) G)
    (ω : Ω) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) ≤ mindTrace ((global P G hG W ω).state t) 0 () := by
  let R := global P G hG W ω
  have hr : R.data.rate () = 1 := rfl
  have hb := native_trace_decay_lower R 0 () (by rw [hr]; norm_num) ht
  have hs : mindTrace (R.state 0) 0 () = 1 := by rw [global_start]; rfl
  simpa only [hr,hs,mul_one,neg_one_mul] using hb

def presence (R : PhysicalGlobalData 2 2 Unit Unit) (t : ℝ) : ℝ :=
  R.data.presence (mindTrace (R.state t) 0)

theorem presence_bounds (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (W : ConstructedWorld (mind P) G)
    (ω : Ω) (t : ℝ) (ht : 0 ≤ t) :
    0 < presence (global P G hG W ω) t ∧
      presence (global P G hG W ω) t < 1 ∧
      1 / (1 + Real.exp t) ≤ presence (global P G hG W ω) t := by
  let R := global P G hG W ω
  have hb := trace_lower P G hG W ω t ht
  have hr : 0 < mindTrace (R.state t) 0 () := (Real.exp_pos _).trans_le hb
  change 0 < Saturation.ratio (mindTrace (R.state t) 0 ()) ∧
    Saturation.ratio (mindTrace (R.state t) 0 ()) < 1 ∧
    1 / (1+Real.exp t) ≤ Saturation.ratio (mindTrace (R.state t) 0 ())
  refine ⟨div_pos hr (by linarith), (Saturation.ratio_bounds hr.le).2, ?_⟩
  have he : 1 / (1+Real.exp t) = Saturation.ratio (Real.exp (-t)) := by
    rw [Saturation.ratio,Real.exp_neg]
    field_simp
    ring
  rw [he]
  exact (Saturation.ratio_strictMono.monotoneOn (Real.exp_pos _).le hr.le hb)

end
end MindFormal.CompanionTransactions.KernelWitness
