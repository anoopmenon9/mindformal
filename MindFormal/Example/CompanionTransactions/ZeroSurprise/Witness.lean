import MindFormal.Example.CompanionTransactions.ZeroSurprise.Primitives

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionTransactions.ZeroSurprise
noncomputable section
open Set MeasureTheory ProbabilityTheory ContentPermutation
open scoped NNReal BigOperators
open KernelWitness (Parameters Coord State)
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem start_signed : signedPermutationMap (Equiv.swap (0:Fin 2) 1) startValue = startValue := by
  funext c
  rcases c with c | (c | (c | c))
  · rfl
  · rfl
  · change -(0:ℝ) = 0
    exact neg_zero
  · rfl

theorem driver_signed (P : Parameters) (G : EquationGround Ω (Fin 3))
    (t : ℝ≥0) (ω : Ω) :
    signedPermutationMap (Equiv.swap (0:Fin 2) 1)
      (((constantNoise P).noise G).driver.path t ω) =
        ((constantNoise P).noise G).driver.path t ω := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · change ((constantNoise P).noise G).driver.path t ω
      (.inl ((Equiv.swap 0 1) i,(Equiv.swap 0 1) j)) = _
    rw [driver_coordinates,driver_coordinates]
  · change ((constantNoise P).noise G).driver.path t ω
      (.inr (.inl ((Equiv.swap 0 1) i))) = _
    rw [driver_coordinates,driver_coordinates]
  · change -((constantNoise P).noise G).driver.path t ω
      (.inr (.inr (.inl ((Equiv.swap 0 1) i,b,a)))) = _
    rw [driver_coordinates,driver_coordinates]
    fin_cases i <;> norm_num
  · change ((constantNoise P).noise G).driver.path t ω
      (.inr (.inr (.inr ((Equiv.swap 0 1) i,l)))) = _
    rw [driver_coordinates,driver_coordinates]

/-- Opposite signed value banks and equal activity/trace paths are derived
from the actual full native solver by uniqueness, with the original loading.
The zero residual is not a supplied event or an assumed solved symmetry. -/
theorem ae_symmetry (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      signedPermutationMap (Equiv.swap (0:Fin 2) 1) ((global P G hG ω).state t) =
        (global P G hG ω).state t := by
  filter_upwards [ae_fields P G hG] with ω hω t ht
  apply signed_global_symmetry (global P G hG ω) ⟨t,ht⟩ (Equiv.swap 0 1)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl)
    (by
      intro s _
      unfold PhysicalGlobalData.input
      rw [hω.2]
      rfl)
    start_signed
    (fun s _ ↦ by rw [hω.1 s]; exact driver_signed P G s ω)
    (by intro s _ i; rw [pulse_zero]; rfl) t ⟨ht,le_rfl⟩

theorem ae_residual_zero (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      assembledResidual (global P G hG ω).data ((global P G hG ω).input t)
        ((global P G hG ω).state t) = 0 := by
  filter_upwards [ae_symmetry P G hG,ae_fields P G hG] with ω hs hf t ht
  let R := global P G hG ω
  have he := hs t ht
  rw [signedPermutationMap_apply] at he
  have ha := congrArg (fun s ↦ mindActivity s 0) he
  have hr := congrArg (fun s ↦ mindTrace s 0) he
  have hv := congrArg (fun s ↦ mindValue s 0) he
  simp only [negateValues_activity,negateValues_trace,negateValues_value,
    activity,trace,value,Equiv.swap_apply_left] at ha hr hv
  change mindActivity (R.state t) 1 = mindActivity (R.state t) 0 at ha
  change mindTrace (R.state t) 1 = mindTrace (R.state t) 0 at hr
  change -mindValue (R.state t) 1 = mindValue (R.state t) 0 at hv
  have hi : R.input t = 0 := by
    unfold PhysicalGlobalData.input
    exact hf.2 _ _
  have hrew : R.data.reward (R.input t) = 0 := by rw [hi]; rfl
  have hc : assembledPresenceRate R.data (R.state t) 1 =
      assembledPresenceRate R.data (R.state t) 0 := by
    simp only [assembledPresenceRate,ha,hr]
  change assembledResidual R.data (R.input t) (R.state t) = 0
  funext a b
  simp only [assembledResidual,hrew,Pi.zero_apply,Fin.sum_univ_two,zero_add]
  rw [hc,hr]
  have hvb := congrFun (congrFun hv b) a
  change -mindValue (R.state t) 1 b a = mindValue (R.state t) 0 b a at hvb
  have hv' : mindValue (R.state t) 1 b a = -mindValue (R.state t) 0 b a := by linarith
  rw [hv']
  ring

theorem presence_positive (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) (ht : 0 ≤ t) :
    0 < (mind P).presence (mindTrace ((global P G hG ω).state t) 0) := by
  let R := global P G hG ω
  have hrate : R.data.rate () = 1 := rfl
  have hb := native_trace_decay_lower R 0 () (by rw [hrate]; norm_num) ht
  have hstart : mindTrace (R.state 0) 0 () = 1 := by rw [global_start]; rfl
  rw [hrate,hstart,mul_one] at hb
  have hr : 0 < mindTrace (R.state t) 0 () := (Real.exp_pos _).trans_le hb
  change 0 < mindTrace (R.state t) 0 () / (1 + mindTrace (R.state t) 0 ())
  exact div_pos hr (by linarith)

def direction (i : Fin 2) : ℝ := if i = 0 then 1 else 0

/-- A native positive-loading family with complete zero TD surprise at
every nonnegative time and a strictly nonannihilating value direction.
Its systematic III contrast vanishes on every finite horizon; the actual
signed value innovations remain live. -/
theorem zero_systematic_without_balance (P : Parameters) (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      assembledResidual (global P G hG ω).data ((global P G hG ω).input t)
        ((global P G hG ω).state t) = 0 ∧
      0 < (∑ i, direction i * (mind P).presence
        (mindTrace ((global P G hG ω).state t) i)) ∧
      (∑ i, direction i * assembledDrift (global P G hG ω).data
        ((global P G hG ω).input t) ((global P G hG ω).pulse t)
        ((global P G hG ω).state t) (.inr (.inr (.inl (i,0,()))))) = 0 ∧
      (∫ s in (0:ℝ)..t, ∑ i, direction i * assembledDrift (global P G hG ω).data
        ((global P G hG ω).input s) ((global P G hG ω).pulse s)
        ((global P G hG ω).state s) (.inr (.inr (.inl (i,0,()))))) = 0 := by
  filter_upwards [ae_residual_zero P G hG] with ω hz t ht
  have hd (s : ℝ) (hs : 0 ≤ s) :
      (∑ i, direction i * assembledDrift (global P G hG ω).data
        ((global P G hG ω).input s) ((global P G hG ω).pulse s)
        ((global P G hG ω).state s) (.inr (.inr (.inl (i,0,()))))) = 0 := by
    have hr : (global P G hG ω).data.response = id := rfl
    simp [Fin.sum_univ_two,direction,assembledDrift,hz s hs,hr]
  refine ⟨hz t ht,?_,hd t ht,?_⟩
  · simpa [Fin.sum_univ_two,direction] using presence_positive P G hG ω t ht
  · calc
      _ = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact hd s hs.1
      _ = 0 := by simp

end
end MindFormal.CompanionTransactions.ZeroSurprise
