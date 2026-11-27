import MindFormal.Example.Coholding.CH1.PoolClocks
set_option linter.style.header false

/-! The CH1.7/8 full comparison-clock contracts for admitted coefficient data.
Positive damping, link limit and every TD decay rate are derived from admission
and the source's physical/positive receiver and sender-presence hypotheses. -/

namespace MindFormal.CoholdingCH1
noncomputable section
open Set
open scoped BigOperators
universe uT uΛ uJ

theorem admitted_clock_parameters {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    {H : ℝ} {i j : Fin N} (A : HeldWriterComparison I.drift H i)
    (hH : 0 ≤ H) (hs : PhysicalMindState (A.state 0))
    (hu : 0 ≤ A.input 0) (hq : ∀ k, A.focus k ∈ ({0, 1} : Set ℝ))
    (hi : 0 < A.activity i) (hj : 0 < A.presence j) :
    0 < A.damping ∧ 0 < A.limit j ∧ ∀ b a, 0 < A.valueRate b a := by
  have h0 : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH⟩
  have hx (k : Fin N) : 0 ≤ A.activity k := by
    rw [← A.h_activity 0 h0]
    exact hs.1 k
  have hp (k : Fin N) : 0 ≤ A.presence k := by
    rw [← A.h_presence 0 h0 k]
    exact hI.presence_nonnegative _ (hs.2 k)
  have he : 0 ≤ A.drive := by
    rw [← A.h_drive 0 h0]
    exact hI.drive_nonnegative _ (hu i) _ (hq i) _
  have hd : 0 < A.damping := by
    change 0 < I.β * A.activity i +
      (1 - I.β) * ∑ k, A.presence k * A.activity k
    exact add_pos_of_pos_of_nonneg (mul_pos hI.binding_positive hi)
      (mul_nonneg (sub_nonneg.mpr hI.binding_lt_one.le)
        (Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hx k)))
  have hL : 0 < A.limit j := by
    change 0 < A.presence j * ((1 - I.β) * A.drive + I.β * A.activity i) / A.damping
    exact div_pos (mul_pos hj (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hI.binding_lt_one.le) he)
      (mul_pos hI.binding_positive hi))) hd
  have hP : 0 < ∑ k, A.presence k ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hj)
    (Finset.single_le_sum (fun k _ => sq_nonneg (A.presence k)) (Finset.mem_univ j))
  exact ⟨hd, hL, fun b a => mul_pos
    (div_pos (hI.learning_positive b) (hI.horizon_positive a)) hP⟩

/-- Literal CH1.8 comparison, including the complete-pool cost/equality/help
regimes. III and every competing row column remain in the comparison contract. -/
def ConstantGainClockLaw : Prop :=
  ∀ {N n : ℕ} {T : Type uT} {Λ : Type uΛ} {J : Type uJ}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (_ : InstanceAdmission I)
    {H : ℝ} {i j : Fin N} (A : HeldWriterComparison I.drift H i),
    0 ≤ H → PhysicalMindState (A.state 0) →
    0 ≤ A.input 0 → (∀ k, A.focus k ∈ ({0, 1} : Set ℝ)) →
    0 < A.activity i → 0 < A.presence j →
    ∀ (base χ : ℝ), 0 < base → 0 < χ → χ < A.limit j →
    ∀ (P : HeldPoolComparison A j χ),
    (∀ z, (0 : T → Fin n → ℝ) ≤ z → I.gain z = base) →
    (∀ t ∈ Icc 0 H, ∀ k,
      mindRelation (A.state t) i k = heldLink (A.limit k) A.damping (base * t)) ∧
    P.FirstHelpClock (fixedHelpTime (A.limit j) A.damping χ base)

theorem constant_gain_clock_law : ConstantGainClockLaw := by
  intro N n T Λ J _ _ _ I hI H i j A hH hs hu hq hi hj base χ hb hχ hχL P hgain
  obtain ⟨hd, hL, _⟩ := admitted_clock_parameters I hI A hH hs hu hq hi hj
  exact P.constant_help_clock base hb hd hL hχ hχL hgain

/-- Literal CH1.7 comparison at one value element and horizon. The full
assembled residual, changing actual gain and every incoming row entry are
derived along with the solved first equality and strict complete-pool help. -/
def MovingGainClockLaw : Prop :=
  ∀ {N : ℕ} {Λ : Type uΛ} {J : Type uJ} [Fintype Λ] [Fintype J]
    (I : EquationInstance N 1 Unit Λ J) (_ : InstanceAdmission I)
    {H : ℝ} {i j : Fin N} (A : HeldWriterComparison I.drift H i),
    0 ≤ H → PhysicalMindState (A.state 0) →
    0 ≤ A.input 0 → (∀ k, A.focus k ∈ ({0, 1} : Set ℝ)) →
    0 < A.activity i → 0 < A.presence j →
    ∀ (base χ : ℝ), 0 < base → 0 < χ → χ < A.limit j →
    ∀ (P : HeldPoolComparison A j χ),
    (∀ z, I.response z = z) →
    (∀ z, (0 : Unit → Fin 1 → ℝ) ≤ z →
      I.gain z = base * (1 + z () 0 / (1 + z () 0))) →
    (∀ t ∈ Icc 0 H, assembledResidual I.drift (A.input t) (A.state t) () 0 =
      A.initialError 0 () * Real.exp (-A.valueRate 0 () * t)) ∧
    (∀ t ∈ Icc 0 H,
      I.gain (fun a b => |assembledResidual I.drift (A.input t) (A.state t) a b|) =
        deliveryGain base |A.initialError 0 ()| (A.valueRate 0 ()) t) ∧
    (∀ t ∈ Icc 0 H, ∀ k, mindRelation (A.state t) i k = heldLink (A.limit k) A.damping
      (deliveryDose base |A.initialError 0 ()| (A.valueRate 0 ()) t)) ∧
    P.FirstHelpClock (movingHelpTime base |A.initialError 0 ()| (A.valueRate 0 ())
      (helpDose (A.limit j) A.damping χ))

theorem moving_gain_clock_law : MovingGainClockLaw := by
  intro N Λ J _ _ I hI H i j A hH hs hu hq hi hj base χ hb hχ hχL P hk hgain
  obtain ⟨hd, hL, hγ⟩ := admitted_clock_parameters I hI A hH hs hu hq hi hj
  exact P.moving_help_clock base hb hd hL hχ hχL hk (hγ 0 ()) hgain

end
end MindFormal.CoholdingCH1
