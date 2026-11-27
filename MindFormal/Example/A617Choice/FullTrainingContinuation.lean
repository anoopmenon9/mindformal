import MindFormal.Example.A617Choice.FullTrainingBounds
import MindFormal.Run.A617Judgment.SupportIncrement
import MindFormal.Tools.A617Judgment.SupportCapFrom
import MindFormal.Run.RestartedActivity
import MindFormal.Example.PageReductions.QueryWindow

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open TrainingFamily
open Set MeasureTheory A617Judgment A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

def slowCeiling (K V : ℝ) : Slow d → ℝ
  | .inl _ => K
  | .inr _ => V

def phaseValueBound (X V D : ℝ) : ℝ := max (valueBound P 0 X V D) (valueBound P 1 X V D)

theorem phase_rates_nonneg {X K V E D : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hE : 0 ≤ E) (hD : 0 ≤ D) :
    0 ≤ relationBound P X K E ∧ 0 ≤ phaseValueBound P X V D := by
  have hm := P.base.m_pos.le
  have hβ := P.base.β_pos.le
  have hβ' : 0 ≤ 1 - P.base.β := sub_nonneg.mpr P.base.β_lt_one.le
  have hM := P.εM_pos.le
  have hr := P.base.rate_pos.le
  have hη := P.kind_positive 0 |>.le
  have hτ := P.τ_pos
  constructor
  · unfold relationBound
    positivity
  · apply le_trans _ (le_max_left _ _)
    unfold valueBound
    positivity

/-- RT1.14 over a single continuing phase. All signed slow caps close
from the actual entering state. Primary deliveries and focus remain in
the drift bounds; there is no zero-input or zero-pulse premise. -/
theorem phase_path (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = P.data)
    {a h X K V E D bw bv ΔW Δv Kbar Vbar : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hX : 0 ≤ X) (hK : 0 < K) (hV : 0 < V)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (ref : Slow d → ℝ) (href : ∀ c, |ref c| ≤ slowCeiling Kbar Vbar c)
    (hstartcap : ∀ c, |slowState (G.state a) c| < slowCeiling K V c)
    (hstart : ∀ c, |slowState (G.state a) c - ref c| ≤ slowCeiling ΔW Δv c)
    (hx : ∀ t ∈ Icc a (a + h), ∀ i, |mindActivity (G.state t) i| ≤ X)
    (hr : ∀ t ∈ Icc a (a + h), ∀ i, |mindTrace (G.state t) i ()| ≤ X)
    (he : ∀ t ∈ Ioc a (a + h), ∀ i,
      |drive P.ε₀ P.L P.εF (G.input t i) (G.pulse t i) (mindValue (G.state t) i)| ≤ E)
    (hd : ∀ t ∈ Ioc a (a + h), ∀ b, |G.input t (primaryPort d b) / P.dp| ≤ D)
    (hnw : ∀ t ∈ Icc a (a + h), ∀ i j,
      |G.driver t.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤ bw)
    (hnv : ∀ t ∈ Icc a (a + h), ∀ i b,
      |G.driver t.toNNReal (.inr (.inr (.inl (i, b, ())))) -
        G.driver a.toNNReal (.inr (.inr (.inl (i, b, ()))))| ≤ bv)
    (hWK : Kbar + (ΔW + h * relationBound P X K E + bw) < K)
    (hvV : Vbar + (Δv + h * phaseValueBound P X V D + bv) < V) :
    (∀ t ∈ Icc 0 h, ∀ c, |slowState (G.state (a + t)) c| < slowCeiling K V c) ∧
    ∀ t ∈ Icc 0 h, ∀ c, |slowState (G.state (a + t)) c - ref c| ≤
      slowCeiling (ΔW + h * relationBound P X K E + bw) (Δv + h * phaseValueBound P X V D + bv)
        c := by
  have hc := phase_rates_nonneg P hX hK.le hV.le hE hD
  apply coordinate_cap_close_from hh (slowCeiling K V) (slowCeiling Kbar Vbar)
    (slowCeiling (ΔW + h * relationBound P X K E + bw) (Δv + h * phaseValueBound P X V D + bv))
    (fun c ↦ by cases c <;> assumption) (fun c ↦ by cases c <;> assumption)
    (fun t ↦ slowState (G.state (a + t))) (fun _ ↦ ref)
    (by apply continuous_pi; intro c; rw [show (fun t ↦ slowState (G.state (a + t)) c) =
        (fun t ↦ G.state (a + t) (slowCoordinate c)) by funext t; exact slowState_apply _ _]
        exact ((continuous_apply _).comp G.state.continuous).comp
          (continuous_const.add continuous_id))
    (by simpa only [add_zero] using hstartcap) (fun _ _ ↦ href)
  intro t ht hstop c
  have hw (s : ℝ) (hs : s ∈ Ioo a (a + t)) (i j : Fin (d + 3)) :
      |mindRelation (G.state s) i j| ≤ K := by
    have hh := hstop (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (.inl (i, j))
    simpa only [slowState, slowCeiling, add_sub_cancel] using hh
  have hv (s : ℝ) (hs : s ∈ Ioo a (a + t)) (i : Fin (d + 3)) (b : Fin 2) :
      |mindValue (G.state s) i b ()| ≤ V := by
    have hh := hstop (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (.inr (i, b))
    simpa only [slowState, slowCeiling, add_sub_cancel] using hh
  have hst (s : ℝ) (hs : s ∈ Ioo a (a + t)) : s ∈ Icc a (a + h) :=
    ⟨hs.1.le, by linarith [hs.2, ht.2]⟩
  rcases c with ⟨i, j⟩|⟨i, b⟩
  · have hinc := native_increment_envelope G (.inl (i, j)) rfl ha ht.1
      (fun _ ↦ relationBound P X K E) continuous_const
      (by
        intro s hs
        rw [hdata]
        exact relation_bound P hX hK.le (G.state s) (hx s (hst s hs)) (hr s (hst s hs)) (hw s hs)
          (G.input s) (G.pulse s) (he s ⟨hs.1, (hst s hs).2⟩) i j)
      (hnw (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ i j)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hinc
    have htri := abs_add_le
      (mindRelation (G.state (a + t)) i j - mindRelation (G.state a) i j)
      (mindRelation (G.state a) i j - ref (.inl (i, j)))
    simp only [sub_add_sub_cancel] at htri
    have hrate := mul_le_mul_of_nonneg_right ht.2 hc.1
    exact (htri.trans (add_le_add hinc (hstart (.inl (i, j))))).trans (by
      change t * relationBound P X K E + bw + ΔW ≤ ΔW + h * relationBound P X K E + bw
      linarith)
  · have hη : valueBound P b X V D ≤ phaseValueBound P X V D := by
      fin_cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hinc := native_increment_envelope G (.inr (.inr (.inl (i, b, ())))) rfl ha ht.1
      (fun _ ↦ phaseValueBound P X V D) continuous_const
      (by
        intro s hs
        rw [hdata]
        exact (value_bound P hX (G.state s)
          (G.realPath s).property (hx s (hst s hs)) (hr s (hst s hs)) (hv s hs)
          (G.input s) (G.pulse s) (hd s ⟨hs.1, (hst s hs).2⟩) i b).trans hη)
      (hnv (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ i b)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hinc
    have htri := abs_add_le
      (mindValue (G.state (a + t)) i b () - mindValue (G.state a) i b ())
      (mindValue (G.state a) i b () - ref (.inr (i, b)))
    simp only [sub_add_sub_cancel] at htri
    have hrate := mul_le_mul_of_nonneg_right ht.2 hc.2
    exact (htri.trans (add_le_add hinc (hstart (.inr (i, b))))).trans (by
      change t * phaseValueBound P X V D + bv + Δv ≤ Δv + h * phaseValueBound P X V D + bv
      linarith)

end
end MindFormal.A617Choice.FullTraining.Parameters
