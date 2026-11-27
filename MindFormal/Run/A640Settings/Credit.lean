import MindFormal.Run.WritingVariation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def credit (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin n) (a : T) (s : ℝ) : ℝ :=
  G.data.presence (mindTrace (G.state s) i) *
    G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b

theorem credit_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin n) (a : T)
    {t : ℝ} (ht : 0 ≤ t) (hη : G.data.η b ≠ 0) :
    IntervalIntegrable (credit G i b a) volume 0 t := by
  have hi := (physicalGlobal_drift_coordinate_integrable G
    (.inr (.inr (.inl (i,b,a)))) le_rfl ht).const_mul (G.data.η b)⁻¹
  convert hi using 1
  ext s
  simp only [credit, assembledDrift, Sum.elim_inr, Sum.elim_inl]
  field_simp

theorem value_credit (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin n) (a : T)
    {t : ℝ} (ht : 0 ≤ t) :
    mindValue (G.state t) i b a-mindValue (G.state 0) i b a =
      G.data.η b * (∫ s in (0:ℝ)..t, credit G i b a s) +
        G.driver t.toNNReal (.inr (.inr (.inl (i,b,a)))) := by
  have h := physicalGlobal_increment G (.inr (.inr (.inl (i,b,a)))) rfl le_rfl ht
  simp only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at h
  have he : (∫ s in (0:ℝ)..t,
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inl (i,b,a))))) =
      G.data.η b * (∫ s in (0:ℝ)..t, credit G i b a s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [credit, assembledDrift, Sum.elim_inr, Sum.elim_inl]
    ring
  rw [he] at h
  exact h

theorem paired_credit (hi lo : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin n) (a : T)
    {t : ℝ} (ht : 0 ≤ t) (hstart : hi.state 0=lo.state 0)
    (hηhi : hi.data.η b ≠ 0) (hηlo : lo.data.η b ≠ 0) :
    mindValue (hi.state t) i b a-mindValue (lo.state t) i b a =
      (hi.data.η b-lo.data.η b)*(∫ s in (0:ℝ)..t, credit lo i b a s) +
      hi.data.η b*(∫ s in (0:ℝ)..t, credit hi i b a s-credit lo i b a s) +
      (hi.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))-
        lo.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))) := by
  have hh := value_credit hi i b a ht
  have hl := value_credit lo i b a ht
  rw [intervalIntegral.integral_sub (credit_integrable hi i b a ht hηhi)
    (credit_integrable lo i b a ht hηlo)]
  rw [hstart] at hh
  linarith only [hh,hl]

end
end MindFormal.A640Settings
