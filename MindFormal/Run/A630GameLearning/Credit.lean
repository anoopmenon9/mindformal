import MindFormal.Run.A678NativeEncounter.Sharp

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A630GameLearning
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped BigOperators NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def signedValue (G : SharpPath N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ell a b * (mindValue (G.state t) i b a - mindValue (G.state t) j b a)

def creditResponse (G : SharpPath N n T Λ) (ell : T → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ell a b * G.data.η b *
    G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b

def creditInnovation (G : SharpPath N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ell a b *
    (G.driver t.toNNReal (.inr (.inr (.inl (i,b,a)))) -
      G.driver t.toNNReal (.inr (.inr (.inl (j,b,a)))))

theorem credit_writer_integrable (G : SharpPath N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable (fun t ↦
      (G.data.presence (mindTrace (G.state t) i) -
        G.data.presence (mindTrace (G.state t) j)) * creditResponse G ell t) volume 0 H := by
  have h := IntervalIntegrable.sum Finset.univ fun a _ ↦
    IntervalIntegrable.sum Finset.univ fun b _ ↦
      ((G.drift_integrable (.inr (.inr (.inl (i,b,a)))) le_rfl hH).sub
        (G.drift_integrable (.inr (.inr (.inl (j,b,a)))) le_rfl hH)).const_mul (ell a b)
  convert h using 1
  funext t
  simp only [Finset.sum_apply, creditResponse, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [assembledDrift, Sum.elim]
  ring

theorem credit_identity (G : SharpPath N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    signedValue G ell i j H - signedValue G ell i j 0 =
      (∫ t in (0 : ℝ)..H,
        (G.data.presence (mindTrace (G.state t) i) -
          G.data.presence (mindTrace (G.state t) j)) * creditResponse G ell t) +
      creditInnovation G ell i j H := by
  let f := fun a b t ↦
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (i,b,a)))) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (j,b,a))))
  have hi (a : T) (b : Fin n) : IntervalIntegrable (f a b) volume 0 H :=
    (G.drift_integrable _ le_rfl hH).sub (G.drift_integrable _ le_rfl hH)
  have he (a : T) (b : Fin n) :
      (mindValue (G.state H) i b a - mindValue (G.state H) j b a) -
        (mindValue (G.state 0) i b a - mindValue (G.state 0) j b a) =
      (∫ t in (0 : ℝ)..H, f a b t) +
        (G.driver H.toNNReal (.inr (.inr (.inl (i,b,a)))) -
          G.driver H.toNNReal (.inr (.inr (.inl (j,b,a))))) := by
    have hp := G.increment (.inr (.inr (.inl (i,b,a)))) rfl le_rfl hH
    have hq := G.increment (.inr (.inr (.inl (j,b,a)))) rfl le_rfl hH
    rw [intervalIntegral.integral_sub
      (G.drift_integrable _ le_rfl hH) (G.drift_integrable _ le_rfl hH)]
    simp only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at hp hq
    change _ = _ at hp hq
    dsimp only [mindValue] at *
    linarith
  have hsum : signedValue G ell i j H - signedValue G ell i j 0 =
      (∑ a, ∑ b, ell a b * (∫ t in (0 : ℝ)..H, f a b t)) +
        creditInnovation G ell i j H := by
    simp only [signedValue, ← Finset.sum_sub_distrib, ← mul_sub]
    simp_rw [he, mul_add]
    simp only [Finset.sum_add_distrib, creditInnovation]
  have hf : (∑ a, ∑ b, ell a b * (∫ t in (0 : ℝ)..H, f a b t)) =
      ∫ t in (0 : ℝ)..H, ∑ a, ∑ b, ell a b * f a b t := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro a _
      exact (intervalIntegral.integral_finsetSum fun b _ ↦ (hi a b).const_mul _).symm
    · intro a _
      convert (IntervalIntegrable.sum Finset.univ fun b _ ↦
        (hi a b).const_mul (ell a b)) using 1
      funext t
      simp only [Finset.sum_apply]
  rw [hsum, hf]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [creditResponse, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [f, assembledDrift, Sum.elim]
  ring

end
end MindFormal.A630GameLearning
