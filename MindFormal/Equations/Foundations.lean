import MindFormal.Equations.Basic
set_option linter.style.header false

namespace MindFormal
noncomputable section
open scoped BigOperators

/-- 02.1's scalar coordinate indices: relations, activity, values, and traces. -/
abbrev CoordinateIndex (C : Type*) (n : ℕ) (T Λ : Type*) :=
  (C × C) ⊕ C ⊕ (C × Fin n × T) ⊕ (C × Λ)

/-- 02.1: counting the four sorts of physical coordinate gives the printed
dimension formula for finite contents, value horizons and trace rates. This is
coordinate counting; it does not claim the physical state alone is Markov. -/
theorem coordinate_count (C T Λ : Type*) [Fintype C] [Fintype T] [Fintype Λ] (n : ℕ) :
    Fintype.card (CoordinateIndex C n T Λ) =
      Fintype.card C ^ 2 + Fintype.card C * (1 + n * Fintype.card T + Fintype.card Λ) := by
  simp only [CoordinateIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- III's instantaneous systematic value change at one horizon, with one
common response vector. Innovations are a separate object. -/
def valueDrift {C E : Type*} (presence : C → ℝ) (response : E → ℝ) : Matrix C E ℝ :=
  Matrix.vecMulVec presence response

/-- 02.9: at a fixed horizon III's systematic drift matrix has rank at most
one. This does not constrain the innovation matrix or finite-time changes. -/
theorem valueDrift_rank_le_one {C E : Type*} [Finite C] [Fintype E]
    (presence : C → ℝ) (response : E → ℝ) :
    (valueDrift presence response).rank ≤ 1 := by
  let := Fintype.ofFinite C
  exact Matrix.rank_vecMulVec_le presence response

/-- 02.9: all systematic value changes are proportional to traced presence;
the cross-multiplied identity holds even when a presence is zero. -/
theorem valueDrift_proportional {C E : Type*} (presence : C → ℝ) (response : E → ℝ)
    (i j : C) (b : E) :
    presence j * valueDrift presence response i b -
      presence i * valueDrift presence response j b = 0 := by
  simp only [valueDrift, Matrix.vecMulVec_apply]
  ring

/-- 02.9: zero common surprise response removes the systematic drift. In III,
zero surprise implies this premise because k(0)=0; noise is not removed. -/
theorem valueDrift_zero {C E : Type*} (presence : C → ℝ) :
    valueDrift presence (fun _ : E ↦ 0) = 0 := by
  ext i b
  simp [valueDrift, Matrix.vecMulVec_apply]

/-- 02.9: varying one other value element changes this drift component by
presence_i * eta * the response partial derivative * (presenceRate_j - presence_j/tau).
The response is the coordinate slice of k with other surprise elements fixed;
all activity, traces, input and attention are fixed, and differentiability is
explicit. This is the printed cross-value derivative, not a time derivative. -/
theorem valueDrift_cross_derivative (presence_i η presenceRate_j presence_j τ δ₀ v₀ : ℝ)
    (response : ℝ → ℝ) (responsePartial : ℝ)
    (hk : HasDerivAt response responsePartial δ₀) :
    HasDerivAt (fun v ↦ presence_i * η *
      response (δ₀ + (presenceRate_j - presence_j / τ) * (v - v₀)))
      (presence_i * η * responsePartial * (presenceRate_j - presence_j / τ)) v₀ := by
  have hlin := (((hasDerivAt_id v₀).sub_const v₀).const_mul
    (presenceRate_j - presence_j / τ)).const_add δ₀
  have hk' : HasDerivAt response responsePartial
      (δ₀ + (presenceRate_j - presence_j / τ) * (v₀ - v₀)) := by simpa using hk
  convert (hk'.comp v₀ hlin).const_mul (presence_i * η) using 1
  · rfl
  · ring

/-- 03.1: a measurable read of a supplied complete run. The Run type must carry
the history and protocol in an application; no Markov assertion is built in. -/
structure Observation (Run Out : Type*) [MeasurableSpace Run] [MeasurableSpace Out] where
  read : Run → Out
  measurable_read : Measurable read

/-- 03.1: the distribution of an observation is the pushforward of the run
measure, distinct in type from one realized value `observation.read run`. -/
def observationDistribution {Run Out : Type*} [MeasurableSpace Run] [MeasurableSpace Out]
    (observation : Observation Run Out) (μ : MeasureTheory.Measure Run) :
    MeasureTheory.Measure Out :=
  μ.map observation.read

/-- 03.10: a continuous qualification function, negative at release and
strictly negative until its attained first qualifying time, equals zero there.
This pathwise theorem includes continuous noisy paths but assumes a supplied run;
it does not prove existence or the distribution of the first time. -/
theorem firstContact_eq_zero {G : ℝ → ℝ} {release hit : ℝ}
    (ht : release ≤ hit) (hG : ContinuousOn G (Set.Icc release hit))
    (hstart : G release < 0) (hend : 0 ≤ G hit)
    (hbefore : ∀ t, release ≤ t → t < hit → G t < 0) : G hit = 0 := by
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc ht hG ⟨hstart.le, hend⟩
  by_cases hh : s = hit
  · simpa [hh] using heq
  · have hneg := hbefore s hs.1 (lt_of_le_of_ne hs.2 hh)
    linarith

/-- 03.10: a focus candidate qualifies exactly when both awareness and the
attention read qualify; the continuous guard is their minimum. -/
theorem focus_qualification (x α Y ι : ℝ) :
    0 ≤ min (x - α) (Y - ι) ↔ α ≤ x ∧ ι ≤ Y := by
  rw [le_min_iff]
  constructor <;> rintro ⟨hx, hy⟩ <;> constructor <;> linarith

/-- 03.10: reaching awareness can make the focus guard exactly zero while
the attention score already exceeds its threshold; hY states that strict excess. -/
theorem awareness_contact {α Y ι : ℝ} (hY : ι < Y) :
    min (α - α) (Y - ι) = 0 ∧ ι < Y := by
  exact ⟨by simp [min_eq_left (sub_nonneg.mpr hY.le)], hY⟩

end
end MindFormal
