import MindFormal.Equations.Foundations
set_option linter.style.header false

namespace MindFormal
noncomputable section
open scoped BigOperators

/-- 02.9: for a finite content set with decidable equality, arbitrary real
presence, presence-rate and fixed value arrays, reward and horizon, replacing
one value coordinate changes the complete scalar surprise by exactly that
coordinate's (presenceRate-presence/horizon) coefficient times its value change.
All other coordinates stay fixed. This is the full-sum identity behind the
source's cross-value derivative; no sign or nonzero-horizon premise is needed
for this algebra alone. -/
theorem complete_surprise_update {C : Type*} [Fintype C] [DecidableEq C]
    (presence presenceRate value : C → ℝ) (reward τ : ℝ) (j : C) (z : ℝ) :
    reward + ∑ k, (presenceRate k - presence k / τ) * Function.update value j z k =
      (reward + ∑ k, (presenceRate k - presence k / τ) * value k) +
        (presenceRate j - presence j / τ) * (z - value j) := by
  have he : (fun k ↦ (presenceRate k - presence k / τ) * Function.update value j z k) =
      Function.update (fun k ↦ (presenceRate k - presence k / τ) * value k)
        j ((presenceRate j - presence j / τ) * z) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [Function.update_of_ne hk]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ j)]
  have hold := Finset.sum_update_of_mem (Finset.mem_univ j)
    (fun k ↦ (presenceRate k - presence k / τ) * value k)
    ((presenceRate j - presence j / τ) * value j)
  rw [Function.update_eq_self] at hold
  rw [hold]
  ring

/-- 02.9: fix a finite content set with decidable equality, real presence,
presence-rate and value arrays, reward, horizon, receiving presence and learning
rate, and a differentiated scalar response slice at the complete surprise.
Varying only content j's value gives the stated presence*rate*responseDerivative*
(presenceRate_j-presence_j/horizon) derivative. This connects the chain rule to
the complete finite surprise sum; other response components remain fixed in
the supplied slice, and this is not a time derivative. -/
theorem complete_credit_derivative {C : Type*} [Fintype C] [DecidableEq C]
    (presence presenceRate value : C → ℝ) (reward τ receiverPresence η : ℝ)
    (j : C) (response : ℝ → ℝ) (responseDerivative : ℝ)
    (hk : HasDerivAt response responseDerivative
      (reward + ∑ k, (presenceRate k - presence k / τ) * value k)) :
    HasDerivAt
      (fun z ↦ receiverPresence * η * response
        (reward + ∑ k, (presenceRate k - presence k / τ) * Function.update value j z k))
      (receiverPresence * η * responseDerivative * (presenceRate j - presence j / τ))
      (value j) := by
  have h := valueDrift_cross_derivative receiverPresence η (presenceRate j) (presence j)
    τ (reward + ∑ k, (presenceRate k - presence k / τ) * value k) (value j)
    response responseDerivative hk
  convert h using 1
  funext z
  rw [complete_surprise_update]

/-- 02.9: for arbitrary content and value-element types, presence and learning
rate arrays, a vector response satisfying k(0)=0 and a surprise vector equal to
zero give the zero systematic credit matrix. This proves the source's zero-
surprise clause from the response condition; it places no restriction on an
innovation matrix. -/
theorem zero_surprise_credit {C E : Type*} (presence : C → ℝ) (η : E → ℝ)
    (response : (E → ℝ) → E → ℝ) (surprise : E → ℝ)
    (hresponse : response (fun _ ↦ 0) = fun _ ↦ 0) (hsurprise : surprise = fun _ ↦ 0) :
    valueDrift presence (fun b ↦ η b * response surprise b) = 0 := by
  rw [hsurprise, hresponse]
  simpa using valueDrift_zero (E := E) presence

/-- 02.9: in the identity-presence trace member, a positive initial trace and
arbitrary real trace rate with zero driving activity give a positive exponential
trace and nonzero systematic credit against any nonzero real response, at any
real time. The displayed derivative verifies D4 for that zero-activity
comparison. This exhibits why instantaneous zero activity need not remove
credit; it does not assert a zero-activity noisy trajectory. -/
theorem zero_activity_nonzero_credit {rate traceStart response t : ℝ}
    (htrace : 0 < traceStart) (hresponse : response ≠ 0) :
    HasDerivAt (fun s ↦ traceStart * Real.exp (-rate * s))
      (rate * (0 - traceStart * Real.exp (-rate * t))) t ∧
      0 < traceStart * Real.exp (-rate * t) ∧
      traceStart * Real.exp (-rate * t) * response ≠ 0 := by
  have hd := (((hasDerivAt_id t).const_mul (-rate)).exp).const_mul traceStart
  have hpos : 0 < traceStart * Real.exp (-rate * t) := mul_pos htrace (Real.exp_pos _)
  refine ⟨?_, hpos, mul_ne_zero hpos.ne' hresponse⟩
  convert hd using 1
  · rfl
  · dsimp only [id_eq]
    ring

end
end MindFormal
