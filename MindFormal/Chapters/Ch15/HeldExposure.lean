import MindFormal.Chapters.Ch08
set_option linter.style.header false

/-! TX2.3 and IX4.2 use the existing III comparison, at every element's
own rate. No exposure is claimed to be an exact noisy trajectory. -/
namespace MindFormal.Transactions
noncomputable section
open MeasureTheory Set
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- The closed held-presence acquisition map, including the complete forecast. -/
def heldValueMap (F : Fin N → ℝ) (eta tau delivery t : ℝ) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ v i + F i / (∑ j, F j ^ 2) *
    (tau * delivery - ∑ j, F j * v j) *
      (1 - Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * t))

theorem held_value_map {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C : ValueComparison I a) (hk : ∀ z, I.response z = z) (F : Fin N → ℝ)
    (b : Fin n) {K t : ℝ} (ht : 0 ≤ t)
    (hC : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hS : ∑ j, F j ^ 2 ≠ 0)
    (hK : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K) :
    (fun i ↦ mindValue (C.path t) i b a) =
      heldValueMap F (I.η b) (I.τ a) K t (fun i ↦ mindValue (C.path 0) i b a) := by
  funext i
  exact (result_13_18_clause_8 A C hk F b ht hC hD hS hK).1 i

omit [Fintype T] [Fintype J] in
/-- Zero presence gives zero III drift even with full, nonlinear shared surprise. -/
theorem blank_value_constant {I : EquationInstance N n T Λ J} {a : T}
    (C : ValueComparison I a) {t : ℝ} (ht : 0 ≤ t)
    (blank : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = 0)
    (i : Fin N) (b : Fin n) :
    mindValue (C.path t) i b a = mindValue (C.path 0) i b a := by
  rw [C.value t ht i b]
  have hz : (∫ w in (0 : ℝ)..t,
      assembledDrift I.drift (C.input w) (C.mode w) (C.path w)
        (.inr (.inr (.inl (i,b,a))))) = 0 := by
    calc
      _ = ∫ w in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro w hw
        rw [uIcc_of_le ht] at hw
        dsimp only
        rw [valueDrift_eq]
        change I.presence _ * _ * _ = 0
        rw [blank w hw i, zero_mul, zero_mul]
      _ = 0 := by simp
  rw [hz, add_zero]

/-- TX2.3: a single owned good, compared with a blank exposure of equal length.
Every rate/horizon is quantified separately; entering values are matched. -/
theorem ownership_held_forecasts {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) (a : T) (own non : ValueComparison I a)
    (hk : ∀ z, I.response z = z) (good : Fin N) (b : Fin n)
    {chi K t : ℝ} (hchi : 0 < chi) (ht : 0 ≤ t)
    (hC : ∀ w ∈ Icc 0 t, ∀ j,
      I.presence (mindTrace (own.path w) j) = if j = good then chi else 0)
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (own.path w) j = 0)
    (hK : ∀ w ∈ Icc 0 t, I.drift.reward (own.input w) b = K)
    (blank : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (non.path w) j) = 0)
    (matched : ∀ j, mindValue (own.path 0) j b a = mindValue (non.path 0) j b a) :
    (mindValue (own.path t) good b a - mindValue (non.path t) good b a =
      (I.τ a * K / chi - mindValue (own.path 0) good b a) *
        (1 - Real.exp (-(I.η b * chi ^ 2 / I.τ a) * t))) ∧
    (∀ j, j ≠ good → mindValue (own.path t) j b a - mindValue (non.path t) j b a = 0) := by
  classical
  let F : Fin N → ℝ := fun j ↦ if j = good then chi else 0
  have hS : (∑ j, F j ^ 2) = chi ^ 2 := by simp [F, ite_pow]
  have hval := held_value_map A own hk F b ht hC hD (by rw [hS]; positivity) hK
  have hgood := congrFun hval good
  simp only [heldValueMap, hS, F, ite_true] at hgood
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hgood
  constructor
  · rw [blank_value_constant non ht blank, ← matched good]
    rw [hgood]
    field_simp
    ring
  · intro j hj
    have h := congrFun hval j
    simp only [heldValueMap, F, ite_eq_right hj, zero_div, zero_mul, add_zero] at h
    rw [h, blank_value_constant non ht blank, matched j, sub_self]

/-- A single pattern's full forecast shortfall after held exposure. -/
theorem held_forecast_shortfall {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) {a : T} (C : ValueComparison I a)
    (hk : ∀ z, I.response z = z) (F : Fin N → ℝ) (b : Fin n)
    {K t : ℝ} (ht : 0 ≤ t)
    (hC : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hS : ∑ j, F j ^ 2 ≠ 0)
    (hK : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K) :
    I.τ a * K - C.forecast F b t =
      (I.τ a * K - C.forecast F b 0) *
        Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * t) := by
  have h := held_value_map A C hk F b ht hC hD hS hK
  have hp : C.forecast F b t = C.forecast F b 0 +
      (I.τ a * K - C.forecast F b 0) *
        (1 - Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * t)) := by
    unfold ValueComparison.forecast
    simp_rw [congrFun h]
    unfold heldValueMap
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    calc
      _ = (∑ j, F j ^ 2) / (∑ j, F j ^ 2) *
          (I.τ a * K - ∑ j, F j * mindValue (C.path 0) j b a) *
          (1 - Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * t)) := by
            simp only [Finset.sum_div, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = _ := by rw [div_self hS, one_mul]
  rw [hp]
  ring

/-- IX4.2: experience followed by fresh ownership at the same full target.
The second episode starts at the computed first endpoint, not a reset bank. -/
theorem fresh_ownership_after_experience {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) {a : T} (prior fresh : ValueComparison I a)
    (hk : ∀ z, I.response z = z) (F : Fin N → ℝ) (b : Fin n) (good : Fin N)
    {K t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hCp : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (prior.path w) j) = F j)
    (hDp : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (prior.path w) j = 0)
    (hKp : ∀ w ∈ Icc 0 t, I.drift.reward (prior.input w) b = K)
    (hCf : ∀ w ∈ Icc 0 h, ∀ j, I.presence (mindTrace (fresh.path w) j) = F j)
    (hDf : ∀ w ∈ Icc 0 h, ∀ j, assembledPresenceRate I.drift (fresh.path w) j = 0)
    (hKf : ∀ w ∈ Icc 0 h, I.drift.reward (fresh.input w) b = K)
    (hS : ∑ j, F j ^ 2 ≠ 0)
    (joined : ∀ j, mindValue (fresh.path 0) j b a = mindValue (prior.path t) j b a) :
    (I.τ a * K - prior.forecast F b t =
      (I.τ a * K - prior.forecast F b 0) *
        Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * t)) ∧
    mindValue (fresh.path h) good b a - mindValue (fresh.path 0) good b a =
      F good / (∑ j, F j ^ 2) * (I.τ a * K - prior.forecast F b 0) *
        Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * t) *
          (1 - Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * h)) := by
  have hp := held_forecast_shortfall A prior hk F b ht hCp hDp hS hKp
  have hf := congrFun (held_value_map A fresh hk F b hh hCf hDf hS hKf) good
  have hj : fresh.forecast F b 0 = prior.forecast F b t := by
    simp only [ValueComparison.forecast, joined]
  change mindValue (fresh.path h) good b a = mindValue (fresh.path 0) good b a +
    F good / (∑ j, F j ^ 2) * (I.τ a * K - fresh.forecast F b 0) *
      (1 - Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * h)) at hf
  rw [hj, hp] at hf
  exact ⟨hp, by rw [hf]; ring⟩

/-- IX4.2's *new* ownership increment after prior training, compared with
a matched blank arm. The blank arm is proved constant by III. -/
theorem fresh_endowment_after_experience {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) {a : T} (prior fresh blank : ValueComparison I a)
    (hk : ∀ z, I.response z = z) (F : Fin N → ℝ) (b : Fin n) (good : Fin N)
    {K t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hCp : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (prior.path w) j) = F j)
    (hDp : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (prior.path w) j = 0)
    (hKp : ∀ w ∈ Icc 0 t, I.drift.reward (prior.input w) b = K)
    (hCf : ∀ w ∈ Icc 0 h, ∀ j, I.presence (mindTrace (fresh.path w) j) = F j)
    (hDf : ∀ w ∈ Icc 0 h, ∀ j, assembledPresenceRate I.drift (fresh.path w) j = 0)
    (hKf : ∀ w ∈ Icc 0 h, I.drift.reward (fresh.input w) b = K)
    (hS : ∑ j, F j ^ 2 ≠ 0)
    (joined : ∀ j, mindValue (fresh.path 0) j b a = mindValue (prior.path t) j b a)
    (hblank : ∀ w ∈ Icc 0 h, ∀ j, I.presence (mindTrace (blank.path w) j) = 0)
    (matched : ∀ j, mindValue (blank.path 0) j b a = mindValue (prior.path t) j b a) :
    (I.τ a * K - prior.forecast F b t =
      (I.τ a * K - prior.forecast F b 0) *
        Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * t)) ∧
    mindValue (fresh.path h) good b a - mindValue (blank.path h) good b a =
      F good / (∑ j, F j ^ 2) * (I.τ a * K - prior.forecast F b 0) *
        Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * t) *
          (1 - Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * h)) := by
  have h := fresh_ownership_after_experience A prior fresh hk F b good ht hh
    hCp hDp hKp hCf hDf hKf hS joined
  rw [blank_value_constant blank hh hblank, matched good, ← joined good]
  exact h

end
end MindFormal.Transactions
