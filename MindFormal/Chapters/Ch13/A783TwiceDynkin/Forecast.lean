import MindFormal.Tools.A783TwiceDynkin.Bump
import MindFormal.Tools.A783TwiceDynkin.Dynkin
import MindFormal.Equations.AssembledDrift
set_option linter.style.header false

/-! **13.12's forecast and its first generator image, on the actual drift.** With presence the
trace `r_i` of one trace index `l₀` (`c(r) = r`, presence rate `λ`), one value horizon `τv` and a
projection `ℓ` with `ℓᵀ[η ⊙ k(z)] = η_* ℓᵀ z`, the forecast is `Π = Σ r_i w_i`, `w_i = ℓᵀ v_i(τv)`.
Its coordinate derivatives are computed along coordinate lines; the generator of the assembled
drift with any covariance whose trace rows and columns vanish sends it to
`λ Σ w_i (x_i - r_i) + η_* S₂ δ_*`, `δ_* = d + Σ_j (λ (x_j - r_j) - r_j/τ) w_j`, whose activity
derivative is `λ (1 + η_* S₂) w_j` and whose relation derivatives vanish. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open Set GroupsWorld
attribute [local instance] Classical.propDecidable

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The projected value `w_i = ℓᵀ v_i(τv)`. -/
def projValue (ℓ : Fin n → ℝ) (τv : T) (s : MindState (Fin N) n T Λ) (i : Fin N) : ℝ :=
  ∑ b, ℓ b * mindValue s i b τv

/-- The forecast `Π = Σ r_i w_i`. -/
def forecast (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ) (s : MindState (Fin N) n T Λ) : ℝ :=
  ∑ i, mindTrace s i l₀ * projValue ℓ τv s i

/-- The forecast's first generator image `λ Σ w_i (x_i - r_i) + η_* S₂ δ_*`. -/
def forecastImage (lam ηs dℓ τlen : ℝ) (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ)
    (s : MindState (Fin N) n T Λ) : ℝ :=
  lam * ∑ i, projValue ℓ τv s i * (mindActivity s i - mindTrace s i l₀) +
    ηs * (∑ i, mindTrace s i l₀ ^ 2) * (dℓ + ∑ j, (lam * (mindActivity s j - mindTrace s j l₀) -
      mindTrace s j l₀ / τlen) * projValue ℓ τv s j)

theorem forecast_contDiff (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ) :
    ContDiff ℝ 2 (forecast (N := N) ℓ τv l₀) := by
  unfold forecast projValue mindTrace mindValue
  fun_prop

theorem forecastImage_contDiff (lam ηs dℓ τlen : ℝ) (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ) :
    ContDiff ℝ 2 (forecastImage (N := N) lam ηs dℓ τlen ℓ τv l₀) := by
  unfold forecastImage projValue mindTrace mindValue mindActivity
  fun_prop

theorem sum_basis {I : Type*} [Fintype I] (c : I) (g : I → ℝ) :
    ∑ k, stateBasis k c * g k = g c := by
  simp only [stateBasis, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem basis_cross {I : Type*} (k c c' : I) (h : c ≠ c') :
    stateBasis k c * stateBasis k c' = 0 := by
  simp only [stateBasis, Pi.single_apply]
  split_ifs with h1 h2 <;> simp_all

omit [Fintype T] [Fintype Λ] in
theorem projValue_line (ℓ : Fin n → ℝ) (τv : T) (x v : MindState (Fin N) n T Λ) (t : ℝ)
    (i : Fin N) : projValue ℓ τv (x + t • v) i = projValue ℓ τv x i + t * projValue ℓ τv v i := by
  simp only [projValue, mindValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

omit [Fintype T] [Fintype Λ] in
/-- The forecast is quadratic: its value along any line. -/
theorem forecast_line (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ) (x v : MindState (Fin N) n T Λ)
    (t : ℝ) : forecast ℓ τv l₀ (x + t • v) = forecast ℓ τv l₀ x +
      t * ∑ i, (mindTrace v i l₀ * projValue ℓ τv x i + mindTrace x i l₀ * projValue ℓ τv v i) +
      t ^ 2 * forecast ℓ τv l₀ v := by
  simp only [forecast, projValue_line, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mindTrace, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype T] [Fintype Λ] in
/-- The forecast vanishes on every coordinate direction: no coordinate is both a trace and a
value. -/
theorem forecast_basis (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ)
    (k : CoordinateIndex (Fin N) n T Λ) : forecast ℓ τv l₀ (stateBasis k) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [projValue, Finset.mul_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  simp only [mindTrace, mindValue]
  rw [mul_left_comm, basis_cross k _ _ (by simp), mul_zero]

/-- The forecast's coordinate derivative. -/
def forecastFirst (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ) (x : MindState (Fin N) n T Λ)
    (k : CoordinateIndex (Fin N) n T Λ) : ℝ :=
  ∑ i, (mindTrace (stateBasis k) i l₀ * projValue ℓ τv x i +
    mindTrace x i l₀ * projValue ℓ τv (stateBasis k) i)

set_option linter.unusedFintypeInType false in
theorem forecast_first (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ) (x : MindState (Fin N) n T Λ)
    (k : CoordinateIndex (Fin N) n T Λ) :
    stateFirst (forecast ℓ τv l₀) x k = forecastFirst ℓ τv l₀ x k :=
  first_of_line ((forecast_contDiff ℓ τv l₀).differentiable (by norm_num) x) k fun t ↦ by
    rw [forecast_line, forecast_basis, mul_zero, add_zero]
    rfl

theorem forecastFirst_contDiff (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ)
    (k : CoordinateIndex (Fin N) n T Λ) :
    ContDiff ℝ 2 fun x : MindState (Fin N) n T Λ ↦ forecastFirst ℓ τv l₀ x k := by
  unfold forecastFirst projValue mindTrace mindValue
  fun_prop

theorem forecast_second (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ) (x : MindState (Fin N) n T Λ)
    (i k : CoordinateIndex (Fin N) n T Λ) :
    stateSecond (forecast ℓ τv l₀) x i k =
      ∑ j, (mindTrace (stateBasis k) j l₀ * projValue ℓ τv (stateBasis i) j +
        mindTrace (stateBasis i) j l₀ * projValue ℓ τv (stateBasis k) j) := by
  rw [second_eq_first (forecast_contDiff ℓ τv l₀)]
  have hfun : (fun y ↦ stateFirst (forecast ℓ τv l₀) y k) =
      fun y ↦ forecastFirst ℓ τv l₀ y k := funext fun y ↦ forecast_first ℓ τv l₀ y k
  rw [hfun]
  refine first_of_line ((forecastFirst_contDiff ℓ τv l₀ k).differentiable (by norm_num) x) i
    fun t ↦ ?_
  simp only [forecastFirst, projValue_line, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mindTrace, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The generator image of the forecast**, for any drift and any covariance whose trace rows
and columns vanish: the trace drift against `w` plus the projected value drift against `r`. -/
theorem gen_forecast (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ)
    (β : MindState (Fin N) n T Λ → CoordinateIndex (Fin N) n T Λ → ℝ)
    (α : MindState (Fin N) n T Λ → CoordinateIndex (Fin N) n T Λ →
      CoordinateIndex (Fin N) n T Λ → ℝ) (x : MindState (Fin N) n T Λ)
    (hrow : ∀ j k, α x (.inr (.inr (.inr (j, l₀)))) k = 0)
    (hcol : ∀ j k, α x k (.inr (.inr (.inr (j, l₀)))) = 0) :
    gen β α (forecast ℓ τv l₀) x = ∑ j, (projValue ℓ τv x j * β x (.inr (.inr (.inr (j, l₀)))) +
      mindTrace x j l₀ * ∑ b, ℓ b * β x (.inr (.inr (.inl (j, b, τv))))) := by
  have h1 : ∑ k, stateFirst (forecast ℓ τv l₀) x k * β x k = ∑ j, (projValue ℓ τv x j *
      β x (.inr (.inr (.inr (j, l₀)))) +
      mindTrace x j l₀ * ∑ b, ℓ b * β x (.inr (.inr (.inl (j, b, τv))))) := by
    simp only [forecast_first, forecastFirst, Finset.sum_mul, add_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · simp only [mindTrace]
      rw [← sum_basis (.inr (.inr (.inr (j, l₀)))) (fun k ↦ projValue ℓ τv x j * β x k)]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [projValue, mindValue, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← sum_basis (.inr (.inr (.inl (j, b, τv))))
        (fun k ↦ mindTrace x j l₀ * (ℓ b * β x k))]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : ∑ i, ∑ k, stateSecond (forecast ℓ τv l₀) x i k * α x i k = 0 := by
    simp only [forecast_second, Finset.sum_mul, add_mul]
    simp only [Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ k, ∑ j, mindTrace (stateBasis k) j l₀ * projValue ℓ τv (stateBasis i) j *
        α x i k = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [mindTrace]
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
        ((sum_basis (.inr (.inr (.inr (j, l₀))))
          (fun k ↦ projValue ℓ τv (stateBasis i) j * α x i k)).trans ?_)
      · ring
      · rw [hcol, mul_zero]
    have e2 : ∑ i, ∑ k, ∑ j, mindTrace (stateBasis i) j l₀ * projValue ℓ τv (stateBasis k) j *
        α x i k = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [mindTrace]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        ((sum_basis (.inr (.inr (.inr (j, l₀))))
          (fun i ↦ projValue ℓ τv (stateBasis k) j * α x i k)).trans ?_)
      · ring
      · rw [hrow, mul_zero]
    rw [e1, e2, add_zero]
  simp only [gen, h1, h2, mul_zero, add_zero]

omit [Fintype T] [Fintype Λ] in
/-- The forecast image along a direction moving only activities and links. -/
theorem forecastImage_line (lam ηs dℓ τlen : ℝ) (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ)
    (x v : MindState (Fin N) n T Λ) (hv : ∀ i l, mindTrace v i l = 0)
    (hw : ∀ i b a, mindValue v i b a = 0) (t : ℝ) :
    forecastImage lam ηs dℓ τlen ℓ τv l₀ (x + t • v) = forecastImage lam ηs dℓ τlen ℓ τv l₀ x +
      t * (lam * (1 + ηs * ∑ i, mindTrace x i l₀ ^ 2) *
        ∑ j, projValue ℓ τv x j * mindActivity v j) := by
  have hp : ∀ i, projValue ℓ τv (x + t • v) i = projValue ℓ τv x i := fun i ↦ by
    rw [projValue_line]
    simp [projValue, hw]
  have hr : ∀ i, mindTrace (x + t • v) i l₀ = mindTrace x i l₀ := fun i ↦ by
    have h := hv i l₀
    simp only [mindTrace] at h ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, mul_zero, add_zero]
  have hx : ∀ i, mindActivity (x + t • v) i = mindActivity x i + t * mindActivity v i :=
    fun i ↦ by simp [mindActivity]
  simp only [forecastImage, hp, hr, hx]
  have e1 : ∑ i, projValue ℓ τv x i * (mindActivity x i + t * mindActivity v i -
      mindTrace x i l₀) = ∑ i, projValue ℓ τv x i * (mindActivity x i - mindTrace x i l₀) +
        t * ∑ i, projValue ℓ τv x i * mindActivity v i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ j, (lam * (mindActivity x j + t * mindActivity v j - mindTrace x j l₀) -
      mindTrace x j l₀ / τlen) * projValue ℓ τv x j = ∑ j, (lam * (mindActivity x j -
        mindTrace x j l₀) - mindTrace x j l₀ / τlen) * projValue ℓ τv x j +
        t * lam * ∑ j, projValue ℓ τv x j * mindActivity v j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e1, e2]
  ring

omit [Fintype T] [Fintype Λ] in
theorem basis_trace (k : CoordinateIndex (Fin N) n T Λ)
    (hk : ∀ i l, k ≠ .inr (.inr (.inr (i, l)))) (i : Fin N) (l : Λ) :
    mindTrace (stateBasis k) i l = 0 := by
  simp only [mindTrace, stateBasis, Pi.single_apply]
  split_ifs with h
  · exact absurd h.symm (hk i l)
  · rfl

omit [Fintype T] [Fintype Λ] in
theorem basis_value (k : CoordinateIndex (Fin N) n T Λ)
    (hk : ∀ i b a, k ≠ .inr (.inr (.inl (i, b, a)))) (i : Fin N) (b : Fin n) (a : T) :
    mindValue (stateBasis k) i b a = 0 := by
  simp only [mindValue, stateBasis, Pi.single_apply]
  split_ifs with h
  · exact absurd h.symm (hk i b a)
  · rfl

set_option linter.unusedFintypeInType false in
/-- **The activity derivative of the forecast image is `λ (1 + η_* S₂) w_j`.** -/
theorem forecastImage_activity (lam ηs dℓ τlen : ℝ) (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ)
    (x : MindState (Fin N) n T Λ) (j : Fin N) :
    stateFirst (forecastImage lam ηs dℓ τlen ℓ τv l₀) x (.inr (.inl j)) =
      lam * (1 + ηs * ∑ i, mindTrace x i l₀ ^ 2) * projValue ℓ τv x j := by
  refine first_of_line ((forecastImage_contDiff lam ηs dℓ τlen ℓ τv l₀).differentiable
    (by norm_num) x) _ fun t ↦ ?_
  rw [forecastImage_line lam ηs dℓ τlen ℓ τv l₀ x _ (basis_trace _ (by simp))
    (basis_value _ (by simp))]
  have hb : ∀ i, mindActivity (stateBasis (.inr (.inl j) : CoordinateIndex (Fin N) n T Λ)) i =
      if i = j then 1 else 0 := fun i ↦ by
    simp only [mindActivity, stateBasis, Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq]
  simp only [hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

set_option linter.unusedFintypeInType false in
/-- **The relation derivatives of the forecast image vanish.** -/
theorem forecastImage_relation (lam ηs dℓ τlen : ℝ) (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ)
    (x : MindState (Fin N) n T Λ) (p : Fin N × Fin N) :
    stateFirst (forecastImage lam ηs dℓ τlen ℓ τv l₀) x (.inl p) = 0 := by
  refine first_of_line ((forecastImage_contDiff lam ηs dℓ τlen ℓ τv l₀).differentiable
    (by norm_num) x) _ fun t ↦ ?_
  rw [forecastImage_line lam ηs dℓ τlen ℓ τv l₀ x _ (basis_trace _ (by simp))
    (basis_value _ (by simp))]
  have : ∀ j, mindActivity (stateBasis (.inl p : CoordinateIndex (Fin N) n T Λ)) j = 0 :=
    fun j ↦ by simp [mindActivity, stateBasis]
  simp [this]

set_option linter.unusedFintypeInType false in
/-- **The activity derivative of the forecast vanishes.** -/
theorem forecast_activity (ℓ : Fin n → ℝ) (τv : T) (l₀ : Λ) (x : MindState (Fin N) n T Λ)
    (j : Fin N) : stateFirst (forecast ℓ τv l₀) x (.inr (.inl j)) = 0 := by
  rw [forecast_first]
  simp [forecastFirst, basis_trace _ (by simp : ∀ i l, (.inr (.inl j) :
    CoordinateIndex (Fin N) n T Λ) ≠ .inr (.inr (.inr (i, l)))),
    projValue, basis_value _ (by simp : ∀ i b a, (.inr (.inl j) :
    CoordinateIndex (Fin N) n T Λ) ≠ .inr (.inr (.inl (i, b, a))))]

end
end MindFormal.A783TwiceDynkin
