import MindFormal.Chapters.Ch13.A783TwiceDynkin.Forecast
import MindFormal.Equations.AdmittedMind
import MindFormal.Equations.CanonicalPresence
set_option linter.style.header false

/-! **The coefficients of 13.12 and 03.11 on the assembled drift.** With linear presence
`c(r) = r_{l₀}`, the presence rate is `λ (x - r)`; with the projection `ℓ` the projected value
drift is `r_j η_* δ_*`; so the generator of the assembled drift sends the forecast to its image.
Between two input arms that agree off one nonprimary channel and shift its transformed input by
`z`, the generator difference on the image is `ν λ (1 + η_* S₂) Σ_j w_j (T_j(z) - T_j(0))`, and
on 03.11's common branch `Σ_j w_j (T_j(z) - T_j(0)) = z H / (P (P + z))`. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open Set GroupsWorld
attribute [local instance] Classical.propDecidable

theorem gen_congr {I : Type*} [Fintype I] [DecidableEq I] (β : (I → ℝ) → I → ℝ)
    (α : (I → ℝ) → I → I → ℝ) {F F' : (I → ℝ) → ℝ} {x : I → ℝ}
    (h1 : ∀ k, stateFirst F x k = stateFirst F' x k)
    (h2 : ∀ i k, stateSecond F x i k = stateSecond F' x i k) :
    gen β α F x = gen β α F' x := by
  simp only [gen, h1, h2]

theorem gen_sub {I : Type*} [Fintype I] [DecidableEq I] (β₁ β₀ : (I → ℝ) → I → ℝ)
    (α : (I → ℝ) → I → I → ℝ) (F : (I → ℝ) → ℝ) (x : I → ℝ) :
    gen β₁ α F x - gen β₀ α F x = ∑ k, stateFirst F x k * (β₁ x k - β₀ x k) := by
  simp only [gen, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Linear presence `c(r) = r_{l₀}` has gradient the `l₀` indicator on the physical orthant. -/
theorem linear_presence_gradient {Λ : Type*} [Fintype Λ] (l₀ : Λ) {r : Λ → ℝ} (hr : 0 ≤ r)
    (l : Λ) : canonicalPresenceGradient (fun r : Λ → ℝ ↦ r l₀) r l = if l = l₀ then 1 else 0 := by
  have hd : HasFDerivAt (fun r : Λ → ℝ ↦ r l₀)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ ↦ ℝ) l₀) r := hasFDerivAt_apply l₀ r
  have hint : (interior {r : Λ → ℝ | 0 ≤ r}).Nonempty := by
    refine ⟨fun _ ↦ 1, mem_interior.mpr ⟨Set.pi univ fun _ ↦ Ioi 0, fun y hy l ↦ ?_,
      isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi, fun l _ ↦ by simp⟩⟩
    exact (hy l (mem_univ l)).le
  have hu : UniqueDiffWithinAt ℝ {r : Λ → ℝ | 0 ≤ r} r :=
    uniqueDiffOn_convex (convex_Ici (0 : Λ → ℝ)) hint r hr
  unfold canonicalPresenceGradient
  rw [hd.hasFDerivWithinAt.fderivWithin hu]
  simp only [ContinuousLinearMap.proj_apply, Pi.single_apply]
  by_cases h : l = l₀
  · subst h; simp
  · simp [h, Ne.symm h]

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]

omit [Fintype T] in
/-- The presence rate under linear presence. -/
theorem presenceRate_linear (I : EquationInstance N n T Λ J) {l₀ : Λ}
    (hpres : I.presence = fun r ↦ r l₀) (x : MindState (Fin N) n T Λ)
    (hx : PhysicalMindState x) (j : Fin N) :
    assembledPresenceRate I.drift x j = I.rate l₀ * (mindActivity x j - mindTrace x j l₀) := by
  simp only [assembledPresenceRate, EquationInstance.drift, hpres]
  rw [Finset.sum_eq_single l₀]
  · rw [linear_presence_gradient l₀ (fun l ↦ hx.2 j l)]
    simp
  · intro l _ hl
    rw [linear_presence_gradient l₀ (fun l ↦ hx.2 j l)]
    simp [hl]
  · simp

omit [Fintype T] in
/-- **The projected value drift is `r_j η_* δ_*`.** -/
theorem value_projection (I : EquationInstance N n T Λ J) {l₀ : Λ}
    (hpres : I.presence = fun r ↦ r l₀) {τv : T} {ℓ : Fin n → ℝ} {ηs : ℝ}
    (hproj : ∀ z, ∑ b, ℓ b * (I.η b * I.response z b) = ηs * ∑ b, ℓ b * z b)
    (u q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) (hx : PhysicalMindState x) (j : Fin N) :
    ∑ b, ℓ b * assembledDrift I.drift u q x (.inr (.inr (.inl (j, b, τv)))) =
      mindTrace x j l₀ * ηs * ((∑ b, ℓ b * I.drift.reward u b) +
        ∑ i, (I.rate l₀ * (mindActivity x i - mindTrace x i l₀) - mindTrace x i l₀ / I.τ τv) *
          projValue ℓ τv x i) := by
  have h1 : ∀ b, assembledDrift I.drift u q x (.inr (.inr (.inl (j, b, τv)))) =
      mindTrace x j l₀ * (I.η b * I.response (assembledResidual I.drift u x τv) b) := fun b ↦ by
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, EquationInstance.drift, hpres]
    ring
  simp only [h1]
  have h2 : ∑ b, ℓ b * (mindTrace x j l₀ * (I.η b * I.response (assembledResidual I.drift u x τv)
      b)) = mindTrace x j l₀ * ∑ b, ℓ b * (I.η b * I.response (assembledResidual I.drift u x τv)
        b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h2, hproj, mul_assoc]
  congr 2
  have hp : ∀ r, I.drift.presence r = r l₀ := fun r ↦ by simp [EquationInstance.drift, hpres]
  have hτ : I.drift.τ = I.τ := rfl
  simp only [assembledResidual, presenceRate_linear I hpres x hx, hp, hτ,
    mul_add, Finset.sum_add_distrib, projValue, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **The generator of the assembled drift sends the forecast to its first image**, for any
covariance whose trace rows and columns vanish. -/
theorem gen_forecast_drift (I : EquationInstance N n T Λ J) {l₀ : Λ}
    (hpres : I.presence = fun r ↦ r l₀) {τv : T} {ℓ : Fin n → ℝ} {ηs : ℝ}
    (hproj : ∀ z, ∑ b, ℓ b * (I.η b * I.response z b) = ηs * ∑ b, ℓ b * z b)
    (u q : Fin N → ℝ) (α : MindState (Fin N) n T Λ → CoordinateIndex (Fin N) n T Λ →
      CoordinateIndex (Fin N) n T Λ → ℝ) (x : MindState (Fin N) n T Λ)
    (hx : PhysicalMindState x) (hrow : ∀ j k, α x (.inr (.inr (.inr (j, l₀)))) k = 0)
    (hcol : ∀ j k, α x k (.inr (.inr (.inr (j, l₀)))) = 0) :
    gen (assembledDrift I.drift u q) α (forecast ℓ τv l₀) x =
      forecastImage (I.rate l₀) ηs (∑ b, ℓ b * I.drift.reward u b) (I.τ τv) ℓ τv l₀ x := by
  rw [gen_forecast ℓ τv l₀ _ α x hrow hcol]
  simp only [value_projection I hpres hproj u q x hx]
  have ht : ∀ j, assembledDrift I.drift u q x (.inr (.inr (.inr (j, l₀)))) =
      I.rate l₀ * (mindActivity x j - mindTrace x j l₀) := fun j ↦ by
    simp only [assembledDrift, Sum.elim_inr, EquationInstance.drift]
  simp only [ht, forecastImage, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The generator difference between two input arms**: the arms agree off one nonprimary
channel `ch`, so delivery, the trace drift and the projected value drift agree; the read has no
relation derivative; only the activity targets differ. -/
theorem gen_arm_difference (I : EquationInstance N n T Λ J) (ch : Fin N)
    (hch : ch ∉ I.primary) {u u' q : Fin N → ℝ} (hoff : ∀ j, j ≠ ch → u' j = u j)
    (α : MindState (Fin N) n T Λ → CoordinateIndex (Fin N) n T Λ →
      CoordinateIndex (Fin N) n T Λ → ℝ) (F : MindState (Fin N) n T Λ → ℝ)
    (x : MindState (Fin N) n T Λ) (hrel : ∀ p, stateFirst F x (.inl p) = 0) :
    gen (assembledDrift I.drift u' q) α F x - gen (assembledDrift I.drift u q) α F x =
      I.activity.ν * ∑ j, stateFirst F x (.inr (.inl j)) *
        (normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u' q x) j -
          normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q x) j) := by
  have hrew : I.drift.reward u' = I.drift.reward u := by
    simp only [EquationInstance.drift]
    congr 1
    funext i
    exact hoff i.val fun h ↦ hch (h ▸ i.property)
  rw [gen_sub]
  simp only [Fintype.sum_sum_type]
  have hres : ∀ a, assembledResidual I.drift u' x a = assembledResidual I.drift u x a :=
    fun a ↦ by funext b; simp only [assembledResidual, hrew]
  have hv : ∀ p : Fin N × Fin n × T, assembledDrift I.drift u' q x (.inr (.inr (.inl p))) -
      assembledDrift I.drift u q x (.inr (.inr (.inl p))) = 0 := fun p ↦ by
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hres, sub_self]
  have ht : ∀ p : Fin N × Λ, assembledDrift I.drift u' q x (.inr (.inr (.inr p))) -
      assembledDrift I.drift u q x (.inr (.inr (.inr p))) = 0 := fun p ↦ by
    simp only [assembledDrift, Sum.elim_inr, sub_self]
  simp only [hv, ht, hrel, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hact : I.drift.activity = I.activity := rfl
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hact]
  ring

/-- **03.11's normalized-fraction identity on a common branch**: when only the transformed input
of `ch` moves, by `z`, and the active set `K ∋ ch` is the same in both arms, every other target
below the floor, `Σ_j w_j (T_j(z) - T_j(0)) = z H / (P (P + z))` with `P` the pool and
`H = P w_ch - Σ_{j ∈ K} w_j J_j`. -/
theorem branch_difference {C : Type*} [Fintype C] [DecidableEq C] (σ g : ℝ) (Jv w : C → ℝ)
    (ch : C) (K : Finset C) (hch : ch ∈ K) (z : ℝ) (hP : 0 < pool σ Jv)
    (hPz : 0 < pool σ Jv + z)
    (hK0 : ∀ j ∈ K, 0 < Jv j / pool σ Jv - g)
    (hKz : ∀ j ∈ K, 0 < (Jv j + if j = ch then z else 0) / (pool σ Jv + z) - g)
    (hn0 : ∀ j ∉ K, Jv j / pool σ Jv - g ≤ 0)
    (hnz : ∀ j ∉ K, (Jv j + if j = ch then z else 0) / (pool σ Jv + z) - g ≤ 0) :
    ∑ j, w j * (normalizedTarget σ g (fun j ↦ Jv j + if j = ch then z else 0) j -
      normalizedTarget σ g Jv j) =
      z * (pool σ Jv * w ch - ∑ j ∈ K, w j * Jv j) / (pool σ Jv * (pool σ Jv + z)) := by
  have hpool : pool σ (fun j ↦ Jv j + if j = ch then z else 0) = pool σ Jv + z := by
    simp only [pool, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hterm : ∀ j, w j * (normalizedTarget σ g (fun j ↦ Jv j + if j = ch then z else 0) j -
      normalizedTarget σ g Jv j) = if j ∈ K then
        w j * (z * (pool σ Jv * (if j = ch then 1 else 0) - Jv j)) /
          (pool σ Jv * (pool σ Jv + z)) else 0 := by
    intro j
    simp only [normalizedTarget, hpool]
    have hP' := hP.ne'
    have hPz' := hPz.ne'
    by_cases hj : j ∈ K
    · simp only [hj, ↓reduceIte]
      rw [max_eq_left (hKz j hj).le, max_eq_left (hK0 j hj).le]
      by_cases hjc : j = ch
      · simp only [hjc, ↓reduceIte]
        field_simp
        ring
      · simp only [hjc, ↓reduceIte, add_zero]
        field_simp
        ring
    · simp only [hj, ↓reduceIte]
      rw [max_eq_right (hnz j hj), max_eq_right (hn0 j hj), sub_self, mul_zero]
  simp only [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
  congr 1
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' K ch, Finset.mul_sum]
  simp only [hch, ↓reduceIte]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

end
end MindFormal.A783TwiceDynkin
