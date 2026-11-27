import MindFormal.Chapters.Ch07.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.29's instantaneous identities, on the admitted mind's complete drift with every part moving: the
structural bracket before gain, the balance of both writers, the gain's and the value rates'
invariance of the balanced states, the write made during retrieval, the attended receiver's write
and the pool shares, the stored value elements, and the gain's effect on the target's time
derivative. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

/-- 12.29 (RC9.1): the structural bracket 𝒥_ij=(1−β)𝒞_jℰ_i+βx_i(𝒞_j−W_ij) before gain, with the
receiver's drive D(u_i,q_i,v_i) in its error. -/
def structuralBracket (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) : ℝ :=
  (1 - d.β) * d.presence (mindTrace s j) *
      (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l) +
    d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)

/-- 12.29 (RC9.1): the current write gain M(|δ|), read from the complete surprise. -/
def currentGain (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) : ℝ :=
  d.gain (fun a b ↦ |assembledResidual d u s a b|)

/-- 12.29 (RC9.5): the presence load 𝓛=Σ_j𝒞_jx_j. -/
def presenceLoad (d : MindDriftData (Fin N) n T Λ) (s : MindState (Fin N) n T Λ) : ℝ :=
  ∑ j, d.presence (mindTrace s j) * mindActivity s j

/-- 12.29 (RC9.1): every relation drift is the current gain times its structural bracket. -/
theorem relation_drift_eq (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u q s (.inl (i, j)) = currentGain d u s * structuralBracket d u q s i j := by
  simp only [assembledDrift, Sum.elim_inl, currentGain, structuralBracket]
  ring

/-- 12.29 (RC9.5): with all traces at their activities the presence rate vanishes, so the complete
surprise is the delivery less the stored forecast, κ_b(u)−Π_b(τ)/τ. -/
theorem residual_of_settled_traces (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (hr : ∀ i l, mindTrace s i l = mindActivity s i) (a : T)
    (b : Fin n) :
    assembledResidual d u s a b =
      d.reward u b - ∑ j, d.presence (mindTrace s j) / d.τ a * mindValue s j b a := by
  have h0 : ∀ j, assembledPresenceRate d s j = 0 := by
    intro j
    simp [assembledPresenceRate, hr]
  simp only [assembledResidual, h0, zero_sub, neg_mul, Finset.sum_neg_distrib]
  ring

omit [Fintype Λ] in
/-- 12.29 (RC9.5), the algebra: with 0<β<1, x>0 and 𝓛=Σ_l𝒞_lX_l ≥ 0, every bracket
(1−β)𝒞_j(e−Σ_lW_lX_l)+βx(𝒞_j−W_j) vanishes exactly at W_j=[(1−β)e+βx]/[βx+(1−β)𝓛]·𝒞_j. -/
theorem row_balance_algebra {ι : Type*} [Fintype ι] {β x e : ℝ} (C W X : ι → ℝ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hx : 0 < x) (hL : 0 ≤ ∑ l, C l * X l) :
    (∀ j, (1 - β) * C j * (e - ∑ l, W l * X l) + β * x * (C j - W j) = 0) ↔
      ∀ j, W j = ((1 - β) * e + β * x) / (β * x + (1 - β) * ∑ l, C l * X l) * C j := by
  have hD : 0 < β * x + (1 - β) * ∑ l, C l * X l := by nlinarith
  constructor
  · intro h
    have h1 : ∀ j, β * x * W j = C j * ((1 - β) * (e - ∑ l, W l * X l) + β * x) := fun j ↦ by
      linear_combination -(h j)
    have h2 : β * x * ∑ l, W l * X l =
        ((1 - β) * (e - ∑ l, W l * X l) + β * x) * ∑ l, C l * X l := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by linear_combination X l * h1 l
    have hS : (∑ l, W l * X l) * (β * x + (1 - β) * ∑ l, C l * X l) =
        (∑ l, C l * X l) * ((1 - β) * e + β * x) := by linear_combination h2
    intro j
    rw [div_mul_eq_mul_div, eq_div_iff hD.ne']
    have hbx : β * x ≠ 0 := (mul_pos hβ0 hx).ne'
    apply mul_left_cancel₀ hbx
    linear_combination (β * x + (1 - β) * ∑ l, C l * X l) * h1 j - C j * (1 - β) * hS
  · intro h j
    set κ := ((1 - β) * e + β * x) / (β * x + (1 - β) * ∑ l, C l * X l) with hκdef
    have hκ : κ * (β * x + (1 - β) * ∑ l, C l * X l) = (1 - β) * e + β * x := by
      rw [hκdef]; field_simp
    have hSW : ∑ l, W l * X l = κ * ∑ l, C l * X l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [h l]; ring
    linear_combination (-(1 - β) * C j) * hSW + (-(β * x)) * h j + (-C j) * hκ

omit [Fintype Λ] in
/-- 12.29 (RC9.5): an active receiver's row balances both writers exactly at the one row
W_ij=[(1−β)e_i+βx_i]/[βx_i+(1−β)𝓛]·𝒞_j, the kernel of the balance system being zero. -/
theorem active_row_balance (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hβ0 : 0 < d.β) (hβ1 : d.β < 1)
    (hx : 0 < mindActivity s i) (hL : 0 ≤ presenceLoad d s) :
    (∀ j, structuralBracket d u q s i j = 0) ↔
      ∀ j, mindRelation s i j = ((1 - d.β) * d.drive (u i) (q i) (mindValue s i) +
        d.β * mindActivity s i) / (d.β * mindActivity s i + (1 - d.β) * presenceLoad d s) *
          d.presence (mindTrace s j) := by
  simp only [structuralBracket, presenceLoad]
  exact row_balance_algebra (fun j ↦ d.presence (mindTrace s j)) (mindRelation s i)
    (mindActivity s) hβ0 hβ1 hx hL

omit [Fintype Λ] in
/-- 12.29 (RC9.5): an inactive receiver's row balances exactly when its prediction equals its
drive, or every presence is zero (then II leaves the row free). -/
theorem inactive_row_balance (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hβ1 : d.β < 1) (hx : mindActivity s i = 0) :
    (∀ j, structuralBracket d u q s i j = 0) ↔
      (∀ j, d.presence (mindTrace s j) = 0) ∨
        ∑ l, mindRelation s i l * mindActivity s l = d.drive (u i) (q i) (mindValue s i) := by
  have hb : ∀ j, structuralBracket d u q s i j = (1 - d.β) * d.presence (mindTrace s j) *
      (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l) := by
    intro j; simp [structuralBracket, hx]
  have h1 : (1 - d.β) ≠ 0 := by linarith
  constructor
  · intro h
    by_cases hc : ∀ j, d.presence (mindTrace s j) = 0
    · exact Or.inl hc
    · obtain ⟨j, hj⟩ := not_forall.1 hc
      have := h j
      rw [hb] at this
      rcases mul_eq_zero.1 this with h2 | h2
      · exact absurd h2 (mul_ne_zero h1 hj)
      · exact Or.inr (by linarith)
  · rintro (h | h) j
    · rw [hb, h j]; ring
    · rw [hb, h]; ring

omit [Fintype Λ] in
/-- 12.29 (RC9.3): an admitted transform is nondecreasing: zero at and below zero, nonnegative,
strictly increasing above. -/
theorem transform_monotone (ψ : InputTransform) : Monotone ψ.ψ := by
  intro a b hab
  by_cases hb : b ≤ 0
  · rw [ψ.zero_of_nonpos a (hab.trans hb), ψ.zero_of_nonpos b hb]
  · by_cases ha : a ≤ 0
    · rw [ψ.zero_of_nonpos a ha]; exact ψ.nonneg b
    · exact ψ.increasing.monotoneOn (show a ∈ Ioi 0 from lt_of_not_ge ha)
        (show b ∈ Ioi 0 from lt_of_not_ge hb) hab

/-- 12.29 (RC9.3): a pool with one transformed input raised by Δ: the pool rises by Δ, the raised
share by (P−J_j)Δ/(P(P+Δ)) and every other share falls by J_iΔ/(P(P+Δ)). -/
theorem pool_share_change {σ : ℝ} (J0 J1 : Fin N → ℝ) (j : Fin N) (hσ : 0 < σ)
    (hJ0 : ∀ k, 0 ≤ J0 k) (hJ1 : ∀ k, 0 ≤ J1 k) (hk : ∀ k, k ≠ j → J1 k = J0 k) :
    pool σ J1 = pool σ J0 + (J1 j - J0 j) ∧
    J1 j / pool σ J1 - J0 j / pool σ J0 = (pool σ J0 - J0 j) * (J1 j - J0 j) /
      (pool σ J0 * (pool σ J0 + (J1 j - J0 j))) ∧
    ∀ i, i ≠ j → J1 i / pool σ J1 - J0 i / pool σ J0 = -(J0 i * (J1 j - J0 j)) /
      (pool σ J0 * (pool σ J0 + (J1 j - J0 j))) := by
  have hsum : ∑ k, J1 k = ∑ k, J0 k + (J1 j - J0 j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have : ∑ k ∈ Finset.univ.erase j, J1 k = ∑ k ∈ Finset.univ.erase j, J0 k :=
      Finset.sum_congr rfl fun k hk' ↦ hk k (Finset.ne_of_mem_erase hk')
    rw [this]; ring
  have hP : pool σ J1 = pool σ J0 + (J1 j - J0 j) := by simp only [pool, hsum]; ring
  have hP0 : 0 < pool σ J0 := pool_pos σ J0 hσ hJ0
  have hP1 : 0 < pool σ J1 := pool_pos σ J1 hσ hJ1
  refine ⟨hP, ?_, ?_⟩
  · rw [hP] at hP1 ⊢
    field_simp
    ring
  · intro i hi
    rw [hk i hi, hP]
    rw [hP] at hP1
    field_simp
    ring

/-- 12.29 (RC9.1): the state with every stored value element's sign reversed, the rest unchanged. -/
def negateValues (s : MindState (Fin N) n T Λ) : MindState (Fin N) n T Λ := fun k ↦
  match k with
  | .inr (.inr (.inl _)) => -s k
  | _ => s k

/-- 12.29 (RC9.1): with the same delivered vector, reversing every stored sign turns the surprise δ
into 2κ−δ. -/
theorem residual_negateValues (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (a : T) (b : Fin n) :
    assembledResidual d u (negateValues s) a b =
      2 * d.reward u b - assembledResidual d u s a b := by
  have hp : ∀ j, assembledPresenceRate d (negateValues s) j = assembledPresenceRate d s j :=
    fun _ ↦ rfl
  change d.reward u b + ∑ j, (assembledPresenceRate d (negateValues s) j -
      d.presence (mindTrace s j) / d.τ a) * -mindValue s j b a =
    2 * d.reward u b - (d.reward u b + ∑ j, (assembledPresenceRate d s j -
      d.presence (mindTrace s j) / d.τ a) * mindValue s j b a)
  simp only [hp, mul_neg, Finset.sum_neg_distrib]
  ring

variable {J : Type*} [Fintype T] [Fintype J]

/-- 12.29: the admitted gain is positive at the complete surprise. -/
theorem currentGain_pos {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ) : 0 < currentGain I.drift u s :=
  A.gain_positive _ (fun _ _ ↦ abs_nonneg _)

/-- 12.29 (RC9.5): a state is a zero of the complete drift of I–III and D4 exactly when activities
equal their targets, every trace equals its activity, every structural bracket vanishes, and every
present content's response to the surprise κ−Π/τ vanishes. The gain and value rates are positive. -/
theorem drift_zero_iff {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
        ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0) := by
  have hM := currentGain_pos A u s
  have hν := I.activity.ν_pos
  constructor
  · intro h
    have hc : ∀ k, assembledDrift I.drift u q s k = 0 := fun k ↦ congrFun h k
    have hr : ∀ i l, mindTrace s i l = mindActivity s i := by
      intro i l
      have := hc (.inr (.inr (.inr (i, l))))
      simp only [assembledDrift, Sum.elim_inr] at this
      have hl := A.rate_positive l
      change I.rate l * (mindActivity s i - mindTrace s i l) = 0 at this
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hl.ne'
      · linarith
    refine ⟨?_, hr, ?_, ?_⟩
    · intro i
      have := hc (.inr (.inl i))
      simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl] at this
      change I.activity.ν * (normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i - mindActivity s i) = 0 at this
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hν.ne'
      · linarith
    · intro i j
      have := hc (.inl (i, j))
      rw [relation_drift_eq] at this
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hM.ne'
      · exact h1
    · intro i b a
      have := hc (.inr (.inr (.inl (i, b, a))))
      simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl] at this
      have hη := A.learning_positive b
      have h2 :
          I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0 := by
        have h3 : I.η b * (I.presence (mindTrace s i) *
            I.response (assembledResidual I.drift u s a) b) = 0 := by
          change I.presence (mindTrace s i) * I.η b *
            I.response (assembledResidual I.drift u s a) b = 0 at this
          linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd h4 hη.ne'
        · exact h4
      have h5 : assembledResidual I.drift u s a = fun b' ↦ I.drift.reward u b' -
          ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a :=
        funext fun b' ↦ residual_of_settled_traces I.drift u s hr a b'
      rw [h5] at h2
      exact h2
  · rintro ⟨hx, hr, hJ, hv⟩
    funext k
    rcases k with ij | i | iba | il
    · rw [relation_drift_eq, hJ, mul_zero]; rfl
    · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
      change I.activity.ν * (normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i - mindActivity s i) = 0
      rw [← hx i, sub_self, mul_zero]
    · obtain ⟨i, b, a⟩ := iba
      simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
      have h5 : assembledResidual I.drift u s a = fun b' ↦ I.drift.reward u b' -
          ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a :=
        funext fun b' ↦ residual_of_settled_traces I.drift u s hr a b'
      change I.presence (mindTrace s i) * I.η b *
        I.response (assembledResidual I.drift u s a) b = 0
      rw [h5]
      have := hv i b a
      calc _ = I.η b * (I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
            ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b) := by ring
        _ = 0 := by rw [this, mul_zero]
    · obtain ⟨i, l⟩ := il
      simp only [assembledDrift, Sum.elim_inr]
      change I.rate l * (mindActivity s i - mindTrace s i l) = 0
      rw [hr i l, sub_self, mul_zero]

/-- 12.29: the instance with its gain function and value rates replaced. -/
def EquationInstance.withRates (I : EquationInstance N n T Λ J)
    (M : (T → Fin n → ℝ) → ℝ) (η : Fin n → ℝ) : EquationInstance N n T Λ J :=
  { I with gain := M, η := η }

/-- 12.29: replacing the gain function and value rates by positive ones leaves the zeros of the
complete drift unchanged. -/
theorem drift_zero_withRates_iff {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (M : (T → Fin n → ℝ) → ℝ) (η : Fin n → ℝ) (hM : ∀ z, 0 ≤ z → 0 < M z) (hη : ∀ b, 0 < η b)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    assembledDrift (I.withRates M η).drift u q s = 0 ↔ assembledDrift I.drift u q s = 0 := by
  have key : ∀ k, (assembledDrift (I.withRates M η).drift u q s k = 0 ↔
      assembledDrift I.drift u q s k = 0) := by
    intro k
    rcases k with ⟨i, j⟩ | i | ⟨i, b, a⟩ | ⟨i, l⟩
    · rw [relation_drift_eq, relation_drift_eq]
      have h1 : 0 < currentGain (I.withRates M η).drift u s := hM _ (fun a b ↦ abs_nonneg _)
      have h2 := currentGain_pos A u s
      have hb : structuralBracket (I.withRates M η).drift u q s i j =
          structuralBracket I.drift u q s i j := rfl
      rw [hb, mul_eq_zero, mul_eq_zero]
      simp [h1.ne', h2.ne']
    · exact Iff.rfl
    · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
      change I.presence (mindTrace s i) * η b *
          I.response (assembledResidual I.drift u s a) b = 0 ↔
        I.presence (mindTrace s i) * I.η b *
          I.response (assembledResidual I.drift u s a) b = 0
      have h1 := hη b
      have h2 := A.learning_positive b
      constructor
      · intro h
        have : I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0 := by
          have h3 : η b * (I.presence (mindTrace s i) *
              I.response (assembledResidual I.drift u s a) b) = 0 := by linarith
          exact (mul_eq_zero.1 h3).resolve_left h1.ne'
        calc _ = I.η b * (I.presence (mindTrace s i) *
            I.response (assembledResidual I.drift u s a) b) := by ring
          _ = 0 := by rw [this, mul_zero]
      · intro h
        have : I.presence (mindTrace s i) * I.response (assembledResidual I.drift u s a) b = 0 := by
          have h3 : I.η b * (I.presence (mindTrace s i) *
              I.response (assembledResidual I.drift u s a) b) = 0 := by linarith
          exact (mul_eq_zero.1 h3).resolve_left h2.ne'
        calc _ = η b * (I.presence (mindTrace s i) *
            I.response (assembledResidual I.drift u s a) b) := by ring
          _ = 0 := by rw [this, mul_zero]
    · exact Iff.rfl
  constructor
  · intro h; funext k; exact (key k).1 (congrFun h k)
  · intro h; funext k; exact (key k).2 (congrFun h k)

/-- 12.29 (RC9.4): a link from the cue strengthens, holds or weakens in reference drift exactly as
βx_i(𝒞_cue−W_i,cue)+(1−β)𝒞_cue e_i exceeds, equals or falls below (1−β)𝒞_cue Σ_ℓW_iℓx_ℓ. -/
theorem retrieval_write_sign {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i c : Fin N) :
    let lhs := I.β * mindActivity s i * (I.presence (mindTrace s c) - mindRelation s i c) +
      (1 - I.β) * I.presence (mindTrace s c) * I.drive (u i) (q i) (mindValue s i)
    let rhs := (1 - I.β) * I.presence (mindTrace s c) *
      ∑ l, mindRelation s i l * mindActivity s l
    (0 < assembledDrift I.drift u q s (.inl (i, c)) ↔ rhs < lhs) ∧
    (assembledDrift I.drift u q s (.inl (i, c)) = 0 ↔ lhs = rhs) ∧
    (assembledDrift I.drift u q s (.inl (i, c)) < 0 ↔ lhs < rhs) := by
  intro lhs rhs
  have hM := currentGain_pos A u s
  have hb : structuralBracket I.drift u q s i c = lhs - rhs := by
    change (1 - I.β) * I.presence (mindTrace s c) * (I.drive (u i) (q i) (mindValue s i) -
      ∑ l, mindRelation s i l * mindActivity s l) +
      I.β * mindActivity s i * (I.presence (mindTrace s c) - mindRelation s i c) = lhs - rhs
    simp only [lhs, rhs]; ring
  rw [relation_drift_eq, hb]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ mul_pos hM (by linarith)⟩, ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩,
    ⟨fun h ↦ ?_, fun h ↦ mul_neg_of_pos_of_neg hM (by linarith)⟩⟩
  · have := (pos_iff_pos_of_mul_pos h).1 hM; linarith
  · rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 hM.ne'
    · linarith
  · have : lhs - rhs < 0 := by
      by_contra hc
      have := mul_nonneg hM.le (not_lt.1 hc)
      linarith
    linarith

/-- 12.29 (RC9.3): the native pulse reaching content j at the same state and input: its drive,
transformed input, the pool, every share and target, and the incoming writes of every row. -/
theorem attention_pulse_change {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (j : Fin N) (hu : 0 ≤ u j) (hq : q j = 0) :
    let q' := Function.update q j 1
    let J0 := assembledInputs I.drift u q s
    let J1 := assembledInputs I.drift u q' s
    let P := pool I.activity.σ J0
    let Δψ := J1 j - J0 j
    let Δe := I.drive (u j) 1 (mindValue s j) - I.drive (u j) 0 (mindValue s j)
    0 < Δe ∧ 0 ≤ Δψ ∧ (∀ k, k ≠ j → J1 k = J0 k) ∧ pool I.activity.σ J1 = P + Δψ ∧
    J1 j / pool I.activity.σ J1 - J0 j / P = (P - J0 j) * Δψ / (P * (P + Δψ)) ∧
    (∀ i, i ≠ j → J1 i / pool I.activity.σ J1 - J0 i / P = -(J0 i * Δψ) / (P * (P + Δψ))) ∧
    normalizedTarget I.activity.σ I.activity.g J0 j ≤
      normalizedTarget I.activity.σ I.activity.g J1 j ∧
    (∀ i, i ≠ j → normalizedTarget I.activity.σ I.activity.g J1 i ≤
      normalizedTarget I.activity.σ I.activity.g J0 i) ∧
    (∀ h, assembledDrift I.drift u q' s (.inl (j, h)) - assembledDrift I.drift u q s (.inl (j, h)) =
      currentGain I.drift u s * (1 - I.β) * I.presence (mindTrace s h) * Δe) ∧
    (∀ i h, i ≠ j → assembledDrift I.drift u q' s (.inl (i, h)) =
      assembledDrift I.drift u q s (.inl (i, h))) := by
  intro q' J0 J1 P Δψ Δe
  have hq'j : q' j = 1 := Function.update_self j (1 : ℝ) q
  have hq'k : ∀ k, k ≠ j → q' k = q k := fun k hk ↦ Function.update_of_ne hk 1 q
  have hΔe : 0 < Δe := sub_pos.2 (A.drive_attended (u j) hu (mindValue s j))
  have hJ0 : ∀ k, 0 ≤ J0 k := fun k ↦ I.transform.nonneg _
  have hJ1 : ∀ k, 0 ≤ J1 k := fun k ↦ I.transform.nonneg _
  have hk : ∀ k, k ≠ j → J1 k = J0 k := by
    intro k hkj
    simp only [J1, J0, assembledInputs, rawInput, hq'k k hkj]
  have hraw : J1 j = I.transform.ψ (rawInput (fun k ↦ I.drive (u k) (q k) (mindValue s k))
      (fun k ↦ I.residue (mindTrace s k)) (mindRelation s) (mindActivity s) j + Δe) := by
    simp only [J1, assembledInputs, rawInput, hq'j, Δe, hq]
    congr 1
    change I.drive (u j) 1 (mindValue s j) + I.residue (mindTrace s j) + _ = _
    ring
  have hJ0j : J0 j = I.transform.ψ (rawInput (fun k ↦ I.drive (u k) (q k) (mindValue s k))
      (fun k ↦ I.residue (mindTrace s k)) (mindRelation s) (mindActivity s) j) := rfl
  have hΔψ : 0 ≤ Δψ := by
    simp only [Δψ]; rw [hraw, hJ0j]
    exact sub_nonneg.2 (transform_monotone _ (by linarith))
  obtain ⟨hpool, hshare_j, hshare_i⟩ := pool_share_change J0 J1 j I.activity.σ_pos hJ0 hJ1 hk
  have hP0 : 0 < P := pool_pos _ J0 I.activity.σ_pos hJ0
  have hPJ : 0 < P - J0 j := by
    have : J0 j ≤ ∑ k, J0 k := Finset.single_le_sum (fun k _ ↦ hJ0 k) (Finset.mem_univ j)
    simp only [P, pool]; linarith [I.activity.σ_pos]
  have hden : 0 < P * (P + Δψ) := mul_pos hP0 (by linarith)
  refine ⟨hΔe, hΔψ, hk, hpool, hshare_j, hshare_i, ?_, ?_, ?_, ?_⟩
  · simp only [normalizedTarget]
    apply max_le_max_right
    have : 0 ≤ (P - J0 j) * Δψ / (P * (P + Δψ)) := div_nonneg (mul_nonneg hPJ.le hΔψ) hden.le
    linarith
  · intro i hi
    simp only [normalizedTarget]
    apply max_le_max_right
    have : -(J0 i * Δψ) / (P * (P + Δψ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg (hJ0 i) hΔψ)) hden.le
    linarith [hshare_i i hi]
  · intro h
    rw [relation_drift_eq, relation_drift_eq]
    simp only [structuralBracket, hq'j, hq]
    change currentGain I.drift u s * ((1 - I.β) * I.presence (mindTrace s h) *
        (I.drive (u j) 1 (mindValue s j) - _) + _) - currentGain I.drift u s *
        ((1 - I.β) * I.presence (mindTrace s h) * (I.drive (u j) 0 (mindValue s j) - _) + _) = _
    simp only [Δe]
    ring
  · intro i h hi
    rw [relation_drift_eq, relation_drift_eq]
    simp only [structuralBracket, hq'k i hi]

/-! ### Right derivatives at a matched state (RC9.2) -/

/-- 12.29 (RC9.2): if f(0)=0 has right derivative f' at 0 and g is right-continuous there, fg has
right derivative f'g(0). -/
theorem hasDerivWithinAt_mul_of_zero {f g : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivWithinAt f f' (Ici 0) 0) (hf0 : f 0 = 0) (hg : ContinuousWithinAt g (Ici 0) 0) :
    HasDerivWithinAt (fun t ↦ f t * g t) (f' * g 0) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
  have heq : slope (fun t ↦ f t * g t) 0 = fun t ↦ slope f 0 t * g t := by
    funext t; simp only [slope_def_field, hf0, zero_mul, sub_zero]; ring
  rw [heq]
  exact hf.mul (hg.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset))

/-- 12.29 (RC9.2): the positive part at a zero with right derivative a has right derivative [a]₊. -/
theorem hasDerivWithinAt_max_zero {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivWithinAt f a (Ici 0) 0)
    (hf0 : f 0 = 0) : HasDerivWithinAt (fun t ↦ max (f t) 0) (max a 0) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
  have heq : ∀ t ∈ Ici (0:ℝ) \ {0}, slope (fun t ↦ max (f t) 0) 0 t = max (slope f 0 t) 0 := by
    intro t ht
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
    simp only [slope_def_field, hf0, max_self, sub_zero]
    have := max_div_div_right htpos.le (f t) 0
    rw [zero_div] at this
    exact this.symm
  exact (hf.max tendsto_const_nhds).congr'
    (eventually_nhdsWithin_of_forall fun t ht ↦ (heq t ht).symm)

/-- 12.29 (RC9.2): a map Lipschitz on the bounded parts of S, read along two right-continuous paths
in S that start together and whose difference has right derivative 0, changes by o(t). -/
theorem lipschitzOnBalls_diff_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {S : Set E} (hf : LipschitzOnBalls f S) {a b : ℝ → E}
    (ha : ContinuousWithinAt a (Ici 0) 0) (hab0 : b 0 = a 0)
    (hd : HasDerivWithinAt (fun t ↦ b t - a t) 0 (Ici 0) 0)
    (haS : ∀ᶠ t in 𝓝[Ici 0] 0, a t ∈ S) (hbS : ∀ᶠ t in 𝓝[Ici 0] 0, b t ∈ S) :
    HasDerivWithinAt (fun t ↦ f (b t) - f (a t)) 0 (Ici 0) 0 := by
  have hb : ContinuousWithinAt b (Ici 0) 0 := by
    have h := ha.add hd.continuousWithinAt
    have : (a + fun t ↦ b t - a t) = b := funext fun t ↦ add_sub_cancel _ _
    rw [this] at h
    exact h
  obtain ⟨K, hK⟩ := hf (‖a 0‖ + 1) (by positivity)
  have hball : ∀ c : ℝ → E, ContinuousWithinAt c (Ici 0) 0 → c 0 = a 0 →
      ∀ᶠ t in 𝓝[Ici 0] 0, c t ∈ Metric.closedBall 0 (‖a 0‖ + 1) := by
    intro c hc hc0
    have := hc.tendsto.eventually (Metric.ball_mem_nhds (c 0) one_pos)
    filter_upwards [this] with t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_le_insert' (c t) (c 0)
    rw [← dist_eq_norm] at h1
    rw [hc0] at h1 ht
    exact h1.trans (by linarith [ht.le])
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd ⊢
  have hlim : Tendsto (fun t ↦ (K:ℝ) * ‖slope (fun t ↦ b t - a t) 0 t‖) (𝓝[Ici 0 \ {0}] 0)
      (𝓝 0) := by
    have := (continuous_norm.tendsto (0:E)).comp hd
    simpa using this.const_mul (K:ℝ)
  refine squeeze_zero_norm' ?_ hlim
  have hev : ∀ᶠ t in 𝓝[Ici 0 \ {0}] 0, a t ∈ S ∩ Metric.closedBall 0 (‖a 0‖ + 1) ∧
      b t ∈ S ∩ Metric.closedBall 0 (‖a 0‖ + 1) := by
    have hmono : 𝓝[Ici (0:ℝ) \ {0}] 0 ≤ 𝓝[Ici 0] 0 := nhdsWithin_mono _ sdiff_subset
    have h1 := (haS.and (hball a ha rfl)).filter_mono hmono
    have h2 := (hbS.and (hball b hb hab0)).filter_mono hmono
    filter_upwards [h1, h2] with t h1 h2 using ⟨h1, h2⟩
  filter_upwards [hev] with t ⟨hat, hbt⟩
  simp only [slope_def_module, sub_zero, hab0, sub_self, norm_smul]
  have hL := hK.dist_le_mul (b t) hbt (a t) hat
  rw [dist_eq_norm, dist_eq_norm] at hL
  calc ‖t⁻¹‖ * ‖f (b t) - f (a t)‖ ≤ ‖t⁻¹‖ * (K * ‖b t - a t‖) :=
        mul_le_mul_of_nonneg_left hL (norm_nonneg _)
    _ = K * (‖t⁻¹‖ * ‖b t - a t‖) := by ring

/-- 12.29 (RC9.2): a map Lipschitz on the bounded parts of S, read along a right-continuous path
that stays in S, is right-continuous. -/
theorem lipschitzOnBalls_continuousWithinAt {E : Type*} [NormedAddCommGroup E] {f : E → ℝ}
    {S : Set E} (hf : LipschitzOnBalls f S) {a : ℝ → E} (ha : ContinuousWithinAt a (Ici 0) 0)
    (haS : ∀ᶠ t in 𝓝[Ici 0] 0, a t ∈ S) (ha0 : a 0 ∈ S) :
    ContinuousWithinAt (fun t ↦ f (a t)) (Ici 0) 0 := by
  obtain ⟨K, hK⟩ := hf (‖a 0‖ + 1) (by positivity)
  have hin : ∀ᶠ t in 𝓝[Ici 0] 0, a t ∈ S ∩ Metric.closedBall 0 (‖a 0‖ + 1) := by
    have := ha.tendsto.eventually (Metric.ball_mem_nhds (a 0) one_pos)
    filter_upwards [this, haS] with t ht hS
    refine ⟨hS, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_le_insert' (a t) (a 0)
    rw [← dist_eq_norm] at h1
    exact h1.trans (by linarith [ht.le])
  have h0 : a 0 ∈ S ∩ Metric.closedBall 0 (‖a 0‖ + 1) :=
    ⟨ha0, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t ↦ (K:ℝ) * ‖a t - a 0‖) (𝓝[Ici 0] 0) (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 ha.tendsto).const_mul (K:ℝ)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hin] with t ht
  have := hK.dist_le_mul (a t) ht (a 0) h0
  rwa [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs] at this

/-- 12.29 (RC9.2): content j's raw input along a path s with input path u and fixed mode q. -/
def rawAlong (I : EquationInstance N n T Λ J) (u : ℝ → Fin N → ℝ) (q : Fin N → ℝ)
    (s : ℝ → MindState (Fin N) n T Λ) (t : ℝ) (j : Fin N) : ℝ :=
  rawInput (fun l ↦ I.drive (u t l) (q l) (mindValue (s t) l))
    (fun l ↦ I.residue (mindTrace (s t) l)) (mindRelation (s t)) (mindActivity (s t)) j

/-- 12.29 (RC9.2): the gain coefficient of content j's raw input, 𝒥^I_j=Σ_l𝒥_jlx_l. -/
def inputBracket (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (j : Fin N) : ℝ :=
  ∑ l, structuralBracket d u q s j l * mindActivity s l

/-- 12.29 (RC9.2): two reference continuations from one matched state with the same input path and
native mode, the second with only its gain function changed to M₂: each coordinate's right
derivative at 0 is its complete drift there. Then every raw input's difference has right derivative
ΔM·𝒥^I_j, ΔM=M₂(|δ|)−M(|δ|): the drives, residues, activities and traces move alike to first order.
-/
theorem gain_raw_input {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (M2 : (T → Fin n → ℝ) → ℝ) (s1 s2 : ℝ → MindState (Fin N) n T Λ) (u : ℝ → Fin N → ℝ)
    (q : Fin N → ℝ) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) (hu : ContinuousWithinAt u (Ici 0) 0)
    (hu0 : ∀ᶠ t in 𝓝[Ici 0] 0, 0 ≤ u t) (hstart : s2 0 = s1 0)
    (hd1 : ∀ c, HasDerivWithinAt (fun t ↦ s1 t c) (assembledDrift I.drift (u 0) q (s1 0) c)
      (Ici 0) 0)
    (hd2 : ∀ c, HasDerivWithinAt (fun t ↦ s2 t c)
      (assembledDrift (I.withRates M2 I.η).drift (u 0) q (s1 0) c) (Ici 0) 0)
    (htr1 : ∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s1 t) j)
    (htr2 : ∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s2 t) j) (j : Fin N) :
    HasDerivWithinAt (fun t ↦ rawAlong I u q s2 t j - rawAlong I u q s1 t j)
      ((M2 (fun a b ↦ |assembledResidual I.drift (u 0) (s1 0) a b|) -
        currentGain I.drift (u 0) (s1 0)) * inputBracket I.drift (u 0) q (s1 0) j) (Ici 0) 0 := by
  -- the value and trace paths move alike to first order
  have hv : ∀ k, (k = 1 ∨ k = 2) → True := fun _ _ ↦ trivial
  clear hv
  have hval1 : HasDerivWithinAt (fun t ↦ mindValue (s1 t) j)
      (fun b a ↦ assembledDrift I.drift (u 0) q (s1 0) (.inr (.inr (.inl (j, b, a))))) (Ici 0) 0 :=
    hasDerivWithinAt_pi.2 fun b ↦ hasDerivWithinAt_pi.2 fun a ↦ hd1 _
  have hval2 : HasDerivWithinAt (fun t ↦ mindValue (s2 t) j)
      (fun b a ↦ assembledDrift I.drift (u 0) q (s1 0) (.inr (.inr (.inl (j, b, a))))) (Ici 0) 0 :=
    hasDerivWithinAt_pi.2 fun b ↦ hasDerivWithinAt_pi.2 fun a ↦ hd2 _
  have htrace1 : HasDerivWithinAt (fun t ↦ mindTrace (s1 t) j)
      (fun l ↦ assembledDrift I.drift (u 0) q (s1 0) (.inr (.inr (.inr (j, l))))) (Ici 0) 0 :=
    hasDerivWithinAt_pi.2 fun l ↦ hd1 _
  have htrace2 : HasDerivWithinAt (fun t ↦ mindTrace (s2 t) j)
      (fun l ↦ assembledDrift I.drift (u 0) q (s1 0) (.inr (.inr (.inr (j, l))))) (Ici 0) 0 :=
    hasDerivWithinAt_pi.2 fun l ↦ hd2 _
  have huj : ContinuousWithinAt (fun t ↦ u t j) (Ici 0) 0 :=
    (continuous_apply j).continuousAt.comp_continuousWithinAt hu
  -- the drive part
  have hD : HasDerivWithinAt (fun t ↦ I.drive (u t j) (q j) (mindValue (s2 t) j) -
      I.drive (u t j) (q j) (mindValue (s1 t) j)) 0 (Ici 0) 0 := by
    have h := lipschitzOnBalls_diff_hasDerivWithinAt (A.regular.drive (q j) (hq j))
      (a := fun t ↦ (u t j, mindValue (s1 t) j)) (b := fun t ↦ (u t j, mindValue (s2 t) j))
      (huj.prodMk hval1.continuousWithinAt) (by simp [hstart])
      (by
        have h0 : (fun t ↦ (u t j, mindValue (s2 t) j) - (u t j, mindValue (s1 t) j)) =
            fun t ↦ ((0:ℝ), mindValue (s2 t) j - mindValue (s1 t) j) := by
          funext t; simp
        rw [h0]
        have := (hasDerivWithinAt_const (0:ℝ) (Ici (0:ℝ)) (0:ℝ)).prodMk (hval2.sub hval1)
        simp only [sub_self, Prod.mk_zero_zero] at this
        exact this)
      (hu0.mono fun t ht ↦ ht j) (hu0.mono fun t ht ↦ ht j)
    exact h
  -- the residue part
  have hR : HasDerivWithinAt (fun t ↦ I.residue (mindTrace (s2 t) j) -
      I.residue (mindTrace (s1 t) j)) 0 (Ici 0) 0 := by
    have h := lipschitzOnBalls_diff_hasDerivWithinAt A.regular.residue
      htrace1.continuousWithinAt (by simp [hstart])
      (by have := htrace2.sub htrace1; simp only [sub_self] at this; exact this)
      (htr1.mono fun t ht ↦ ht j) (htr2.mono fun t ht ↦ ht j)
    exact h
  -- the prediction part
  have hP := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun l _ ↦
    ((hd2 (.inl (j, l))).mul (hd2 (.inr (.inl l)))).sub
      ((hd1 (.inl (j, l))).mul (hd1 (.inr (.inl l)))))
  have hsum := (hD.add hR).add hP
  convert hsum using 1
  · funext t
    simp only [rawAlong, rawInput, mindRelation, mindActivity, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, Finset.sum_sub_distrib]
    ring
  · simp only [inputBracket, Finset.mul_sum, zero_add, hstart]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hx : assembledDrift (I.withRates M2 I.η).drift (u 0) q (s1 0) (.inr (.inl l)) =
        assembledDrift I.drift (u 0) q (s1 0) (.inr (.inl l)) := rfl
    have hb : structuralBracket (I.withRates M2 I.η).drift (u 0) q (s1 0) j l =
        structuralBracket I.drift (u 0) q (s1 0) j l := rfl
    have hres : assembledResidual (I.withRates M2 I.η).drift (u 0) (s1 0) =
        assembledResidual I.drift (u 0) (s1 0) := rfl
    have hg : (I.withRates M2 I.η).drift.gain = M2 := rfl
    rw [hx, relation_drift_eq, relation_drift_eq, hb]
    simp only [currentGain, hg, hres, mindActivity]
    ring

/-- 12.29 (RC9.2): along a path whose coordinates have right derivatives at 0, with the input
right-continuous and nonnegative and the traces nonnegative, content j's raw input is
right-continuous at 0. -/
theorem rawAlong_continuousWithinAt {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (s : ℝ → MindState (Fin N) n T Λ) (u : ℝ → Fin N → ℝ) (q : Fin N → ℝ)
    (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) (hu : ContinuousWithinAt u (Ici 0) 0)
    (hu0 : ∀ᶠ t in 𝓝[Ici 0] 0, 0 ≤ u t) (hs : ∀ c, ContinuousWithinAt (fun t ↦ s t c) (Ici 0) 0)
    (htr : ∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s t) j) (j : Fin N) :
    ContinuousWithinAt (fun t ↦ rawAlong I u q s t j) (Ici 0) 0 := by
  have huj : ContinuousWithinAt (fun t ↦ u t j) (Ici 0) 0 :=
    (continuous_apply j).continuousAt.comp_continuousWithinAt hu
  have hv : ContinuousWithinAt (fun t ↦ mindValue (s t) j) (Ici 0) 0 :=
    continuousWithinAt_pi.2 fun b ↦ continuousWithinAt_pi.2 fun a ↦ hs _
  have hr : ContinuousWithinAt (fun t ↦ mindTrace (s t) j) (Ici 0) 0 :=
    continuousWithinAt_pi.2 fun l ↦ hs _
  have hD := lipschitzOnBalls_continuousWithinAt (A.regular.drive (q j) (hq j))
    (a := fun t ↦ (u t j, mindValue (s t) j)) (huj.prodMk hv) (hu0.mono fun t ht ↦ ht j)
    (show 0 ≤ u 0 j from hu0.self_of_nhdsWithin self_mem_Ici j)
  have hR := lipschitzOnBalls_continuousWithinAt A.regular.residue hr (htr.mono fun t ht ↦ ht j)
    (show 0 ≤ mindTrace (s 0) j from htr.self_of_nhdsWithin self_mem_Ici j)
  have hP : ContinuousWithinAt (fun t ↦ ∑ l, mindRelation (s t) j l * mindActivity (s t) l)
      (Ici 0) 0 := by
    exact tendsto_finsetSum _ fun l _ ↦ ((hs _).mul (hs _) : ContinuousWithinAt
      (fun t ↦ mindRelation (s t) j l * mindActivity (s t) l) (Ici 0) 0)
  exact (hD.add hR).add hP

/-- 12.29 (RC9.2): the gain coefficient of the target argument,
K_i=(G_i𝒥^I_i−S_iΣ_{j≠i,𝓘_j>0}𝒥^I_j)/(S_i+G_i)², from the raw inputs 𝓘 and the gain coefficients
𝒥^I. -/
def gainK (σ : ℝ) (R JI : Fin N → ℝ) (i : Fin N) : ℝ :=
  let G := σ + ∑ j ∈ (Finset.univ.filter fun j ↦ 0 < R j).erase i, R j
  (G * JI i - R i * ∑ j ∈ (Finset.univ.filter fun j ↦ 0 < R j).erase i, JI j) / (R i + G) ^ 2

/-- 12.29 (RC9.2): the target argument Z=ψ(𝓘_i)/𝒫−g along a path. -/
def targetArg (I : EquationInstance N n T Λ J) (u : ℝ → Fin N → ℝ) (q : Fin N → ℝ)
    (s : ℝ → MindState (Fin N) n T Λ) (t : ℝ) (i : Fin N) : ℝ :=
  I.transform.ψ (rawAlong I u q s t i) /
    pool I.activity.σ (fun j ↦ I.transform.ψ (rawAlong I u q s t j)) - I.activity.g

/-- 12.29 (RC9.2): the gain's effect on the target argument. For the two continuations of
`gain_raw_input`, on unit-slope transform branches (every raw input off the kink, the target's
positive): the target arguments' difference has right derivative ΔM·K_i,
K_i=(G_i𝒥^I_i−S_iΣ_{j≠i,𝓘_j>0}𝒥^I_j)/(S_i+G_i)², S_i=𝓘_i, G_i=σ+Σ_{j≠i}[𝓘_j]₊ (`gainK`). -/
theorem gain_target_argument {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (M2 : (T → Fin n → ℝ) → ℝ) (s1 s2 : ℝ → MindState (Fin N) n T Λ) (u : ℝ → Fin N → ℝ)
    (q : Fin N → ℝ) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) (hu : ContinuousWithinAt u (Ici 0) 0)
    (hu0 : ∀ᶠ t in 𝓝[Ici 0] 0, 0 ≤ u t) (hstart : s2 0 = s1 0)
    (hd1 : ∀ c, HasDerivWithinAt (fun t ↦ s1 t c) (assembledDrift I.drift (u 0) q (s1 0) c)
      (Ici 0) 0)
    (hd2 : ∀ c, HasDerivWithinAt (fun t ↦ s2 t c)
      (assembledDrift (I.withRates M2 I.η).drift (u 0) q (s1 0) c) (Ici 0) 0)
    (htr1 : ∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s1 t) j)
    (htr2 : ∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s2 t) j)
    (hψ : ∀ z, 0 < z → I.transform.ψ z = z) (i : Fin N)
    (hne : ∀ j, rawAlong I u q s1 0 j ≠ 0) (hSi : 0 < rawAlong I u q s1 0 i) :
    HasDerivWithinAt (fun t ↦ targetArg I u q s2 t i - targetArg I u q s1 t i)
      ((M2 (fun a b ↦ |assembledResidual I.drift (u 0) (s1 0) a b|) -
        currentGain I.drift (u 0) (s1 0)) *
        gainK I.activity.σ (rawAlong I u q s1 0) (inputBracket I.drift (u 0) q (s1 0)) i)
      (Ici 0) 0 := by
  set ΔM := M2 (fun a b ↦ |assembledResidual I.drift (u 0) (s1 0) a b|) -
    currentGain I.drift (u 0) (s1 0)
  set JI := inputBracket I.drift (u 0) q (s1 0)
  set R1 := fun t j ↦ rawAlong I u q s1 t j with hR1
  set R2 := fun t j ↦ rawAlong I u q s2 t j with hR2
  set R0 := rawAlong I u q s1 0
  set σ := I.activity.σ
  have hσ : 0 < σ := I.activity.σ_pos
  have hR20 : ∀ j, R2 0 j = R0 j := fun j ↦ by simp [hR2, R0, rawAlong, hstart]
  have hc1 : ∀ j, ContinuousWithinAt (fun t ↦ R1 t j) (Ici 0) 0 := fun j ↦
    rawAlong_continuousWithinAt A s1 u q hq hu hu0 (fun c ↦ (hd1 c).continuousWithinAt) htr1 j
  have hc2 : ∀ j, ContinuousWithinAt (fun t ↦ R2 t j) (Ici 0) 0 := fun j ↦
    rawAlong_continuousWithinAt A s2 u q hq hu hu0 (fun c ↦ (hd2 c).continuousWithinAt) htr2 j
  have hΔ : ∀ j, HasDerivWithinAt (fun t ↦ R2 t j - R1 t j) (ΔM * JI j) (Ici 0) 0 := fun j ↦
    gain_raw_input A M2 s1 s2 u q hq hu hu0 hstart hd1 hd2 htr1 htr2 j
  set P := Finset.univ.filter fun j ↦ 0 < R0 j with hPdef
  have hiP : i ∈ P := by simp [hPdef, hSi]
  -- the signs persist near 0
  have hev : ∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, (0 < R0 j → 0 < R1 t j ∧ 0 < R2 t j) ∧
      (R0 j < 0 → R1 t j < 0 ∧ R2 t j < 0) := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    rcases lt_or_gt_of_ne (hne j) with hneg | hpos
    · have h1 := (hc1 j).eventually (Iio_mem_nhds hneg)
      have h20 : (fun t ↦ R2 t j) 0 < 0 := by change R2 0 j < 0; rw [hR20]; exact hneg
      have h2 := (hc2 j).eventually (Iio_mem_nhds h20)
      filter_upwards [h1, h2] with t h1 h2
      exact ⟨fun h ↦ absurd h (not_lt.2 hneg.le), fun _ ↦ ⟨h1, h2⟩⟩
    · have h1 := (hc1 j).eventually (Ioi_mem_nhds hpos)
      have h20 : 0 < (fun t ↦ R2 t j) 0 := by change 0 < R2 0 j; rw [hR20]; exact hpos
      have h2 := (hc2 j).eventually (Ioi_mem_nhds h20)
      filter_upwards [h1, h2] with t h1 h2
      exact ⟨fun _ ↦ ⟨h1, h2⟩, fun h ↦ absurd h (not_lt.2 hpos.le)⟩
  -- on that event the transform reads the positive branch
  have hψR : ∀ (R : Fin N → ℝ), (∀ j, (0 < R0 j → 0 < R j) ∧ (R0 j < 0 → R j < 0)) →
      ∀ j, I.transform.ψ (R j) = if j ∈ P then R j else 0 := by
    intro R hR j
    by_cases hj : j ∈ P
    · simp only [hj, ↓reduceIte]; exact hψ _ ((hR j).1 (by simpa [hPdef] using hj))
    · simp only [hj, ↓reduceIte]
      have : R0 j < 0 := lt_of_le_of_ne (by simpa [hPdef] using hj) (hne j)
      exact I.transform.zero_of_nonpos _ ((hR j).2 this).le
  set D1 := fun t ↦ σ + ∑ j ∈ P, R1 t j
  set D2 := fun t ↦ σ + ∑ j ∈ P, R2 t j
  have hD10 : D1 0 = σ + ∑ j ∈ P, R0 j := rfl
  have hD20 : D2 0 = σ + ∑ j ∈ P, R0 j := by simp only [D2, hR20]
  have hD0pos : 0 < σ + ∑ j ∈ P, R0 j := by
    have : 0 ≤ ∑ j ∈ P, R0 j :=
      Finset.sum_nonneg fun j hj ↦ (by simpa [hPdef] using hj : 0 < R0 j).le
    linarith
  have hcD1 : ContinuousWithinAt D1 (Ici 0) 0 :=
    continuousWithinAt_const.add (tendsto_finsetSum _ fun j _ ↦ hc1 j)
  have hcD2 : ContinuousWithinAt D2 (Ici 0) 0 :=
    continuousWithinAt_const.add (tendsto_finsetSum _ fun j _ ↦ hc2 j)
  -- the numerator N=ΔR_iD₁−R₁ᵢΔD
  set Nf := fun t ↦ (R2 t i - R1 t i) * D1 t - R1 t i * (D2 t - D1 t)
  have hΔD : HasDerivWithinAt (fun t ↦ D2 t - D1 t) (∑ j ∈ P, ΔM * JI j) (Ici 0) 0 := by
    have := HasDerivWithinAt.fun_sum (u := P) (fun j _ ↦ hΔ j)
    convert this using 1
    funext t; simp only [D1, D2, Finset.sum_sub_distrib]; ring
  have hN : HasDerivWithinAt Nf (ΔM * JI i * D1 0 - (∑ j ∈ P, ΔM * JI j) * R1 0 i) (Ici 0) 0 := by
    have h1 := hasDerivWithinAt_mul_of_zero (hΔ i)
      (by rw [hR20]; exact sub_self _) hcD1
    have h2 := hasDerivWithinAt_mul_of_zero hΔD
      (by rw [hD10, hD20]; exact sub_self _) (hc1 i)
    convert h1.sub h2 using 1
    funext t; simp only [Nf, Pi.sub_apply]; ring
  have hN0 : Nf 0 = 0 := by
    change (R2 0 i - R1 0 i) * D1 0 - R1 0 i * (D2 0 - D1 0) = 0
    rw [hR20, hD10, hD20]
    change (R0 i - R0 i) * _ - _ * (_ - _) = 0
    ring
  have hinv : ContinuousWithinAt (fun t ↦ (D1 t * D2 t)⁻¹) (Ici 0) 0 :=
    (hcD1.mul hcD2).inv₀ (by change D1 0 * D2 0 ≠ 0; rw [hD10, hD20]; positivity)
  have hmain := hasDerivWithinAt_mul_of_zero hN hN0 hinv
  -- the target arguments' difference equals N/(D₁D₂) near 0
  refine (hmain.congr_of_eventuallyEq ?_ ?_).congr_deriv ?_
  · filter_upwards [hev] with t ht
    have h1 := hψR (R1 t) (fun j ↦ ⟨fun h ↦ ((ht j).1 h).1, fun h ↦ ((ht j).2 h).1⟩)
    have h2 := hψR (R2 t) (fun j ↦ ⟨fun h ↦ ((ht j).1 h).2, fun h ↦ ((ht j).2 h).2⟩)
    have hpool : ∀ (R : Fin N → ℝ), (∀ j, I.transform.ψ (R j) = if j ∈ P then R j else 0) →
        pool σ (fun j ↦ I.transform.ψ (R j)) = σ + ∑ j ∈ P, R j := by
      intro R hR
      simp only [pool, hR, Finset.sum_ite_mem, Finset.univ_inter]
    have hpos : ∀ (R : Fin N → ℝ), (∀ j ∈ P, 0 < R j) → 0 < σ + ∑ j ∈ P, R j := by
      intro R hR
      have := Finset.sum_nonneg fun j hj ↦ (hR j hj).le
      linarith
    have hp1 : 0 < D1 t := hpos _ fun j hj ↦ ((ht j).1 (by simpa [hPdef] using hj)).1
    have hp2 : 0 < D2 t := hpos _ fun j hj ↦ ((ht j).1 (by simpa [hPdef] using hj)).2
    simp only [targetArg]
    change I.transform.ψ (R2 t i) / pool σ (fun j ↦ I.transform.ψ (R2 t j)) - I.activity.g -
      (I.transform.ψ (R1 t i) / pool σ (fun j ↦ I.transform.ψ (R1 t j)) - I.activity.g) = _
    rw [hpool _ h2, hpool _ h1, h1 i, h2 i]
    simp only [hiP, ↓reduceIte]
    rw [show σ + ∑ j ∈ P, R2 t j = D2 t from rfl, show σ + ∑ j ∈ P, R1 t j = D1 t from rfl]
    simp only [Nf]
    field_simp
    ring
  · simp only [targetArg, hN0, zero_mul]
    have : ∀ j, rawAlong I u q s2 0 j = rawAlong I u q s1 0 j := hR20
    simp only [this, sub_self]
  · simp only [gainK, hD10, hD20]
    rw [← hPdef]
    have hne0 := hD0pos.ne'
    rw [← Finset.add_sum_erase _ _ hiP] at hne0
    rw [← Finset.add_sum_erase _ _ hiP, ← Finset.add_sum_erase P _ hiP]
    have : R1 0 i = R0 i := rfl
    rw [this, ← Finset.mul_sum]
    set SR := ∑ x ∈ P.erase i, R0 x
    set SJ := ∑ x ∈ P.erase i, JI x
    rw [show R0 i + (σ + SR) = σ + (R0 i + SR) by ring]
    field_simp
    ring

/-- 12.29 (RC9.2): the target argument along a path is right-continuous. -/
theorem targetArg_continuousWithinAt {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (s : ℝ → MindState (Fin N) n T Λ) (u : ℝ → Fin N → ℝ) (q : Fin N → ℝ)
    (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) (hu : ContinuousWithinAt u (Ici 0) 0)
    (hu0 : ∀ᶠ t in 𝓝[Ici 0] 0, 0 ≤ u t) (hs : ∀ c, ContinuousWithinAt (fun t ↦ s t c) (Ici 0) 0)
    (htr : ∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s t) j) (i : Fin N) :
    ContinuousWithinAt (fun t ↦ targetArg I u q s t i) (Ici 0) 0 := by
  have hψ : Continuous I.transform.ψ := A.regular.transform.continuous
  have hJ : ∀ j, ContinuousWithinAt (fun t ↦ I.transform.ψ (rawAlong I u q s t j)) (Ici 0) 0 :=
    fun j ↦ hψ.continuousAt.comp_continuousWithinAt
      (rawAlong_continuousWithinAt A s u q hq hu hu0 hs htr j)
  have hpool : ContinuousWithinAt (fun t ↦ pool I.activity.σ
      (fun j ↦ I.transform.ψ (rawAlong I u q s t j))) (Ici 0) 0 :=
    continuousWithinAt_const.add (tendsto_finsetSum _ fun j _ ↦ hJ j)
  exact ((hJ i).div hpool (pool_pos _ _ I.activity.σ_pos fun j ↦ I.transform.nonneg _).ne').sub
    continuousWithinAt_const

/-- 12.29 (RC9.2): the gain's effect on the targets 𝒯_k=[Z_k]₊ of the two continuations of
`gain_target_argument`: with Z the common target argument at the matched state, the targets'
difference has right derivative ΔM·K_i when Z>0 and 0 when Z<0 (both targets stay zero); at the
boundary Z=0, if the first continuation's argument has right derivative ż, the difference has right
derivative [ż+ΔM·K_i]₊−[ż]₊, which is generally not [ΔM·K_i]₊. -/
theorem gain_target {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (M2 : (T → Fin n → ℝ) → ℝ) (s1 s2 : ℝ → MindState (Fin N) n T Λ) (u : ℝ → Fin N → ℝ)
    (q : Fin N → ℝ) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) (hu : ContinuousWithinAt u (Ici 0) 0)
    (hu0 : ∀ᶠ t in 𝓝[Ici 0] 0, 0 ≤ u t) (hstart : s2 0 = s1 0)
    (hd1 : ∀ c, HasDerivWithinAt (fun t ↦ s1 t c) (assembledDrift I.drift (u 0) q (s1 0) c)
      (Ici 0) 0)
    (hd2 : ∀ c, HasDerivWithinAt (fun t ↦ s2 t c)
      (assembledDrift (I.withRates M2 I.η).drift (u 0) q (s1 0) c) (Ici 0) 0)
    (htr1 : ∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s1 t) j)
    (htr2 : ∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s2 t) j)
    (hψ : ∀ z, 0 < z → I.transform.ψ z = z) (i : Fin N)
    (hne : ∀ j, rawAlong I u q s1 0 j ≠ 0) (hSi : 0 < rawAlong I u q s1 0 i) :
    let ΔMK := (M2 (fun a b ↦ |assembledResidual I.drift (u 0) (s1 0) a b|) -
        currentGain I.drift (u 0) (s1 0)) *
        gainK I.activity.σ (rawAlong I u q s1 0) (inputBracket I.drift (u 0) q (s1 0)) i
    let Z := targetArg I u q s1 0 i
    (0 < Z → HasDerivWithinAt (fun t ↦ max (targetArg I u q s2 t i) 0 -
      max (targetArg I u q s1 t i) 0) ΔMK (Ici 0) 0) ∧
    (Z < 0 → HasDerivWithinAt (fun t ↦ max (targetArg I u q s2 t i) 0 -
      max (targetArg I u q s1 t i) 0) 0 (Ici 0) 0) ∧
    (Z = 0 → ∀ ż, HasDerivWithinAt (fun t ↦ targetArg I u q s1 t i) ż (Ici 0) 0 →
      HasDerivWithinAt (fun t ↦ max (targetArg I u q s2 t i) 0 -
        max (targetArg I u q s1 t i) 0) (max (ż + ΔMK) 0 - max ż 0) (Ici 0) 0) := by
  intro ΔMK Z
  have hΔZ := gain_target_argument A M2 s1 s2 u q hq hu hu0 hstart hd1 hd2 htr1 htr2 hψ i hne hSi
  have hc1 := targetArg_continuousWithinAt A s1 u q hq hu hu0 (fun c ↦ (hd1 c).continuousWithinAt)
    htr1 i
  have hc2 := targetArg_continuousWithinAt A s2 u q hq hu hu0 (fun c ↦ (hd2 c).continuousWithinAt)
    htr2 i
  have hZ20 : targetArg I u q s2 0 i = Z := by simp [Z, targetArg, rawAlong, hstart]
  refine ⟨fun hZ ↦ ?_, fun hZ ↦ ?_, fun hZ ż hż ↦ ?_⟩
  · have h1 := hc1.eventually (Ioi_mem_nhds hZ)
    have h2 := hc2.eventually (Ioi_mem_nhds
      (show 0 < (fun t ↦ targetArg I u q s2 t i) 0 by
        change 0 < targetArg I u q s2 0 i; rw [hZ20]; exact hZ))
    refine hΔZ.congr_of_eventuallyEq ?_ (by simp [hZ20, Z, max_eq_left hZ.le])
    filter_upwards [h1, h2] with t h1 h2
    rw [max_eq_left (le_of_lt h1), max_eq_left (le_of_lt h2)]
  · have h1 := hc1.eventually (Iio_mem_nhds hZ)
    have h2 := hc2.eventually (Iio_mem_nhds
      (show (fun t ↦ targetArg I u q s2 t i) 0 < 0 by
        change targetArg I u q s2 0 i < 0; rw [hZ20]; exact hZ))
    refine (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:ℝ)).congr_of_eventuallyEq ?_
      (by simp [hZ20, Z, max_eq_right hZ.le])
    filter_upwards [h1, h2] with t h1 h2
    rw [max_eq_right (le_of_lt h1), max_eq_right (le_of_lt h2), sub_self]
  · have h2 : HasDerivWithinAt (fun t ↦ targetArg I u q s2 t i) (ż + ΔMK) (Ici 0) 0 := by
      have := hż.add hΔZ
      convert this using 1
      funext t; simp only [Pi.add_apply]; ring
    exact (hasDerivWithinAt_max_zero h2 (by rw [hZ20]; exact hZ)).sub
      (hasDerivWithinAt_max_zero hż hZ)

/-- 12.29 (RC9.2), the examples' numbers: II's bracket at current activities x, presences 𝒞, drives
e and relations W, (1−β)𝒞_l(e_j−Σ_mW_jmx_m)+βx_j(𝒞_l−W_jl). -/
def bracketAt (β : ℝ) (x C e : Fin N → ℝ) (W : Fin N → Fin N → ℝ) (j l : Fin N) : ℝ :=
  (1 - β) * C l * (e j - ∑ m, W j m * x m) + β * x j * (C l - W j l)

/-- 12.29 (RC9.2): the first example: σ=1, β=1/2, activities and presences (1/4,0,1/2), drives
(2,0,3), the target the middle content with only its link from the first, 4; raw inputs (2,1,3):
its target argument is 1/7−1/10=3/70>0 and its gain coefficient −235/6272<0; at g=1/5 the argument
is −2/35<0. -/
theorem gain_example_negative :
    let x : Fin 3 → ℝ := ![1/4, 0, 1/2]
    let e : Fin 3 → ℝ := ![2, 0, 3]
    let W : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a = 1 ∧ b = 0 then 4 else 0
    let R : Fin 3 → ℝ := fun j ↦ e j + ∑ l, W j l * x l
    let JI : Fin 3 → ℝ := fun j ↦ ∑ l, bracketAt (1/2) x x e W j l * x l
    R = ![2, 1, 3] ∧ R 1 / (1 + ∑ j, R j) - 1/10 = 3/70 ∧
      gainK 1 R JI 1 = -235/6272 ∧ R 1 / (1 + ∑ j, R j) - 1/5 = -2/35 := by
  intro x e W R JI
  have hR : R = ![2, 1, 3] := by
    funext j; fin_cases j <;> simp [R, x, e, W, Fin.sum_univ_three]
  have hP : (Finset.univ.filter fun j ↦ 0 < R j) = Finset.univ := by
    rw [hR]; ext j; fin_cases j <;> simp
  have he : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  refine ⟨hR, ?_, ?_, ?_⟩
  · rw [hR]; simp [Fin.sum_univ_three]; norm_num
  · simp only [gainK, hP, he]
    rw [hR]
    simp [JI, bracketAt, x, e, W, Fin.sum_univ_three]
    norm_num
  · rw [hR]; simp [Fin.sum_univ_three]; norm_num

/-- 12.29 (RC9.2): the second example: zero rows, activities and presences (1/4,1/10,1/2), drives
(2,2,3), σ=1, β=1/2, g=1/10: the target argument is 3/20>0 and the gain coefficient
1419/512000>0, so the gain's local effect on target activity takes either sign. -/
theorem gain_example_positive :
    let x : Fin 3 → ℝ := ![1/4, 1/10, 1/2]
    let e : Fin 3 → ℝ := ![2, 2, 3]
    let W : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
    let R : Fin 3 → ℝ := fun j ↦ e j + ∑ l, W j l * x l
    let JI : Fin 3 → ℝ := fun j ↦ ∑ l, bracketAt (1/2) x x e W j l * x l
    R = ![2, 2, 3] ∧ R 1 / (1 + ∑ j, R j) - 1/10 = 3/20 ∧ gainK 1 R JI 1 = 1419/512000 := by
  intro x e W R JI
  have hR : R = ![2, 2, 3] := by
    funext j; fin_cases j <;> simp [R, e, W]
  have hP : (Finset.univ.filter fun j ↦ 0 < R j) = Finset.univ := by
    rw [hR]; ext j; fin_cases j <;> simp
  have he : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  refine ⟨hR, ?_, ?_⟩
  · rw [hR]; simp [Fin.sum_univ_three]; norm_num
  · simp only [gainK, hP, he]
    rw [hR]
    simp [JI, bracketAt, x, e, W, Fin.sum_univ_three]
    norm_num

omit [Fintype T] [Fintype J] in
/-- 12.29 (RC9.1): changing only the gain function changes each relation's write by ΔM·𝒥_ij at the
same bracket and leaves every activity, value and trace drift. -/
theorem gain_write_change (I : EquationInstance N n T Λ J) (M2 : (T → Fin n → ℝ) → ℝ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    (∀ i j, assembledDrift (I.withRates M2 I.η).drift u q s (.inl (i, j)) -
        assembledDrift I.drift u q s (.inl (i, j)) =
      (M2 (fun a b ↦ |assembledResidual I.drift u s a b|) - currentGain I.drift u s) *
        structuralBracket I.drift u q s i j) ∧
    (∀ k : Fin N ⊕ ((Fin N × Fin n × T) ⊕ (Fin N × Λ)),
      assembledDrift (I.withRates M2 I.η).drift u q s (.inr k) =
        assembledDrift I.drift u q s (.inr k)) := by
  refine ⟨fun i j ↦ ?_, fun k ↦ rfl⟩
  rw [relation_drift_eq, relation_drift_eq]
  have hb : structuralBracket (I.withRates M2 I.η).drift u q s i j =
      structuralBracket I.drift u q s i j := rfl
  rw [hb]
  simp only [currentGain]
  have hg : (I.withRates M2 I.η).drift.gain = M2 := rfl
  have hres : assembledResidual (I.withRates M2 I.η).drift u s =
    assembledResidual I.drift u s := rfl
  rw [hg, hres]
  ring

end
end MindFormal
