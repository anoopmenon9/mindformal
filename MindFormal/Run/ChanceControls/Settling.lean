import MindFormal.Run.ContractCompletion.ReflectedError
set_option linter.style.header false

/-! A finite settling estimate on the original reflected activity. The
target and pulse history remain those of the physical continuation. -/
namespace MindFormal.ChanceControls
noncomputable section
open Set
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem weighted_error (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t c A δ b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (initial : |mindActivity (R.state a) i - c| ≤ A)
    (target : ∀ s ∈ Ioc a t, |R.target i s - c| ≤ δ)
    (innovation : ∀ s ∈ Icc a t,
      |R.driver s.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (R.state t) i - c| ≤
      Real.exp (-R.data.activity.ν * (t-a)) * A +
        (1-Real.exp (-R.data.activity.ν * (t-a))) * δ + 4*b := by
  have enc := R.activity_from_bounds i ha hat (lo := max (c-δ) 0) (hi := c+δ)
    (le_max_right _ _) (by linarith) (max_le (by linarith) (by linarith)) hb
    (fun s hs ↦ ⟨max_le (by linarith [(abs_le.mp (target s hs)).1])
      (R.target_bounds i s).1, by linarith [(abs_le.mp (target s hs)).2]⟩) innovation
  have he0 := (Real.exp_pos (-R.data.activity.ν * (t-a))).le
  have he1 : Real.exp (-R.data.activity.ν * (t-a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [R.data.activity.ν_pos])
  have hi := abs_le.mp initial
  have hl : c-δ ≤ max (c-δ) 0 := le_max_left _ _
  dsimp only [referenceActivity] at enc
  apply abs_le.mpr
  constructor <;> nlinarith [enc.1, enc.2,
    mul_nonneg (show 0 ≤ 1-Real.exp (-R.data.activity.ν*(t-a)) by linarith)
      (show 0 ≤ max (c-δ) 0-(c-δ) by linarith)]

/-- A contractive target gives a uniform bound without postulating a
solution corridor. Compactness is applied only to this actual continuous path. -/
theorem contracting_enclosure (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t c A δ b k : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (hk1 : k < 1)
    (initial : |mindActivity (R.state a) i - c| ≤ A)
    (target : ∀ s ∈ Ioc a t,
      |R.target i s - c| ≤ k * |mindActivity (R.state s) i - c| + δ)
    (innovation : ∀ s ∈ Icc a t,
      |R.driver s.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc a t, |mindActivity (R.state s) i-c| ≤ (A+δ+4*b)/(1-k) := by
  let f : ℝ → ℝ := fun s ↦ |mindActivity (R.state s) i-c|
  have hf : Continuous f := by
    exact (((continuous_apply (.inr (.inl i))).comp R.state.continuous).sub
      continuous_const).abs
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hat) hf.continuousOn
  have hfu : 0 ≤ f u := abs_nonneg _
  have herr := ContractCompletion.reflected_error R i ha hu.1 hc hA
    (add_nonneg (mul_nonneg hk hfu) hδ) hb initial
    (fun s hs ↦ (target s ⟨hs.1, hs.2.trans hu.2⟩).trans
      (by
        have hm := mul_le_mul_of_nonneg_left
          (hmax ⟨hs.1.le, hs.2.trans hu.2⟩) hk
        dsimp only [f] at hm ⊢
        linarith))
    (fun s hs ↦ innovation s ⟨hs.1, hs.2.trans hu.2⟩)
  have heq : referenceActivity R.data.activity.ν c c (u-a) = c := by
    simp [referenceActivity]
  rw [heq] at herr
  have huB : f u ≤ (A+δ+4*b)/(1-k) := by
    apply (le_div_iff₀ (sub_pos.mpr hk1)).mpr
    change |mindActivity (R.state u) i-c| * (1-k) ≤ _
    dsimp only [f] at herr
    nlinarith
  intro s hs
  exact (hmax hs).trans huB

theorem exp_ten : Real.exp (-10 : ℝ) ≤ 1/10 := by
  have h := Real.add_one_le_exp (10 : ℝ)
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10)
    (by linarith : (10 : ℝ) ≤ Real.exp 10)

/-- A ten-unit block halves its entering error, with a finite paid
innovation/target bill. The same state is used at both endpoints. -/
theorem settling_block (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    (hν : R.data.activity.ν = 1) {a c A δ b : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (initial : |mindActivity (R.state a) i - c| ≤ A)
    (target : ∀ s ∈ Ioc a (a + 10),
      |R.target i s - c| ≤ (1 / 10) * |mindActivity (R.state s) i - c| + δ)
    (innovation : ∀ s ∈ Icc a (a + 10),
      |R.driver s.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (R.state (a+10)) i-c| ≤ A/2+2*(δ+4*b) := by
  let B := (A+δ+4*b)/(1-(1/10 : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hen := contracting_enclosure R i ha (by linarith) hc hA hδ hb
    (by norm_num : (0 : ℝ) ≤ 1/10) (by norm_num : (1/10 : ℝ) < 1)
    initial target innovation
  have hw := weighted_error R i ha (by linarith : a ≤ a+10) hc
    (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/10) hB) hδ) hb initial
    (fun s hs ↦ (target s hs).trans (by
      have h := hen s ⟨hs.1.le, hs.2⟩
      change |mindActivity (R.state s) i-c| ≤ B at h
      linarith)) innovation
  rw [hν] at hw
  norm_num only [add_sub_cancel_left, one_mul] at hw
  have he0 := (Real.exp_pos (-10 : ℝ)).le
  have he := exp_ten
  have hδ' : 0 ≤ (1/10)*B+δ := by positivity
  have hprod : (1-Real.exp (-10 : ℝ))*((1/10)*B+δ) ≤ (1/10)*B+δ := by
    nlinarith
  have hprodA := mul_le_mul_of_nonneg_right he hA
  dsimp only [B] at hw hprod hprodA
  norm_num only at hw hprod
  nlinarith

/-- Forty blocks, or any other finite count, are actual continuation.
This bound can be used after every trial without resetting any coordinate. -/
theorem finite_settling (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    (hν : R.data.activity.ν = 1) (n : ℕ) {a c A δ b : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (initial : |mindActivity (R.state a) i - c| ≤ A)
    (target : ∀ s ∈ Ioc a (a + 10 * n),
      |R.target i s - c| ≤ (1 / 10) * |mindActivity (R.state s) i - c| + δ)
    (innovation : ∀ u ∈ Icc a (a + 10 * n), ∀ s ∈ Icc u (a + 10 * n),
      |R.driver s.toNNReal (.inr (.inl i)) - R.driver u.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (R.state (a+10*n)) i-c| ≤ (1/2 : ℝ)^n*A+4*(δ+4*b) := by
  have hh (j : ℕ) (hj : j ≤ n) :
      |mindActivity (R.state (a+10*j)) i-c| ≤ (1/2 : ℝ)^j*A+4*(δ+4*b) := by
    induction j with
    | zero =>
      norm_num only [Nat.cast_zero, mul_zero, add_zero, pow_zero, one_mul]
      linarith
    | succ j ih =>
      have hjn : j ≤ n := Nat.le_trans (Nat.le_succ j) hj
      have hjr : (j : ℝ)+1 ≤ n := by exact_mod_cast hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have hi := ih hjn
      have hc' := settling_block R i hν (a := a+10*j)
        (by positivity) hc (by positivity) hδ hb hi
        (fun s hs ↦ target s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (fun s hs ↦ innovation (a+10*j) ⟨by linarith, by linarith⟩
          s ⟨hs.1, by linarith [hs.2]⟩)
      have heq : a+10*(j+1 : ℕ) = (a+10*j)+10 := by push_cast; ring
      rw [heq]
      calc
        _ ≤ ((1/2 : ℝ)^j*A+4*(δ+4*b))/2+2*(δ+4*b) := hc'
        _ = (1/2 : ℝ)^(j+1)*A+4*(δ+4*b) := by rw [pow_succ]; ring
  exact hh n le_rfl

end
end MindFormal.ChanceControls
