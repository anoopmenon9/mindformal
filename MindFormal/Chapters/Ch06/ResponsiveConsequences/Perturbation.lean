import MindFormal.Chapters.Ch11.ReachablePassage.Event
import MindFormal.Run.ResponsivePerturbation.NativePrefix
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators

/-- SR13's finite coefficient recursion is evaluated before a new event:
the prospective act and its reply are not included among the earlier errors. -/
def timeCoefficient (A Γ : ℝ) (event : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (1+event j*(1+A*Γ))*timeCoefficient A Γ event j+event j*A

/-- The causal-prefix induction closes without a circular small-gain premise.
`step` is the protected-event root/release estimate, charged only for the
already completed prefix; the final drift bill includes its last event. -/
theorem causal_recursion (A Γ z : ℝ) (event time : ℕ → ℝ)
    (hA : 0 ≤ A) (hΓ : 0 ≤ Γ)
    (he : ∀ j, 0 ≤ event j) (initial : time 0 = 0)
    (step : ∀ j, time (j+1) ≤ time j+event j*(time j+A*(z+Γ*time j))) :
    (∀ j, 0 ≤ timeCoefficient A Γ event j) ∧
    (∀ j, time j ≤ timeCoefficient A Γ event j*z) ∧
    (∀ j, A*(z+Γ*time j) ≤ A*(1+Γ*timeCoefficient A Γ event j)*z) := by
  have hp : ∀ j, 0 ≤ timeCoefficient A Γ event j := by
    intro j
    induction j with
    | zero => simp [timeCoefficient]
    | succ j ih =>
      have hj := he j
      simp only [timeCoefficient]
      positivity
  have hb : ∀ j, time j ≤ timeCoefficient A Γ event j*z := by
    intro j
    induction j with
    | zero => simp [initial,timeCoefficient]
    | succ j ih =>
      have hj := he j
      have hc : 0 ≤ 1+event j*(1+A*Γ) := by positivity
      calc
        time (j+1) ≤ (1+event j*(1+A*Γ))*time j+event j*A*z := by
          nlinarith [step j]
        _ ≤ (1+event j*(1+A*Γ))*(timeCoefficient A Γ event j*z)+event j*A*z :=
          add_le_add (mul_le_mul_of_nonneg_left ih hc) le_rfl
        _ = timeCoefficient A Γ event (j+1)*z := by simp only [timeCoefficient]; ring
  refine ⟨hp,hb,fun j ↦ ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hb j) (mul_nonneg hA hΓ)]

/-- Nonnegative event costs make the source's finite clock coefficient
monotone. A primitive refractory cap therefore bounds every terminal index. -/
theorem timeCoefficient_mono {A Γ : ℝ} {event : ℕ → ℝ}
    (hA : 0 ≤ A) (hΓ : 0 ≤ Γ) (he : ∀ j, 0 ≤ event j) :
    Monotone (timeCoefficient A Γ event) := by
  have hn : ∀ j, 0 ≤ timeCoefficient A Γ event j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hj := he j
      change 0 ≤ (1+event j*(1+A*Γ))*timeCoefficient A Γ event j+event j*A
      positivity
  apply monotone_nat_of_le_succ
  intro j
  have hj := he j
  change timeCoefficient A Γ event j ≤
    (1+event j*(1+A*Γ))*timeCoefficient A Γ event j+event j*A
  have hcoef : 0 ≤ event j*(1+A*Γ) := mul_nonneg hj (by
    nlinarith [mul_nonneg hA hΓ])
  nlinarith [mul_nonneg hcoef (hn j),mul_nonneg hj hA]

/-- A positive fixed martingale allowance has exponentially vanishing cost
as the loading shrinks, on a fixed strictly positive horizon. -/
theorem innovation_limit {H b G : ℝ} (hH : 0 < H) (hb : 0 < b) (hG : G ≠ 0) :
    Tendsto (fun χ : ℝ ↦ 2*Real.exp (-(b^2/(2*(χ*G)^2*H))))
      (𝓝[>] 0) (𝓝 0) := by
  have hC : 0 < b^2/(2*G^2*H) := by positivity
  have hi : Tendsto (fun χ : ℝ ↦ (b^2/(2*G^2*H))*(χ⁻¹)^2)
      (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hC
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hi)
  have hh := he.const_mul 2
  convert hh using 1
  · ext χ
    congr 2
    simp only [Function.comp_apply,mul_pow,div_eq_mul_inv,inv_pow,mul_inv_rev]
    ring
  · norm_num

/-- SR10/SR13's complete own-noise union price tends to zero. Trace rows
remain exactly zero and are omitted; every nontrace loading is retained. -/
theorem complete_failure_limit {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {H b : ℝ} (hH : 0 < H) (hb : 0 < b)
    (G : CoordinateIndex (Fin N) n T Λ → ℝ) :
    Tendsto (fun χ : ℝ ↦ Page.completeFailure H b (fun c ↦ χ*G c))
      (𝓝[>] 0) (𝓝 0) := by
  classical
  let S := Finset.univ.filter (fun c ↦ Page.completeLoading G c ≠ 0)
  have term : ∀ c ∈ S, Tendsto
      (fun χ : ℝ ↦ 2*Real.exp (-(b^2/(2*(χ*Page.completeLoading G c)^2*H))))
      (𝓝[>] 0) (𝓝 0) := fun c hc ↦
    innovation_limit hH hb (Finset.mem_filter.mp hc).2
  have hs := tendsto_finsetSum S term
  have hmin := (tendsto_const_nhds (x := (1 : ℝ))).min hs
  have heq : (fun χ : ℝ ↦ Page.completeFailure H b (fun c ↦ χ*G c)) =ᶠ[𝓝[>] 0]
      (fun χ ↦ min 1 (∑ c ∈ S,2*Real.exp (-(b^2/(2*(χ*Page.completeLoading G c)^2*H))))) := by
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    have hχp : 0 < χ := hχ
    have hc (c : CoordinateIndex (Fin N) n T Λ) :
        Page.completeLoading (fun c ↦ χ*G c) c = χ*Page.completeLoading G c := by
      rcases c with ij | (i | (iv | il)) <;> simp [Page.completeLoading]
    have hf : Finset.univ.filter (fun c ↦ Page.completeLoading (fun c ↦ χ*G c) c ≠ 0) = S := by
      ext c
      simp [S,hc,hχp.ne']
    unfold Page.completeFailure
    rw [hf]
    simp_rw [hc]
  have hlim : Tendsto (fun χ : ℝ ↦ min 1
      (∑ c ∈ S,2*Real.exp (-(b^2/(2*(χ*Page.completeLoading G c)^2*H)))))
      (𝓝[>] 0) (𝓝 0) := by simpa using hmin
  exact hlim.congr' heq.symm

end
end MindFormal.ResponsiveConsequences
