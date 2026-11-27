import MindFormal.Run.A695GamesRoles.PreparedPath
import MindFormal.Tools.A695GamesRoles.RetainedFilter
import MindFormal.Tools.A695GamesRoles.RetainedWriter
import MindFormal.Tools.Corridor

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory CountableContinuationRepair RetainedEligibility
open scoped BigOperators

def retainedError (G : SharpPath 7 2 Unit Unit) (epsilon : ℝ)
    (kappa : ℝ → Fin 2 → ℝ) (t : ℝ) : Fin 7×Fin 2 → ℝ := fun ib ↦
  mindValue (G.state t) ib.1 ib.2 ()-filtered epsilon kappa t ib.1 ib.2

theorem retainedError_continuous (G : SharpPath 7 2 Unit Unit) (epsilon : ℝ)
    (kappa : ℝ → Fin 2 → ℝ)
    (hi : ∀ b a t, IntervalIntegrable (fun s ↦ kappa s b) volume a t) :
    Continuous (retainedError G epsilon kappa) := by
  apply continuous_pi
  rintro ⟨i,b⟩
  exact ((continuous_apply (.inr (.inr (.inl (i, b, ()))))).comp G.state.continuous).sub
    ((continuous_apply b).comp ((continuous_apply i).comp (filtered_continuous epsilon kappa hi)))

/-- A native all-entry III comparison against a filter of the actual
receipts. The positive D4 displacement and original value innovation are
paid over the whole finite run. No reply label or successful history is
supplied. Both positive, unequal kind rates remain in the writer. -/
theorem retained_value_comparison (G : SharpPath 7 2 Unit Unit)
    {epsilon gamma H d noise : ℝ} (he : 0 < epsilon) (hH : 0 ≤ H)
    (hg : gamma ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) (hn : 0 ≤ noise)
    (kappa : ℝ → Fin 2 → ℝ)
    (hi : ∀ b a t, IntervalIntegrable (fun s ↦ kappa s b) volume a t)
    (hk : ∀ t ∈ Icc 0 H, ∀ b, kappa t b ∈ Icc (0 : ℝ) 28)
    (hstart : ∀ i b, mindValue (G.state 0) i b () = retainedValue 3 i b)
    (hx : ∀ t ∈ Icc 0 H, ∀ i, mindActivity (G.state t) i ∈ Icc (0 : ℝ) 2)
    (hr : ∀ t ∈ Icc 0 H, ∀ i, mindTrace (G.state t) i () ∈ Icc (0 : ℝ) 2)
    (htrace : ∀ t ∈ Icc 0 H, ∀ i, |mindTrace (G.state t) i () - eligibility i| ≤ d)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ i b,
      |G.driver t.toNNReal (.inr (.inr (.inl (i, b, ()))))| ≤ noise)
    (hwriter : ∀ t ∈ Icc 0 H, ∀ i b,
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
        (.inr (.inr (.inl (i, b, ())))) =
      movingWrite (if b = 0 then 36 * epsilon else 72 * epsilon) (kappa t b) gamma
        (mindActivity (G.state t)) (fun j ↦ mindTrace (G.state t) j ())
        (fun j ↦ mindValue (G.state t) j b ()) i) :
    ∀ t ∈ Icc 0 H, ∀ i b,
      |mindValue (G.state t) i b ()-filtered epsilon kappa t i b| ≤
        (H*(1000000*epsilon*(d+gamma))+noise)*Real.exp (10000*epsilon*t) := by
  let E : ℝ → ℝ := fun s ↦ ‖retainedError G epsilon kappa s‖
  have hEc : Continuous E := (retainedError_continuous G epsilon kappa hi).norm
  let A : ℝ := 1000000*epsilon*(d+gamma)
  let L : ℝ := 10000*epsilon
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) he.le) (add_nonneg hd hg.1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlocal (s : ℝ) (hs : s ∈ Icc 0 H) (i : Fin 7) (b : Fin 2) :
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
          (.inr (.inr (.inl (i, b, ()))))-filteredWriter epsilon kappa s i b| ≤ L*E s+A := by
    rw [hwriter s hs i b]
    have heta : (if b = 0 then 36 * epsilon else 72 * epsilon) ∈ Icc (0 : ℝ) (72*epsilon) := by
      split_ifs <;> constructor <;> linarith
    have hp (j : Fin 7) : eligibility j ∈ Icc (0 : ℝ) 1 := by
      fin_cases j <;> norm_num [eligibility]
    have hw := movingWrite_error_scaled he.le heta
      (by rw [abs_of_nonneg (hk s hs b).1]; exact (hk s hs b).2) hg (norm_nonneg _) hd
      (mindActivity (G.state s)) (fun j ↦ mindTrace (G.state s) j ()) eligibility
      (fun j ↦ mindValue (G.state s) j b ()) (fun j ↦ filtered epsilon kappa s j b)
      (hx s hs) (hr s hs) hp (htrace s hs)
      (fun j ↦ by simpa only [retainedError,Real.norm_eq_abs] using
        norm_le_pi_norm (retainedError G epsilon kappa s) (j,b))
      (fun j ↦ filtered_bound he kappa hi hk s hs j b) i
    exact hw
  have href (s : ℝ) (i : Fin 7) (b : Fin 2) :
      IntervalIntegrable (fun v ↦ filteredWriter epsilon kappa v i b) volume 0 s := by
    have hh := filteredWriter_integrable epsilon kappa hi 0 s
    exact ⟨(hh.1.eval i).eval b,(hh.2.eval i).eval b⟩
  have hineq (s : ℝ) (hs : s ∈ Icc 0 H) :
      E s ≤ H*A+noise+L*∫ v in (0:ℝ)..s,E v := by
    have hEi := hEc.intervalIntegrable (μ := volume) 0 s
    have hEi0 : 0 ≤ ∫ v in (0:ℝ)..s,E v :=
      intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ H*A+noise+L*∫ v in (0:ℝ)..s,E v)).mpr
    rintro ⟨i,b⟩
    rw [Real.norm_eq_abs]
    let D : ℝ → ℝ := fun v ↦ assembledDrift G.data (G.input v) (G.pulse v) (G.state v)
      (.inr (.inr (.inl (i, b, ()))))-filteredWriter epsilon kappa v i b
    have hDi : IntervalIntegrable D volume 0 s :=
      (G.drift_integrable _ le_rfl hs.1).sub (href s i b)
    have hinc := G.increment (.inr (.inr (.inl (i, b, ())))) rfl le_rfl hs.1
    simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at hinc
    change mindValue (G.state s) i b ()-mindValue (G.state 0) i b ()=_ at hinc
    rw [hstart] at hinc
    have heq : retainedError G epsilon kappa s (i,b)=(∫ v in (0:ℝ)..s,D v)+
        G.driver s.toNNReal (.inr (.inr (.inl (i, b, ())))) := by
      rw [intervalIntegral.integral_sub (G.drift_integrable _ le_rfl hs.1) (href s i b),
        ← filtered_coordinate_integral epsilon kappa hi hs.1]
      dsimp [retainedError]
      linarith
    have him := intervalIntegral.integral_mono_on hs.1 hDi.abs
      ((hEi.const_mul L).add intervalIntegrable_const) (fun v hv ↦
        hlocal v ⟨hv.1,hv.2.trans hs.2⟩ i b)
    rw [intervalIntegral.integral_add (hEi.const_mul L) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at him
    have hia := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := D) hs.1
    rw [heq]
    have hab := abs_add_le (∫ v in (0:ℝ)..s,D v)
      (G.driver s.toNNReal (.inr (.inr (.inl (i, b, ())))))
    simp only [sub_zero,smul_eq_mul] at him
    nlinarith [hnoise s hs i b,mul_le_mul_of_nonneg_right hs.2 hA]
  have hgr := pathwise_integral_gronwall (by positivity : 0 ≤ H*A+noise) hL E hEc
    (fun _ _ ↦ norm_nonneg _) hineq
  intro t ht i b
  have hp : |mindValue (G.state t) i b ()-filtered epsilon kappa t i b| ≤ E t := by
    simpa only [retainedError,Real.norm_eq_abs] using
      norm_le_pi_norm (retainedError G epsilon kappa t) (i,b)
  exact hp.trans (hgr t ht)

end
end MindFormal.A695GamesRoles
