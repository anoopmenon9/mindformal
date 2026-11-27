import MindFormal.Tools.LocalizedReflectedODE
set_option linter.style.header false

/-!
02.12: deterministic two-stage nonexplosion for continuous additive drivers.
The first coordinate block has growth independent of the learned block. On a
bounded first block the entire drift has linear growth. Applying Grönwall to
both blocks gives a bound independent of every cutoff. The stochastic
application has constant amplitudes.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 02.12, constant-amplitude staged continuation. On H>=0 and finite
coordinate spaces I,J, p selects the first-stage coordinates; any floor mask,
start and continuous driver are permitted. LocalDriftOn means jointly
measurable drift, uniform local state Lipschitz constants and bounded drift
at zero. Suppose K>=0 bounds the first-block drift by K*(1+norm(first block)),
and on each first-block ball the full drift has linear growth with a constant
depending only on that ball. Then a unique continuous reflected solution
exists on all [0,H]. Both path bounds and a cutoff-independent radius are
derived; no global full-state growth or nonexplosion premise is assumed. -/
theorem localDrift_staged_nonexplosion {H : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (hH : 0 ≤ H) (p : J → I) (reflect : I → Bool)
    {b : ℝ → (I → ℝ) → I → ℝ} (hb : LocalDriftOn H b)
    {K : ℝ} (hK : 0 ≤ K)
    (hfirst : ∀ t ∈ Icc 0 H, ∀ z, ‖fun j ↦ b t z (p j)‖ ≤
      K * (1 + ‖fun j ↦ z (p j)‖))
    (hsecond : ∀ A : ℝ, 0 ≤ A → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc 0 H, ∀ z, ‖fun j ↦ z (p j)‖ ≤ A → ‖b t z‖ ≤ L * (1 + ‖z‖))
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ)) :
    ∃! x : C(HorizonTime H, I → ℝ),
      timeReflectedPicard hH reflect b (localDrift_integrable hH hb) start w x = x := by
  let A := 2 * (‖start ∘ p‖ + ‖projectPath p w‖ + K * H) * Real.exp (2 * K * H)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨L, hL, hsecond⟩ := hsecond A hA
  let B := 2 * (‖start‖ + ‖w‖ + L * H) * Real.exp (2 * L * H)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply localDrift_continue_of_cutoff_bound hH reflect hb start w hB
  intro R hR x hf hx
  let f := fun t ↦ b t (vectorClamp R hR.le (x.IccExtend hH t))
  have hp : reflectedForcing hH (reflect ∘ p) (fun t j ↦ f t (p j))
      (forcing_project_integrable p hf) (start ∘ p) (projectPath p w) = projectPath p x :=
    (reflectedForcing_project hH p reflect f hf start w).symm.trans
      (congrArg (projectPath p) hx)
  have hg (t : HorizonTime H) : ‖fun j ↦ f t (p j)‖ ≤ K * (1 + ‖projectPath p x t‖) := by
    dsimp [f]
    rw [Set.IccExtend_val hH x t]
    apply (hfirst t t.property _).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (vectorClamp_project_norm p hR.le (x t))) hK
  have hproj := reflectedForcing_growth_bound hH (reflect ∘ p) (fun t j ↦ f t (p j))
    (forcing_project_integrable p hf) hK (start ∘ p) (projectPath p w) (projectPath p x) hg hp
  have hfull (t : HorizonTime H) : ‖f t‖ ≤ L * (1 + ‖x t‖) := by
    dsimp [f]
    rw [Set.IccExtend_val hH x t]
    apply (hsecond t t.property _
      ((vectorClamp_project_norm p hR.le (x t)).trans (hproj t))).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (vectorClamp_norm hR.le (x t))) hL
  exact reflectedForcing_growth_bound hH reflect f hf hL start w x hfull hx

end
end MindFormal
