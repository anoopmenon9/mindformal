import MindFormal.Tools.PathwiseContinuation
set_option linter.style.header false

/-! Uniform bounds for a family of existing reflected solutions, from
the installed activity/trace then learned-coordinate growth estimates. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory

theorem reflectedForcing_uniform_staged {H : ℝ} {I J P : Type*}
    [Fintype I] [Fintype J] (hH : 0 ≤ H) (p : J → I) (reflect : I → Bool)
    (f : P → ℝ → I → ℝ)
    (hf : ∀ a, IntervalIntegrable (f a) volume 0 H)
    (s : P → I → ℝ) (w x : P → C(HorizonTime H, I → ℝ))
    (hx : ∀ a, reflectedForcing hH reflect (f a) (hf a) (s a) (w a) = x a)
    {S W K : ℝ} (hS : 0 ≤ S) (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hs : ∀ a, ‖s a‖ ≤ S) (hw : ∀ a, ‖w a‖ ≤ W)
    (hfirst : ∀ a (t : HorizonTime H),
      ‖fun j ↦ f a t (p j)‖ ≤ K * (1 + ‖fun j ↦ x a t (p j)‖))
    (hsecond : ∀ A : ℝ, 0 ≤ A → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a (t : HorizonTime H), ‖fun j ↦ x a t (p j)‖ ≤ A →
        ‖f a t‖ ≤ L*(1+‖x a t‖)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a (t : HorizonTime H), ‖x a t‖ ≤ B := by
  let A := 2*(S+W+K*H)*Real.exp (2*K*H)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hproj (a : P) (t : HorizonTime H) : ‖fun j ↦ x a t (p j)‖ ≤ A := by
    have hp : reflectedForcing hH (reflect ∘ p) (fun r j ↦ f a r (p j))
        (forcing_project_integrable p (hf a)) ((s a) ∘ p) (projectPath p (w a)) =
          projectPath p (x a) :=
      (reflectedForcing_project hH p reflect (f a) (hf a) (s a) (w a)).symm.trans
        (congrArg (projectPath p) (hx a))
    have hb := reflectedForcing_growth_bound hH (reflect ∘ p)
      (fun r j ↦ f a r (p j)) (forcing_project_integrable p (hf a)) hK
      ((s a) ∘ p) (projectPath p (w a)) (projectPath p (x a)) (hfirst a) hp t
    have hs' : ‖(s a) ∘ p‖ ≤ S :=
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (s a))).mpr
        (fun j ↦ norm_le_pi_norm (s a) (p j))).trans (hs a)
    have hw' : ‖projectPath p (w a)‖ ≤ W := by
      apply ((projectPath p (w a)).norm_le hW).mpr
      intro r
      apply (pi_norm_le_iff_of_nonneg hW).mpr
      intro j
      exact ((norm_le_pi_norm (w a r) (p j)).trans
        ((w a).norm_coe_le_norm r)).trans (hw a)
    apply hb.trans
    dsimp [A]
    gcongr
  obtain ⟨L,hL,hgrowth⟩ := hsecond A hA
  refine ⟨2*(S+W+L*H)*Real.exp (2*L*H),by positivity,fun a t ↦ ?_⟩
  have hb := reflectedForcing_growth_bound hH reflect (f a) (hf a) hL
    (s a) (w a) (x a) (fun r ↦ hgrowth a r (hproj a r)) (hx a) t
  apply hb.trans
  gcongr
  · exact hs a
  · exact hw a

end
end MindFormal.A617Settling
