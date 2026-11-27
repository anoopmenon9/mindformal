import MindFormal.Run.A640Settings.Tangent

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings
noncomputable section
open scoped BigOperators
variable {C Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

def forecastGrowth (d : MindDriftData C n Unit Λ) (s : MindState C n Unit Λ) : ℝ :=
  ∑ j, d.presence (mindTrace s j)*(assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ ())

def elementDirection (b : Fin n) : Unit → Fin n → ℝ := fun _ k ↦ if k=b then 1 else 0

/-- Full gain chain rule on the positive primary-vector branch.
Every element contributes, and each initial residual is computed from the
entire forecast rather than supplied as a separate surrogate. -/
theorem full_gain_tangent (d : MindDriftData C n Unit Λ)
    (u q : ℝ → C → ℝ) (s : ℝ → MindState C n Unit Λ)
    (κ' : Fin n → ℝ) (Γ' : C → ℝ)
    (hs : HasDerivAt s (assembledDrift d (u 0) (q 0) (s 0)) 0)
    (hv : ∀ j b a, mindValue (s 0) j b a=0)
    (hk : ∀ b, d.response (d.reward (u 0)) b=d.reward (u 0) b)
    (hK : ∀ b, 0 < d.reward (u 0) b)
    (hκ : ∀ b, HasDerivAt (fun t ↦ d.reward (u t) b) (κ' b) 0)
    (hΓ : ∀ j, HasDerivAt (fun t ↦ assembledPresenceRate d (s t) j-
      d.presence (mindTrace (s t) j)/d.τ ()) (Γ' j) 0)
    (L : (Unit → Fin n → ℝ) →L[ℝ] ℝ)
    (hM : HasFDerivAt d.gain L (fun _ b ↦ d.reward (u 0) b)) :
    HasDerivAt (fun t ↦ d.gain (fun a b ↦ |assembledResidual d (u t) (s t) a b|))
      (L (fun _ b ↦ κ' b+d.η b*d.reward (u 0) b*forecastGrowth d (s 0))) 0 := by
  have hmag : HasDerivAt (fun t ↦ fun a b ↦ |assembledResidual d (u t) (s t) a b|)
      (fun _ b ↦ κ' b+d.η b*d.reward (u 0) b*forecastGrowth d (s 0)) 0 := by
    apply hasDerivAt_pi.mpr
    intro a
    cases a
    apply hasDerivAt_pi.mpr
    intro b
    have hh := full_residual_tangent d u q s () b (κ' b) Γ' hs hv (hk b) (hκ b) hΓ
    have hp : 0 < assembledResidual d (u 0) (s 0) () b := by
      rw [zero_bank_residual d _ _ hv ()]
      exact hK b
    convert! (hasDerivAt_abs_pos hp).comp 0 hh using 1
    simp only [one_mul,forecastGrowth]
  exact hM.comp_hasDerivAt_of_eq 0 hmag (by
    funext a b
    rw [zero_bank_residual d _ _ hv a,abs_of_pos (hK b)])

/-- Vary exactly one learning rate. The full gain derivative difference
is its partial derivative in that element times Δη K Q. This follows
from the full ODE and all-element gain derivative; it is not a gain-law
hypothesis. -/
theorem full_paired_gain_tangent (d : MindDriftData C n Unit Λ) (η' : Fin n → ℝ)
    (b : Fin n) (hη : ∀ k, k≠b → η' k=d.η k)
    (u q : ℝ → C → ℝ) (hi lo : ℝ → MindState C n Unit Λ)
    (h0 : hi 0=lo 0) (hv : ∀ j k a, mindValue (lo 0) j k a=0)
    (hhi : HasDerivAt hi (assembledDrift {d with η := η'} (u 0) (q 0) (hi 0)) 0)
    (hlo : HasDerivAt lo (assembledDrift d (u 0) (q 0) (lo 0)) 0)
    (hk : ∀ k, d.response (d.reward (u 0)) k=d.reward (u 0) k)
    (hK : ∀ k, 0 < d.reward (u 0) k)
    (κ' : Fin n → ℝ) (Γhi' Γlo' : C → ℝ)
    (hκ : ∀ k, HasDerivAt (fun t ↦ d.reward (u t) k) (κ' k) 0)
    (hΓhi : ∀ j, HasDerivAt (fun t ↦ assembledPresenceRate d (hi t) j-
      d.presence (mindTrace (hi t) j)/d.τ ()) (Γhi' j) 0)
    (hΓlo : ∀ j, HasDerivAt (fun t ↦ assembledPresenceRate d (lo t) j-
      d.presence (mindTrace (lo t) j)/d.τ ()) (Γlo' j) 0)
    (L : (Unit → Fin n → ℝ) →L[ℝ] ℝ)
    (hM : HasFDerivAt d.gain L (fun _ k ↦ d.reward (u 0) k)) :
    HasDerivAt (fun t ↦ d.gain (fun a k ↦ |assembledResidual d (u t) (hi t) a k|)-
      d.gain (fun a k ↦ |assembledResidual d (u t) (lo t) a k|))
      (L (elementDirection b)*(η' b-d.η b)*d.reward (u 0) b*forecastGrowth d (lo 0)) 0 := by
  have hh := full_gain_tangent {d with η := η'} u q hi κ' Γhi' hhi
    (by simpa only [h0] using hv) hk hK hκ hΓhi L hM
  have hl := full_gain_tangent d u q lo κ' Γlo' hlo hv hk hK hκ hΓlo L hM
  convert hh.sub hl using 1
  · rfl
  · change _=L (fun _ k ↦ κ' k+η' k*d.reward (u 0) k*forecastGrowth d (hi 0))-
      L (fun _ k ↦ κ' k+d.η k*d.reward (u 0) k*forecastGrowth d (lo 0))
    rw [h0,← map_sub]
    have he : ((fun _ : Unit ↦ fun k ↦ κ' k+η' k*d.reward (u 0) k*forecastGrowth d (lo 0))-
        (fun _ : Unit ↦ fun k ↦ κ' k+d.η k*d.reward (u 0) k*forecastGrowth d (lo 0)))=
        ((η' b-d.η b)*d.reward (u 0) b*forecastGrowth d (lo 0)) • elementDirection b := by
      funext a k
      by_cases hkb : k=b
      · subst k
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,elementDirection,ite_true,mul_one]
        ring
      · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,elementDirection,ite_eq_right hkb,mul_zero,hη k hkb,sub_self]
    rw [he,map_smul]
    simp only [smul_eq_mul]
    ring

end
end MindFormal.A640Settings
