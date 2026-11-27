import MindFormal.Run.A695LogicPaper.TC7WriteEnvelope

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {C : Type*} [Fintype C]

/-- A finite known instruction load suppresses a rival on the complete
scaled TC7 pool. All signed incoming coefficients and both signs of the
shared residue are charged; the conclusion is uniform in the positive
transform scale. -/
theorem scaled_quench (W : C → C → ℝ) (x e r : C → ℝ) (control i : C)
    {M S E R Q σ g ε : ℝ} (hσ : 0<σ) (hg : 0≤g) (hε : 0<ε) (hM : 0≤M)
    (hW : ∀ a b,|W a b|≤M) (hx : ∀ a,0≤x a) (hS : ∑ a,x a≤S)
    (hQ : Q≤e control) (hr0 : -R≤r control) (he : e i≤E) (hr : r i≤R)
    (hcap : 0≤E+R+M*S) (hpaid : E+R+M*S≤g*(Q-R-M*S)) :
    normalizedTarget σ g (fun a ↦ ε*max (e a+r a+∑ b,W a b*x b) 0) i=0 := by
  let J : C → ℝ := fun a ↦ ε*max (e a+r a+∑ b,W a b*x b) 0
  have hJ : ∀ a,0≤J a := fun a ↦ mul_nonneg hε.le (le_max_right _ _)
  have hP := pool_pos σ J hσ hJ
  have hp := row_prediction_bound (W control) x hM (hW control) hx hS
  have hi := row_prediction_bound (W i) x hM (hW i) hx hS
  have hlo : Q-R-M*S≤ max (e control+r control+∑ b,W control b*x b) 0 := by
    have hb := (abs_le.mp hp).1
    have hm := le_max_left (e control+r control+∑ b,W control b*x b) 0
    linarith
  have hhi : max (e i+r i+∑ b,W i b*x b) 0≤E+R+M*S := by
    apply max_le _ hcap
    linarith [(abs_le.mp hi).2]
  have hc : J i≤g*J control := calc
    _ ≤ ε*(E+R+M*S) := mul_le_mul_of_nonneg_left hhi hε.le
    _ ≤ ε*(g*(Q-R-M*S)) := mul_le_mul_of_nonneg_left hpaid hε.le
    _ = g*(ε*(Q-R-M*S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hε.le) hg
  have hcontrol : J control≤pool σ J := by
    have hs := Finset.single_le_sum (fun a (_ : a∈Finset.univ) ↦ hJ a)
      (Finset.mem_univ control)
    dsimp only [pool]
    linarith
  change max (J i/pool σ J-g) 0=0
  apply max_eq_right
  apply sub_nonpos.mpr
  exact (div_le_iff₀ hP).mpr (hc.trans (mul_le_mul_of_nonneg_left hcontrol hg))

/-- The load is finite and fixed before execution; it is obtained from
primitive coefficient bounds, without a desired winner or quiet-state input. -/
theorem quench_load {E R M S g : ℝ} (hg : 0<g) :
    E+R+M*S≤g*((E+R+M*S)/g+R+M*S+1-R-M*S) := by
  field_simp
  nlinarith

end
end MindFormal.A695LogicPaper.TC7
