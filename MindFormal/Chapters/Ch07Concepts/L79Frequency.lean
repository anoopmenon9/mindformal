import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import MindFormal.Equations.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option linter.style.header false
set_option linter.style.whitespace false

/-! CC3.5: differentiation of a full, finite averaged row, without assuming
differentiability of the equilibrium row itself. -/
namespace MindFormal.Concepts.L79
noncomputable section
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inverse_derivative (A : ℝ → Matrix ι ι ℝ) (A' : Matrix ι ι ℝ) (x : ℝ)
    (hA : HasDerivAt A A' x) (hu : IsUnit (A x)) :
    HasDerivAt (fun t ↦ (A t)⁻¹) (-(A x)⁻¹ * A' * (A x)⁻¹) x := by
  obtain ⟨u, hu⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have h := hi.comp_hasDerivAt x hA
  have huinv : (↑u⁻¹ : Matrix ι ι ℝ) = (A x)⁻¹ := by
    rw [← hu, Matrix.nonsing_inv_eq_ringInverse]
    simp
  rw [huinv] at h
  simp only [Function.comp_def, ← Matrix.nonsing_inv_eq_ringInverse,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    mul_assoc] at h
  convert! h using 1
  simp only [neg_mul, mul_assoc]

omit [DecidableEq ι] in
theorem mulVec_derivative (A : ℝ → Matrix ι ι ℝ) (v : ℝ → ι → ℝ)
    (A' : Matrix ι ι ℝ) (v' : ι → ℝ) (x : ℝ)
    (hA : HasDerivAt A A' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ (A t).mulVec (v t))
      (A'.mulVec (v x) + (A x).mulVec v') x := by
  apply hasDerivAt_pi.mpr
  intro i
  have ha := hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i)
  have hb := hasDerivAt_pi.mp hv
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Pi.add_apply,
    Pi.mul_apply] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (ha j).mul (hb j))

theorem equilibrium_derivative (A : ℝ → Matrix ι ι ℝ) (F : ℝ → ι → ℝ)
    (A' : Matrix ι ι ℝ) (F' : ι → ℝ) (x : ℝ)
    (hA : HasDerivAt A A' x) (hF : HasDerivAt F F' x) (hu : IsUnit (A x)) :
    HasDerivAt (fun t ↦ (A t)⁻¹ |>.mulVec (F t))
      ((A x)⁻¹ |>.mulVec (F' - A'.mulVec ((A x)⁻¹ |>.mulVec (F x)))) x := by
  have h := mulVec_derivative (fun t ↦ (A t)⁻¹) F
    (-(A x)⁻¹ * A' * (A x)⁻¹) F' x (inverse_derivative A A' x hA hu) hF
  convert h using 1
  simp only [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

omit [DecidableEq ι] in
/-- Every row and every query activity enters the input derivative. `base`
includes direct drive, value effects and residue on the declared smooth branch. -/
theorem full_input_derivative (W : ℝ → ι → ι → ℝ) (a base : ℝ → ι → ℝ)
    (W' : ι → ι → ℝ) (a' base' : ι → ℝ) (x : ℝ)
    (hW : ∀ i, HasDerivAt (fun t ↦ W t i) (W' i) x)
    (ha : HasDerivAt a a' x) (hb : HasDerivAt base base' x) :
    ∀ i, HasDerivAt (fun t ↦ base t i + ∑ j, W t i j * a t j)
      (base' i + ∑ j, (W' i j * a x j + W x i j * a' j)) x := by
  intro i
  exact (hasDerivAt_pi.mp hb i).add
    (HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp (hW i) j).mul
      (hasDerivAt_pi.mp ha j))

omit [DecidableEq ι] in
/-- This is the quotient in CC3.5 with the complete finite pool, including
all rival derivatives. No best-member or fixed-background reduction is made. -/
theorem full_share_derivative (J : ℝ → ι → ℝ) (J' : ι → ℝ) (σ x : ℝ)
    (hJ : HasDerivAt J J' x) (hp : σ + ∑ j, J x j ≠ 0) (i : ι) :
    HasDerivAt (fun t ↦ J t i / (σ + ∑ j, J t j))
      (((σ + ∑ j, J x j) * J' i - J x i * (∑ j, J' j)) /
        (σ + ∑ j, J x j)^2) x := by
  have h := (hasDerivAt_pi.mp hJ i).div
    ((HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_pi.mp hJ j).const_add σ) hp
  convert h using 1
  ring

variable {κ : Type*} [Fintype κ]

/-- Explicit averaging of both II writers over a finite declared episode family. -/
def episodeLoss (β : ℝ) (mass gain : κ → ℝ) (presence activity : κ → ι → ℝ)
    (i : ι) : Matrix ι ι ℝ := fun j k ↦ ∑ e,
  mass e * gain e * ((1-β) * presence e j * activity e k +
    if j = k then β * activity e i else 0)

def episodeSource (β : ℝ) (mass gain : κ → ℝ)
    (presence activity drive : κ → ι → ℝ) (i : ι) : ι → ℝ := fun j ↦ ∑ e,
  mass e * gain e * presence e j * ((1-β) * drive e i + β * activity e i)


/-- The matrices are the finite average of the full II bracket, with both
writers and the entire row prediction. No averaged equilibrium is assumed here. -/
theorem episode_writer_identity (β : ℝ) (mass gain : κ → ℝ)
    (presence activity drive : κ → ι → ℝ) (i j : ι) (W : ι → ℝ) :
    (∑ e, mass e * gain e * ((1-β)*presence e j *
      (drive e i - ∑ k, W k * activity e k) + β*activity e i*(presence e j-W j))) =
      episodeSource β mass gain presence activity drive i j -
        (episodeLoss β mass gain presence activity i).mulVec W j := by
  have hl : (episodeLoss β mass gain presence activity i).mulVec W j =
      ∑ e, mass e * gain e *
        ((1-β)*presence e j*(∑ k, W k*activity e k)+β*activity e i*W j) := by
    simp only [Matrix.mulVec, dotProduct, episodeLoss, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    have hdiag : (∑ k, mass e * gain e * (if j=k then β*activity e i else 0)*W k) =
        mass e*gain e*(β*activity e i*W j) := by
      simp
      ring
    rw [hdiag]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hl, episodeSource, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Only primitive episode moments are assumed differentiable. The complete
row derivative, including the derivative of its inverse, is derived. -/
theorem episode_equilibrium_derivative (β : ℝ) (mass gain : ℝ → κ → ℝ)
    (presence activity drive : ℝ → κ → ι → ℝ) (i : ι) (x : ℝ)
    (hm : ∀ e, DifferentiableAt ℝ (fun t ↦ mass t e) x)
    (hg : ∀ e, DifferentiableAt ℝ (fun t ↦ gain t e) x)
    (hp : ∀ e j, DifferentiableAt ℝ (fun t ↦ presence t e j) x)
    (ha : ∀ e j, DifferentiableAt ℝ (fun t ↦ activity t e j) x)
    (hd : ∀ e j, DifferentiableAt ℝ (fun t ↦ drive t e j) x)
    (hu : IsUnit (episodeLoss β (mass x) (gain x) (presence x) (activity x) i)) :
    let A := fun t ↦ episodeLoss β (mass t) (gain t) (presence t) (activity t) i
    let F := fun t ↦ episodeSource β (mass t) (gain t) (presence t) (activity t) (drive t) i
    HasDerivAt (fun t ↦ (A t)⁻¹ |>.mulVec (F t))
      ((A x)⁻¹ |>.mulVec (deriv F x - (deriv A x).mulVec ((A x)⁻¹ |>.mulVec (F x)))) x := by
  intro A F
  have hAd : DifferentiableAt ℝ A x := by
    apply differentiableAt_pi.mpr
    intro j
    apply differentiableAt_pi.mpr
    intro k
    dsimp only [A, episodeLoss]
    apply DifferentiableAt.fun_sum
    intro e _
    have hdiag : DifferentiableAt ℝ
        (fun t ↦ if j = k then β * activity t e i else 0) x := by
      split_ifs
      · exact (ha e i).const_mul β
      · exact differentiableAt_const _
    exact ((hm e).mul (hg e)).mul
      ((((hp e j).const_mul (1-β)).mul (ha e k)).add hdiag)
  have hFd : DifferentiableAt ℝ F x := by
    apply differentiableAt_pi.mpr
    intro j
    dsimp only [F, episodeSource]
    apply DifferentiableAt.fun_sum
    intro e _
    exact (((hm e).mul (hg e)).mul (hp e j)).mul
      (((hd e i).const_mul (1-β)).add ((ha e i).const_mul β))
  exact equilibrium_derivative A F (deriv A x) (deriv F x) x
    hAd.hasDerivAt hFd.hasDerivAt hu


omit [DecidableEq ι] in
/-- The complete raw input is transformed on its specified differentiable branch.
The drive and residue may vary through values and the query context. -/
theorem transformed_input_derivative (W : ℝ → ι → ι → ℝ)
    (drive residue activity : ℝ → ι → ℝ) (ψ : ℝ → ℝ)
    (W' : ι → ι → ℝ) (drive' residue' activity' ψ' : ι → ℝ) (x : ℝ)
    (hW : ∀ i, HasDerivAt (fun t ↦ W t i) (W' i) x)
    (hd : HasDerivAt drive drive' x) (hr : HasDerivAt residue residue' x)
    (ha : HasDerivAt activity activity' x)
    (hψ : ∀ i, HasDerivAt ψ (ψ' i)
      (rawInput (drive x) (residue x) (W x) (activity x) i)) :
    HasDerivAt (fun t i ↦ ψ (rawInput (drive t) (residue t) (W t) (activity t) i))
      (fun i ↦ ψ' i * (drive' i + residue' i +
        ∑ j, (W' i j * activity x j + W x i j * activity' j))) x := by
  apply hasDerivAt_pi.mpr
  intro i
  exact (hψ i).comp x
    (full_input_derivative W (fun t ↦ activity t) (fun t ↦ drive t + residue t)
      W' activity' (drive'+residue') x hW ha (hd.add hr) i)

omit [DecidableEq ι] in
/-- The full quotient is differentiated after transformation, not by freezing the
other rows. The positive floor and the nonnegative transform derive its domain. -/
theorem transformed_share_derivative (W : ℝ → ι → ι → ℝ)
    (drive residue activity : ℝ → ι → ℝ) (ψ : InputTransform)
    (W' : ι → ι → ℝ) (drive' residue' activity' ψ' : ι → ℝ) (σ x : ℝ)
    (hσ : 0 < σ) (hW : ∀ i, HasDerivAt (fun t ↦ W t i) (W' i) x)
    (hd : HasDerivAt drive drive' x) (hr : HasDerivAt residue residue' x)
    (ha : HasDerivAt activity activity' x)
    (hψ : ∀ i, HasDerivAt ψ.ψ (ψ' i)
      (rawInput (drive x) (residue x) (W x) (activity x) i)) (i : ι) :
    let J := fun t i ↦ ψ.ψ (rawInput (drive t) (residue t) (W t) (activity t) i)
    let D := fun i ↦ ψ' i * (drive' i + residue' i +
      ∑ j, (W' i j * activity x j + W x i j * activity' j))
    HasDerivAt (fun t ↦ J t i / pool σ (J t))
      ((pool σ (J x) * D i - J x i * (∑ j, D j)) / (pool σ (J x))^2) x := by
  intro J D
  exact full_share_derivative J D σ x
    (transformed_input_derivative W drive residue activity ψ.ψ W' drive' residue'
      activity' ψ' x hW hd hr ha hψ)
    (pool_pos σ (J x) hσ (fun j ↦ ψ.nonneg _)).ne' i

/-- Rectification contributes its active derivative on an open positive branch
and zero on an open negative branch; no differentiability at the corner is asserted. -/
theorem clipped_derivative {f : ℝ → ℝ} {f' x g : ℝ}
    (hf : HasDerivAt f f' x) (hbranch : f x ≠ g) :
    HasDerivAt (fun t ↦ max (f t-g) 0) (if g < f x then f' else 0) x := by
  rcases lt_or_gt_of_ne hbranch with hlt | hgt
  · have he : (fun t ↦ max (f t-g) 0) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hlt] with t ht
      exact max_eq_right (sub_nonpos.mpr ht.le)
    simpa only [ite_eq_right (not_lt.mpr hlt.le)] using
      (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he
  · have he : (fun t ↦ max (f t-g) 0) =ᶠ[nhds x] fun t ↦ f t-g := by
      filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hgt] with t ht
      exact max_eq_left (sub_nonneg.mpr ht.le)
    simpa only [ite_eq_left hgt] using (hf.sub_const g).congr_of_eventuallyEq he



/-- CC3.5 assembled without a supplied derivative for any equilibrium row or
transformed input. All row matrices, row sources and query fields may vary. -/
theorem averaged_full_derivative
    (A : ℝ → ι → Matrix ι ι ℝ) (F : ℝ → ι → ι → ℝ)
    (drive residue activity : ℝ → ι → ℝ) (ψ : InputTransform) (σ g x : ℝ)
    (hA : ∀ i, DifferentiableAt ℝ (fun t ↦ A t i) x)
    (hF : ∀ i, DifferentiableAt ℝ (fun t ↦ F t i) x)
    (hu : ∀ i, IsUnit (A x i))
    (hd : DifferentiableAt ℝ drive x) (hr : DifferentiableAt ℝ residue x)
    (ha : DifferentiableAt ℝ activity x) (hσ : 0 < σ)
    (hψ : ∀ i, DifferentiableAt ℝ ψ.ψ
      (rawInput (drive x) (residue x)
        (fun r ↦ (A x r)⁻¹ |>.mulVec (F x r)) (activity x) i)) :
    let W := fun t i ↦ (A t i)⁻¹ |>.mulVec (F t i)
    let W' := fun i ↦ (A x i)⁻¹ |>.mulVec
      (deriv (fun t ↦ F t i) x - (deriv (fun t ↦ A t i) x).mulVec (W x i))
    let I := fun t i ↦ rawInput (drive t) (residue t) (W t) (activity t) i
    let J := fun t i ↦ ψ.ψ (I t i)
    let D := fun i ↦ deriv ψ.ψ (I x i) *
      (deriv drive x i + deriv residue x i +
        ∑ j, (W' i j * activity x j + W x i j * deriv activity x j))
    ∀ i, HasDerivAt (fun t ↦ W t i) (W' i) x ∧
      HasDerivAt (fun t ↦ J t i / pool σ (J t))
        ((pool σ (J x) * D i - J x i * (∑ j, D j)) / (pool σ (J x))^2) x ∧
      (J x i / pool σ (J x) ≠ g →
        HasDerivAt (fun t ↦ normalizedTarget σ g (J t) i)
          (if g < J x i / pool σ (J x) then
            (pool σ (J x) * D i - J x i * (∑ j, D j)) / (pool σ (J x))^2
          else 0) x) := by
  intro W W' I J D
  have hw : ∀ i, HasDerivAt (fun t ↦ W t i) (W' i) x := fun i ↦
    equilibrium_derivative (fun t ↦ A t i) (fun t ↦ F t i)
      (deriv (fun t ↦ A t i) x) (deriv (fun t ↦ F t i) x) x
      (hA i).hasDerivAt (hF i).hasDerivAt (hu i)
  have hshare (i : ι) := transformed_share_derivative W drive residue activity ψ W'
    (deriv drive x) (deriv residue x) (deriv activity x) (fun i ↦ deriv ψ.ψ (I x i))
    σ x hσ hw hd.hasDerivAt hr.hasDerivAt ha.hasDerivAt
    (fun j ↦ (hψ j).hasDerivAt) i
  exact fun i ↦ ⟨hw i, hshare i, fun hb ↦ clipped_derivative (hshare i) hb⟩

/-- Two positive coholding episode types give an actual averaged matrix/source
instance. Varying their masses changes the equilibrium rather than cancelling. -/
theorem averaged_frequency_case (v : ℝ) :
    let mass := fun e : Bool ↦ if e then v else 1-v
    let gain := fun _ : Bool ↦ (1:ℝ)
    let field := fun (_ : Bool) (_ : Unit) ↦ (1:ℝ)
    let drive := fun (e : Bool) (_ : Unit) ↦ if e then (3:ℝ) else 1
    let A := episodeLoss (1/2) mass gain field field ()
    let F := episodeSource (1/2) mass gain field field drive ()
    A = (1 : Matrix Unit Unit ℝ) ∧ IsUnit A ∧
      (A⁻¹).mulVec F = fun _ ↦ 1+v := by
  intro mass gain field drive A F
  have hA : A = (1 : Matrix Unit Unit ℝ) := by
    ext j k
    cases j
    cases k
    simp only [A, episodeLoss, mass, gain, field, Fintype.sum_bool, Bool.false_eq_true,
      ite_false, ite_true, mul_one, Matrix.one_apply]
    ring
  have hF : F = fun _ ↦ 1+v := by
    ext j
    simp only [F, episodeSource, mass, gain, field, drive, Fintype.sum_bool,
      Bool.false_eq_true, ite_false, ite_true, mul_one]
    ring
  rw [hA, hF]
  simp

/-- A positive transformed query branch with a complete positive pool witnesses
consistency of the quotient and clipping hypotheses. -/
theorem frequency_case :
    HasDerivAt (fun v : ℝ ↦ (v+1)/(2+v)) (4/25) (1/2) ∧
      HasDerivAt (fun v : ℝ ↦ max ((v+1)/(2+v)-(1/4)) 0) (4/25) (1/2) := by
  have h : HasDerivAt (fun v : ℝ ↦ (v+1)/(2+v)) (4/25) (1/2) := by
    convert ((hasDerivAt_id (1/2:ℝ)).add_const 1).div
      ((hasDerivAt_id (1/2:ℝ)).const_add 2) (by norm_num) using 1
    · rfl
    · norm_num
  refine ⟨h, ?_⟩
  simpa only [show (1/4:ℝ) < (1/2+1)/(2+1/2) by norm_num, ite_true] using
    clipped_derivative h (show ((1/2:ℝ)+1)/(2+1/2) ≠ (1/4) by norm_num)

/-- The worked frequency query is computed from the complete two-episode matrix
and source, at a frequency with both masses positive. It is an averaged comparison. -/
theorem averaged_frequency_query_case :
    let mass := fun (v : ℝ) (e : Bool) ↦ if e then v else 1-v
    let gain := fun _ : Bool ↦ (1:ℝ)
    let field := fun (_ : Bool) (_ : Unit) ↦ (1:ℝ)
    let drive := fun (e : Bool) (_ : Unit) ↦ if e then (3:ℝ) else 1
    let W := fun v ↦ (episodeLoss (1/2) (mass v) gain field field ())⁻¹ |>.mulVec
      (episodeSource (1/2) (mass v) gain field field drive ())
    (∀ e, 0 < mass (1/2) e) ∧ (∑ e, mass (1/2) e) = 1 ∧
      HasDerivAt (fun v ↦ W v ()) 1 (1/2) ∧
      HasDerivAt (fun v ↦ W v () / (1+W v ())) (4/25) (1/2) ∧
      HasDerivAt (fun v ↦ max (W v () / (1+W v ())-1/4) 0) (4/25) (1/2) := by
  intro mass gain field drive W
  have hw (v : ℝ) : W v () = 1+v := congrFun (averaged_frequency_case v).2.2 ()
  have heq : (fun v ↦ W v () / (1+W v ())) = fun v ↦ (v+1)/(2+v) := by
    funext v
    rw [hw]
    congr 1 <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    cases e <;> norm_num [mass]
  · norm_num [mass, Fintype.sum_bool]
  · convert! (hasDerivAt_id (1/2:ℝ)).const_add 1 using 1
    funext v
    exact hw v
  · rw [heq]
    exact frequency_case.1
  · change HasDerivAt (fun v ↦ max ((fun v ↦ W v ()/(1+W v ())) v-1/4) 0) _ _
    rw [heq]
    exact frequency_case.2


/-- The source positive-part transform for the compatible averaged query. -/
def frequencyTransform : InputTransform where
  ψ := fun z ↦ max z 0
  nonneg := fun _ ↦ le_max_right _ _
  zero_of_nonpos := fun _ hz ↦ max_eq_right hz
  increasing := by
    intro a ha b hb hab
    change 0 < a at ha
    change 0 < b at hb
    simpa only [max_eq_left ha.le, max_eq_left hb.le] using hab

/-- The transformed, complete one-content query uses the same row 1+frequency
computed above. Its raw input is strictly positive near frequency 1/2. -/
theorem transformed_frequency_case :
    HasDerivAt (fun v : ℝ ↦ normalizedTarget 1 (1/4)
      (fun _ : Unit ↦ frequencyTransform.ψ (1+v)) ()) (4/25) (1/2) := by
  have he : (fun v : ℝ ↦ normalizedTarget 1 (1/4)
      (fun _ : Unit ↦ frequencyTransform.ψ (1+v)) ()) =ᶠ[nhds (1/2:ℝ)]
        fun v ↦ max ((v+1)/(2+v)-1/4) 0 := by
    have hp : ∀ᶠ v : ℝ in nhds (1/2:ℝ), 0 < 1+v :=
      continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id) (by norm_num)
    filter_upwards [hp] with v hv
    simp only [normalizedTarget, pool, frequencyTransform, max_eq_left hv.le,
      Fintype.sum_unique]
    congr 2
    ring
  exact frequency_case.2.congr_of_eventuallyEq he

end
end MindFormal.Concepts.L79
