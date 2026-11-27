import MindFormal.Chapters.Ch13.ProspectFields
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set
open scoped BigOperators

def branch (A P D h : ℝ) : ℝ := A*h/(P+D*h)
def branchSlope (A P D h : ℝ) : ℝ := A*P/(P+D*h)^2
def branchCurvature (A P D h : ℝ) : ℝ := -(2*A*P*D)/(P+D*h)^3

theorem branch_derivative (A P D h : ℝ) (hden : P+D*h ≠ 0) :
    HasDerivAt (branch A P D) (branchSlope A P D h) h := by
  have ht := ((hasDerivAt_id h).const_mul A).div
    (((hasDerivAt_id h).const_mul D).const_add P) hden
  convert ht using 1
  · rfl
  · dsimp [branchSlope]
    field_simp [hden]
    ring

theorem branch_second_derivative (A P D h : ℝ) (hden : P+D*h ≠ 0) :
    HasDerivAt (branchSlope A P D) (branchCurvature A P D h) h := by
  have ht := (hasDerivAt_const h (A*P)).div
    ((((hasDerivAt_id h).const_mul D).const_add P).pow 2) (pow_ne_zero 2 hden)
  convert ht using 1
  · rfl
  · dsimp [branchCurvature]
    field_simp [hden]
    ring

theorem branch_signs {A P D h : ℝ} (hA : 0 < A) (hP : 0 < P)
    (hD : 0 < D) (hh : 0 ≤ h) :
    0 < branchSlope A P D h ∧ branchCurvature A P D h < 0 := by
  have hd : 0 < P+D*h := by positivity
  constructor
  · exact div_pos (mul_pos hA hP) (sq_pos_of_pos hd)
  · exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hA hP, mul_pos (mul_pos hA hP) hD])
      (pow_pos hd 3)

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]

/-- The same projection of every content's complete bank, used in PT1.11. -/
def projectedForecast (I : EquationInstance N n T Λ J)
    (projection : T → Fin n → ℝ) (s : MindState (Fin N) n T Λ) : ℝ :=
  ∑ j, I.presence (mindTrace s j) * ∑ a, ∑ b, projection a b * mindValue s j b a

theorem complete_field_branch (I : EquationInstance N n T Λ J)
    (projection : T → Fin n → ℝ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (code : Fin N)
    (P D d γ baseline h : ℝ)
    (hden : 0 < P+D*h) (hactive : 0 ≤ (d-I.activity.g*D)*h)
    (h_fields : (assembledInputs I.drift u q s) code = I.activity.g*P+d*h ∧
      pool I.activity.σ (assembledInputs I.drift u q s) = P+D*h)
    (h_presence : I.presence (mindTrace s code) =
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) code)
    (h_reads : (∑ a, ∑ b, projection a b * mindValue s code b a) = γ)
    (h_other : (∑ j ∈ Finset.univ.erase code, I.presence (mindTrace s j) *
      ∑ a, ∑ b, projection a b * mindValue s j b a) = baseline) :
    projectedForecast I projection s - baseline = branch (γ*(d-I.activity.g*D)) P D h := by
  classical
  have ht : normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) code =
      (d-I.activity.g*D)*h/(P+D*h) := by
    simp only [normalizedTarget, h_fields.1, h_fields.2]
    have he : (I.activity.g*P+d*h)/(P+D*h)-I.activity.g =
        (d-I.activity.g*D)*h/(P+D*h) := by
      apply (eq_div_iff hden.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ hden.ne']
      ring
    rw [he, max_eq_left (div_nonneg hactive hden.le)]
  have hs := Finset.sum_erase_add (s := Finset.univ)
    (fun j ↦ I.presence (mindTrace s j) * ∑ a, ∑ b, projection a b * mindValue s j b a)
    (Finset.mem_univ code)
  rw [h_other, h_presence, h_reads, ht] at hs
  unfold projectedForecast
  rw [← hs]
  dsimp [branch]
  ring

/-- PT1.5 with the *actual* complete fields and forecast; both arms are a
family on the declared outcome interval, and every other content is retained. -/
theorem two_sided_curve (I : EquationInstance N n T Λ J)
    (projection : T → Fin n → ℝ)
    (u q : Bool → ℝ → Fin N → ℝ) (s : Bool → ℝ → MindState (Fin N) n T Λ)
    (code : Bool → Fin N) (P H baseline : ℝ) (D d γ : Bool → ℝ)
    (hP : 0 < P) (hD : ∀ side, 0 < D side)
    (hA : ∀ side, 0 < γ side * (d side-I.activity.g*D side))
    (hactive : ∀ side, ∀ h ∈ Icc 0 H, 0 ≤ (d side-I.activity.g*D side)*h)
    (h_fields : ∀ side, ∀ h ∈ Icc 0 H,
      (assembledInputs I.drift (u side h) (q side h) (s side h)) (code side) =
        I.activity.g*P+d side*h ∧
      pool I.activity.σ (assembledInputs I.drift (u side h) (q side h) (s side h)) = P+D side*h)
    (h_presence : ∀ side, ∀ h ∈ Icc 0 H, I.presence (mindTrace (s side h) (code side)) =
      normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift (u side h) (q side h) (s side h)) (code side))
    (h_reads : ∀ side, ∀ h ∈ Icc 0 H,
      (∑ a, ∑ b, projection a b * mindValue (s side h) (code side) b a) =
        (if side then 1 else -1)*γ side)
    (h_other : ∀ side, ∀ h ∈ Icc 0 H,
      (∑ j ∈ Finset.univ.erase (code side), I.presence (mindTrace (s side h) j) *
        ∑ a, ∑ b, projection a b * mindValue (s side h) j b a) = baseline) :
    ∀ side, ∀ h ∈ Icc 0 H,
      projectedForecast I projection (s side h)-baseline =
        (if side then 1 else -1)*branch (γ side*(d side-I.activity.g*D side)) P (D side) h ∧
      HasDerivAt (branch (γ side*(d side-I.activity.g*D side)) P (D side))
        (branchSlope (γ side*(d side-I.activity.g*D side)) P (D side) h) h ∧
      HasDerivAt (branchSlope (γ side*(d side-I.activity.g*D side)) P (D side))
        (branchCurvature (γ side*(d side-I.activity.g*D side)) P (D side) h) h ∧
      0 < branchSlope (γ side*(d side-I.activity.g*D side)) P (D side) h ∧
      branchCurvature (γ side*(d side-I.activity.g*D side)) P (D side) h < 0 := by
  intro side h hh
  have hd : 0 < P+D side*h := by nlinarith [mul_nonneg (hD side).le hh.1]
  refine ⟨?_, branch_derivative _ _ _ _ hd.ne', branch_second_derivative _ _ _ _ hd.ne',
    branch_signs (hA side) hP (hD side) hh.1⟩
  rw [complete_field_branch I projection (u side h) (q side h) (s side h) (code side)
    P (D side) (d side) ((if side then 1 else -1)*γ side) baseline h hd
    (hactive side h hh) (h_fields side h hh) (h_presence side h hh)
    (h_reads side h hh) (h_other side h hh)]
  dsimp [branch]
  ring

theorem loss_magnitude_test {Ap Am P Dp Dm h : ℝ} (hAp : 0 < Ap)
    (hDp : 0 < P+Dp*h) (hh : 0 < h) :
    branch Am P Dm h / branch Ap P Dp h =
      Am/Ap*((P+Dp*h)/(P+Dm*h)) ∧
    (branch Ap P Dp h < branch Am P Dm h ↔
      1 < Am/Ap*((P+Dp*h)/(P+Dm*h))) := by
  have hp : 0 < branch Ap P Dp h := div_pos (mul_pos hAp hh) hDp
  have he : branch Am P Dm h / branch Ap P Dp h =
      Am/Ap*((P+Dp*h)/(P+Dm*h)) := by
    dsimp [branch]; field_simp [hAp.ne',hDp.ne',hh.ne']
  exact ⟨he, by rw [← he, lt_div_iff₀ hp]; simp⟩

theorem loss_slope_test {Ap Am P Dp Dm h : ℝ} (hAp : 0 < Ap) (hP : 0 < P)
    (hDp : 0 < P+Dp*h) (hDm : 0 < P+Dm*h) :
    branchSlope Am P Dm h / branchSlope Ap P Dp h =
      Am/Ap*((P+Dp*h)/(P+Dm*h))^2 ∧
    (branchSlope Ap P Dp h < branchSlope Am P Dm h ↔
      1 < Am/Ap*((P+Dp*h)/(P+Dm*h))^2) ∧
    (branchSlope Ap P Dp 0 < branchSlope Am P Dm 0 ↔ Ap < Am) := by
  have hp : 0 < branchSlope Ap P Dp h := div_pos (mul_pos hAp hP) (sq_pos_of_pos hDp)
  have he : branchSlope Am P Dm h / branchSlope Ap P Dp h =
      Am/Ap*((P+Dp*h)/(P+Dm*h))^2 := by
    dsimp [branchSlope]; field_simp [hAp.ne',hP.ne',hDp.ne',hDm.ne']
  refine ⟨he, ?_, ?_⟩
  · rw [← he, lt_div_iff₀ hp]; simp
  · simp only [branchSlope, mul_zero, add_zero]
    rw [div_lt_div_iff_of_pos_right (sq_pos_of_pos hP)]
    exact mul_lt_mul_iff_left₀ hP

/-- PT1.6 at complete fields, with actual full forecast magnitudes. -/
theorem complete_loss_tests (I : EquationInstance N n T Λ J)
    (projection : T → Fin n → ℝ)
    (u q : Bool → ℝ → Fin N → ℝ) (s : Bool → ℝ → MindState (Fin N) n T Λ)
    (code : Bool → Fin N) (P H baseline : ℝ) (D d γ : Bool → ℝ)
    (hP : 0 < P) (hD : ∀ side, 0 < D side)
    (hA : ∀ side, 0 < γ side * (d side-I.activity.g*D side))
    (hactive : ∀ side, ∀ h ∈ Icc 0 H, 0 ≤ (d side-I.activity.g*D side)*h)
    (h_fields : ∀ side, ∀ h ∈ Icc 0 H,
      (assembledInputs I.drift (u side h) (q side h) (s side h)) (code side) =
        I.activity.g*P+d side*h ∧
      pool I.activity.σ (assembledInputs I.drift (u side h) (q side h) (s side h)) = P+D side*h)
    (h_presence : ∀ side, ∀ h ∈ Icc 0 H, I.presence (mindTrace (s side h) (code side)) =
      normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift (u side h) (q side h) (s side h)) (code side))
    (h_reads : ∀ side, ∀ h ∈ Icc 0 H,
      (∑ a, ∑ b, projection a b * mindValue (s side h) (code side) b a) =
        (if side then 1 else -1)*γ side)
    (h_other : ∀ side, ∀ h ∈ Icc 0 H,
      (∑ j ∈ Finset.univ.erase (code side), I.presence (mindTrace (s side h) j) *
        ∑ a, ∑ b, projection a b * mindValue (s side h) j b a) = baseline) :
    ∀ h ∈ Ioc 0 H,
      let Ap := γ true*(d true-I.activity.g*D true)
      let Am := γ false*(d false-I.activity.g*D false)
      let gain := projectedForecast I projection (s true h)-baseline
      let loss := -(projectedForecast I projection (s false h)-baseline)
      loss/gain=Am/Ap*((P+D true*h)/(P+D false*h)) ∧
      (gain<loss ↔ 1<Am/Ap*((P+D true*h)/(P+D false*h))) ∧
      branchSlope Am P (D false) h / branchSlope Ap P (D true) h=
        Am/Ap*((P+D true*h)/(P+D false*h))^2 ∧
      (branchSlope Ap P (D true) h<branchSlope Am P (D false) h ↔
        1<Am/Ap*((P+D true*h)/(P+D false*h))^2) ∧
      (branchSlope Ap P (D true) 0<branchSlope Am P (D false) 0 ↔ Ap<Am) := by
  intro h hh Ap Am gain loss
  have ht := two_sided_curve I projection u q s code P H baseline D d γ hP hD hA
    hactive h_fields h_presence h_reads h_other
  have hg := (ht true h ⟨hh.1.le,hh.2⟩).1
  have hl := (ht false h ⟨hh.1.le,hh.2⟩).1
  simp only [ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul] at hg hl
  have hDp : 0<P+D true*h := by nlinarith [mul_pos (hD true) hh.1]
  have hDm : 0<P+D false*h := by nlinarith [mul_pos (hD false) hh.1]
  dsimp [gain,loss]
  rw [hg,hl,neg_neg]
  exact ⟨(loss_magnitude_test (hA true) hDp hh.1).1,
    (loss_magnitude_test (hA true) hDp hh.1).2,
    loss_slope_test (hA true) hP hDp hDm⟩

end
end MindFormal.Prospect
