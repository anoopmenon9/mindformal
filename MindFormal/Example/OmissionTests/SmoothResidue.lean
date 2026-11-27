import MindFormal.Equations.RationalMind
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The shared residue needed by TC7, built at all of its distinct trace
arguments. Compact support supplies a zero (hence linear-growth) continuation. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set
open scoped Topology BigOperators NNReal

/-- TC7: arbitrary prescribed values at finitely many distinct real trace
arguments have one smooth shared residue with compact support. -/
theorem smooth_residue_interpolation {C : Type*} [Finite C]
    (x v : C → ℝ) (hx : Function.Injective x) :
    ∃ R : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) R ∧ HasCompactSupport R ∧
      (∀ i, R (x i) = v i) ∧ ∃ K : ℝ≥0, LipschitzWith K R := by
  classical
  let := Fintype.ofFinite C
  have hb (i : C) : ∃ f : ℝ → ℝ,
      tsupport f ⊆ (x '' ({i}ᶜ : Set C))ᶜ ∧ HasCompactSupport f ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ range f ⊆ Icc 0 1 ∧ f (x i) = 1 := by
    apply exists_contDiff_tsupport_subset
    apply ((Set.toFinite (x '' ({i}ᶜ : Set C))).isClosed.isOpen_compl).mem_nhds
    rintro ⟨j, hj, he⟩
    exact hj (hx he)
  choose b hb hc hs hr ho using hb
  let R : ℝ → ℝ := fun y ↦ ∑ i, v i * b i y
  have hR : ContDiff ℝ (⊤ : ℕ∞) R :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hs i)
  have hC : HasCompactSupport R := by
    have he : R = ∑ i, fun y ↦ v i * b i y := by
      funext y
      simp only [R, Finset.sum_apply]
    rw [he]
    exact HasCompactSupport.finset_sum (fun i _ ↦ (hc i).mul_left)
  refine ⟨R, hR, hC, ?_, ContDiff.lipschitzWith_of_hasCompactSupport hC hR (by simp)⟩
  intro i
  dsimp only [R]
  rw [Finset.sum_eq_single i]
  · rw [ho i, mul_one]
  · intro j _ hji
    have hz : b j (x i) = 0 := by
      by_contra hn
      have := hb j (subset_closure hn)
      exact this ⟨i, hji.symm, rfl⟩
    rw [hz, mul_zero]
  · simp

/-- TC7: scaling the positive branch preserves the exact transform contract. -/
def scaledPositivePart (ε : ℝ) (hε : 0 < ε) : InputTransform where
  ψ z := ε * max z 0
  nonneg z := mul_nonneg hε.le (le_max_right _ _)
  zero_of_nonpos z hz := by rw [max_eq_right hz, mul_zero]
  increasing := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    simpa only [max_eq_left ha.le, max_eq_left hb.le] using mul_lt_mul_of_pos_left hab hε

/-- TC7: the custom transform and smooth shared residue are admitted by
updating only those two primitives of any admitted instance. All noise rows,
writers, clocks, reads, drive, value bank and trace map are inherited. -/
theorem customized_admission {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (ε : ℝ) (hε : 0 < ε) (R : (Λ → ℝ) → ℝ) {K : ℝ≥0}
    (hR : LipschitzWith K R) :
    InstanceAdmission {I with transform := scaledPositivePart ε hε, residue := R} := by
  have hψ : LipschitzWith (‖ε‖₊ * 1) (fun z : ℝ ↦ ε * max z 0) :=
    (lipschitzWith_smul ε).comp (LipschitzWith.id.max_const 0)
  exact { hI with
    regular := { hI.regular with
      transform := hψ.locallyLipschitz
      residue := lipschitzOnBalls_of_locallyLipschitz hR.locallyLipschitz _ }
    transform_bounded_lipschitz :=
      lipschitzOnBalls_of_locallyLipschitz hψ.locallyLipschitz _
    transform_growth := primitiveGrowth_of_lipschitz hψ _
    residue_growth := primitiveGrowth_of_lipschitz hR _ }

/-- TC7's one-trace residue can interpolate all stated values while meeting
C1 in the existing admission interface. -/
theorem admitted_interpolated_residue {N n : ℕ} {T J : Type*} [Fintype T] [Fintype J]
    (I : EquationInstance N n T Unit J) (hI : InstanceAdmission I)
    (ε : ℝ) (hε : 0 < ε) (x v : Fin N → ℝ) (hx : Function.Injective x) :
    ∃ R : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) R ∧ (∀ i, R (x i) = v i) ∧
      InstanceAdmission
        { I with transform := scaledPositivePart ε hε, residue := fun r ↦ R (r ()) } := by
  obtain ⟨R, hs, -, hv, K, hK⟩ := smooth_residue_interpolation x v hx
  exact ⟨R, hs, hv, customized_admission I hI ε hε _
    (hK.comp (LipschitzWith.eval ()))⟩

end
end MindFormal.OmissionTests
