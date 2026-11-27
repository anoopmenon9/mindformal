import MindFormal.Example.A617Judgment.SupportReadEvent
import MindFormal.Tools.A617Judgment.EpisodeBatteryProbability
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory ProbabilityTheory Episodes Matrix
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d) (D : Curriculum P)
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B) (Htotal : ℝ≥0)

omit [NeZero d]

/-- Every presentation uses the same acquired support, threshold read,
physical constants, nonnegative delivery curriculum and equal-input
display rule. The finite battery adds each original run's bill once;
it assumes no independence. -/
theorem native_read_battery {F : Type*} [Fintype F]
    (Q : Generator (Fin d)) (hir : Q.Irreducible) (π : Fin d → ℝ)
    (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (T Lb H : ℝ≥0) (hT : 0 < T) (hLb : 0 < Lb) (hH : 0 < H)
    (htotal : T + Lb + H ≤ Htotal) (K : ℕ) (hTK : (T : ℝ) < K)
    (initial : Fin d) (M : F → Finset (Fin d)) (background : F → ℝ)
    (hb : ∀ k, 0 ≤ background k) (C : AcquisitionCertificate P D Q π T)
    (J : ∀ k, ReadCertificate P D Q π T Lb H (background k) C) :
    let W := fun k ↦ P.programWorld B q (Q.markLaw q hq hcap) clock D K
      (show 0 < (T : ℝ) from hT) hTK Lb initial (M k) (hb k)
    let E := fun k ↦ P.experimentWorld B hB Htotal (W k)
    ∃ A : Set Ω,MeasurableSet A ∧
      1-min 1 (∑ k,(J k).failure q (M k)) ≤ B.μ.real A ∧
      ∀ ω ∈ A,∀ k,(J k).NativeRead (E k) (M k) ω := by
  intro W E
  have := B.probability
  choose S hS hμ hg using fun k ↦ P.native_read_event D B hB Htotal
    Q hir π hπ hπ1 q hq hcap clock T Lb H hT hLb hH htotal K hTK initial (M k) (hb k) C (J k)
  obtain ⟨hm,hprob⟩ := finite_intersection_probability B.μ S hS
    (fun k ↦ (J k).failure q (M k)) hμ
  refine ⟨⋂ k,S k,hm,?_,?_⟩
  · by_cases hsum : (∑ k,(J k).failure q (M k)) ≤ 1
    · simpa only [min_eq_right hsum] using hprob
    · rw [min_eq_left (not_le.mp hsum).le,sub_self]
      exact measureReal_nonneg
  · intro ω hω k
    exact hg k ω (mem_iInter.mp hω k)

end
end MindFormal.A617Judgment.SupportLearning.Parameters
