import MindFormal.Example.A695LearningValue.LearningNativeOrder
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory Filter Topology A595Carried A595Carried.Omission LearningKernels
open A595Carried.OmissionLeading
open scoped NNReal

/-- RC4.5's complete native two-lesson example. Cue-first and target-first
start from the same zero physical state. The two complete first coefficients
include the backward binding tail and have exactly the printed positive
contrast. The finite full-reference remainder retains both structural writers,
traces and values. A common growing blank contracts the entering state; the
positive original target noise remains in the moving-target passage law.
For arbitrarily high finite reliability the native learned links have the
strict order, and the separately evaluated actual recall probabilities have
the same strict order at sufficiently small finite parameters. The read event
is identified with the instance's actual positive awareness bar. All other
original innovations are positive; their errors and native race protection
are derived, with no successful trajectory or bank supplied. -/
@[clause "12.22" 7]
theorem result_12_22_7_L698 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B)
    (l1 l2 L : ℝ≥0) (h1 : 0 < l1) (h2 : 0 < l2) (hL : 0 < L)
    {γ : ℝ} (hγ : 0 < γ) :
    trainedCoefficient (lessonDisplay 0 1 l1 l2) (l1+l2)=cueFirst l1 l2 ∧
    trainedCoefficient (lessonDisplay 1 0 l2 l1) (l1+l2)=targetFirst l1 l2 ∧
    targetFirst l1 l2=Z0 l1*Z0 l2/32 ∧
    cueFirst l1 l2-targetFirst l1 l2=5*orderContrast l1 l2/16 ∧
    targetFirst l1 l2 < cueFirst l1 l2 ∧
    (∀ (P : Parameters), P.β=1/2 → ∀ (d : ℝ) (H : ℝ≥0), 0 ≤ d →
      (H : ℝ)=(l1 : ℝ)+l2+d → 3*(4*P.m*H) ≤ 1 → 2*(4*P.m*H) ≤ 1/2 →
      2*(P.m*(4*((l1 : ℝ)+l2)+4)) ≤ 1/2 →
      |mindRelation ((reference P (lessonDisplay 0 1 l1 l2)).state H) 1 0-
        P.m*cueFirst l1 l2| ≤ lessonError P ((l1 : ℝ)+l2) d ∧
      |mindRelation ((reference P (lessonDisplay 1 0 l2 l1)).state H) 1 0-
        P.m*targetFirst l1 l2| ≤ lessonError P ((l1 : ℝ)+l2) d) ∧
    (∀ failure : ℝ, 0 < failure → ∀ᶠ n in atTop,
      1-failure ≤ B.μ.real {z |
        sequenceLink B hB (lessonDisplay 1 0 l2 l1) (l1+l2) L hγ n z <
          sequenceLink B hB (lessonDisplay 0 1 l1 l2) (l1+l2) L hγ n z} ∧
      B.μ.real {z | 1 ≤ sequenceMaximum B hB (lessonDisplay 1 0 l2 l1)
          (l1+l2) L hγ n z} <
        B.μ.real {z | 1 ≤ sequenceMaximum B hB (lessonDisplay 0 1 l1 l2)
          (l1+l2) L hγ n z}) ∧
    (∀ (D : Display 2) (n : ℕ) (z : Ω),
      1 ≤ sequenceMaximum B hB D (l1+l2) L hγ n z ↔
        ∃ t : HorizonTime (L : ℝ), (recallParameters n).α ≤
          mindActivity (((mixedExperiment (recallParameters n)
            (probeDisplay D (recallCut (l1+l2) n)) (sequenceLoading γ n)
            (sequenceLoading_pos hγ n) B hB (recallAll (l1+l2) L n)).supportHistory z).state
              ((recallCut (l1+l2) n : ℝ)+t)) 1) := by
  have h1r : 0 < (l1 : ℝ) := h1
  have h2r : 0 < (l2 : ℝ) := h2
  have hc : trainedCoefficient (lessonDisplay 0 1 l1 l2) (l1+l2)=cueFirst l1 l2 := by
    simpa only [trainedCoefficient,NNReal.coe_add] using
      cue_first_coefficient (recallParameters 0) rfl h1r.le h2r.le
  have ht : trainedCoefficient (lessonDisplay 1 0 l2 l1) (l1+l2)=targetFirst l1 l2 := by
    simpa only [trainedCoefficient,NNReal.coe_add,add_comm (l2 : ℝ) l1] using
      target_first_coefficient (recallParameters 0) rfl h1r.le h2r.le
  have hlt := order_coefficient_strict h1r h2r
  have hcoeff : trainedCoefficient (lessonDisplay 1 0 l2 l1) (l1+l2) <
      trainedCoefficient (lessonDisplay 0 1 l1 l2) (l1+l2) := by rwa [hc,ht]
  have hb12 : ∀ u : ℝ, (l1+l2 : ℝ≥0) < u → (lessonDisplay 0 1 l1 l2).input u=0 :=
    fun u hu ↦ lesson_blank 0 1 h2r.le hu
  have hb21 : ∀ u : ℝ, (l1+l2 : ℝ≥0) < u → (lessonDisplay 1 0 l2 l1).input u=0 := by
    intro u hu
    exact lesson_blank 1 0 h1r.le (by simpa only [NNReal.coe_add,add_comm] using hu)
  refine ⟨hc,ht,targetFirst_eq _ _,order_coefficient_difference _ _,hlt,?_,?_,?_⟩
  · intro P hβ d H hd htime hs hh hf
    exact ⟨cue_first_native_error P hβ h1r h2r hd H htime hs hh hf,
      target_first_native_error P hβ h1r h2r hd H htime hs hh hf⟩
  · intro failure hf
    filter_upwards [sequence_link_order B hB (lessonDisplay 1 0 l2 l1)
      (lessonDisplay 0 1 l1 l2) (l1+l2) L hγ hb21 hb12 hcoeff hf,
      sequence_recall_order B hB (lessonDisplay 1 0 l2 l1)
        (lessonDisplay 0 1 l1 l2) (l1+l2) L hL hγ (by norm_num : (0 : ℝ) < 1) hb21 hb12 hcoeff]
      with n hn hr
    exact ⟨hn,hr⟩
  · intro D n z
    simpa only [mul_one,sequenceMaximum,
      show (recallParameters n).α=(recallParameters n).m from rfl] using
        nativeRecall_event (recallParameters n)
      (probeDisplay D (recallCut (l1+l2) n)) (sequenceLoading γ n)
      (sequenceLoading_pos hγ n) B hB (recallAll (l1+l2) L n) L
      (recallCut (l1+l2) n) z 1

end
end MindFormal.A695LearningValue.LearningLeading
