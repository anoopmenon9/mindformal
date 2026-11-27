import MindFormal.Example.A617Judgment.SupportCertificate
import MindFormal.Tools.A617Judgment.EpisodeEventCoupling
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Episodes Matrix SlowParameters
open LevyStochCalc.Probability
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d)

omit [NeZero d]

def trainingAllowance (bx bw bv : ℝ) : Coord d → ℝ
  | .inl _ => bw
  | .inr (.inl _) => bx
  | .inr (.inr (.inl _)) => bv
  | .inr (.inr (.inr _)) => 1

def trainingLoading : Coord d → ℝ
  | .inl _ => P.sW
  | .inr (.inl _) => P.quiet
  | .inr (.inr (.inl _)) => P.sv
  | .inr (.inr (.inr _)) => 0

def trainingNoisePrice (T bx bw bv : ℝ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c : Coord d ↦ P.trainingLoading c ≠ 0),
    2*Real.exp (-(trainingAllowance bx bw bv c ^ 2/
      (2*P.trainingLoading c ^ 2*T)))

theorem training_loading_sq (D : Curriculum P) (s : Fin d)
    (z : MindState (Port d) 2 Unit Unit) (q : Port d → ℝ) (c : Coord d) :
    (∑ j,(P.loading (z,D.level s,q) c j)^2)=(P.trainingLoading c)^2 := by
  rw [P.loading_rowSq]
  rcases c with c|(i|(c|c))
  · simp only [loading,trainingLoading,ite_true]
  · simp only [loading,trainingLoading,ite_true,D.noise_quiet]
  · simp only [loading,trainingLoading,ite_true]
  · rfl

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (D : Curriculum P)
    (Q : Generator (Fin d)) (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))

/-- The original input-dependent loading gives the quiet training price.
No constant-loading replacement, independent event or noise tube is assumed. -/
theorem training_noise_event (W : ConstructedWorld P.mind B)
    (T : ℝ≥0) (hTH : T ≤ H)
    (Eu : Set Ω) (hEu : MeasurableSet Eu) {εu bx bw bv : ℝ}
    (hEuμ : 1 - εu ≤ B.μ.real Eu) (hbx : 0 < bx) (hbw : 0 < bw) (hbv : 0 < bv)
    (hinput : ∀ ω, (P.experimentWorld B hB H W).own.data.toPhysicalNoiseData.Good ω →
      ∀ t ∈ Icc (0 : ℝ) T, ∃ s, ((P.experimentWorld B hB H W).supportHistory ω).input t = D.level
          s) :
    let E := P.experimentWorld B hB H W
    ∃ S : Set Ω,MeasurableSet S ∧ S ⊆ Eu ∧
      1-min 1 (εu+P.trainingNoisePrice T bx bw bv) ≤ B.μ.real S ∧
      ∀ ω ∈ S,E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) T,∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ trainingAllowance bx bw bv c := by
  intro E
  obtain ⟨S,hS,hSE,hgood,hμ,htail⟩ := E.own_allowance_event hTH
    (trainingAllowance bx bw bv) P.trainingLoading
    (by intro c; rcases c with c|(c|(c|c)) <;> first | assumption | norm_num [trainingAllowance])
    Eu hEu hEuμ
  refine ⟨S,hS,hSE,hμ,?_⟩
  intro ω hω
  refine ⟨hgood ω hω,?_⟩
  have hload : ∀ᵐ s : ℝ≥0 ∂MathFin.ItoIntegralL2.timeMeasure,s ∈ Ioc 0 T → ∀ c,
      (∑ j,(E.ownLoading ω s c j)^2) ≤ (P.trainingLoading c)^2 := by
    exact Eventually.of_forall fun s hs c ↦ by
      obtain ⟨a,ha⟩ := hinput ω (hgood ω hω) s ⟨s.coe_nonneg,by exact_mod_cast hs.2⟩
      change (∑ j,(P.loading ((E.supportHistory ω).state s,
        (E.supportHistory ω).input s,(E.supportHistory ω).pulse s) c j)^2) ≤ _
      rw [ha,P.training_loading_sq D a]
  intro t ht c
  exact (htail ω hω T le_rfl hload t.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr ht.2) c).le

end
end MindFormal.A617Judgment.SupportLearning.Parameters
