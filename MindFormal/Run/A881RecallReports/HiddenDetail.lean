import MindFormal.Run.A881RecallReports.DetailAccuracy
import MindFormal.Tools.A881RecallReports.HiddenBit

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Complete native state, push, input and BOTH clock records through H.
No fluency/confidence statistic replaces the underlying record. -/
def recallRecord (H : ℝ≥0) : Ω → OfferRecord A N n V Λ Unit :=
  E.observed.offerRecord (fun _ ↦ 0) (fun _ ↦ (H : WithTop ℝ≥0))
    (fun _ ↦ ()) false true

theorem recallRecord_measurable (H : ℝ≥0) : Measurable (recallRecord E H) :=
  E.observed.measurable_offerRecord measurable_const measurable_const measurable_const false true

/-- The complete record in the probability extension is constructed by
projection of the actual run. This lemma is about the record map; it does
not assert transport of the native stopped Itô equation windows. -/
theorem hidden_complete_record (H : ℝ≥0) :
    Measurable (fun p : Ω × Bool ↦ recallRecord E H p.1) ∧
    (∀ ω, (fun p : Ω × Bool ↦ recallRecord E H p.1) (ω, false) =
      (fun p : Ω × Bool ↦ recallRecord E H p.1) (ω, true)) ∧
    IndepFun (fun p : Ω × Bool ↦ recallRecord E H p.1) Prod.snd (hiddenLaw μ) := by
  exact ⟨(recallRecord_measurable E H).comp measurable_fst, fun _ ↦ rfl,
    indepFun_prod (recallRecord_measurable E H) measurable_id⟩

def binaryDetailDecode (e d : Fin (N a)) : Fin (N a) ⊕ Unit → Option Bool
  | .inl i => if i = d then some false else if i = e then some true else none
  | .inr _ => none

/-- Literal output decoding retains missing answers and every unrelated
answer as `none`; no action branch is removed from the probability law. -/
def nativeBinaryDetail (a : A) (e d : Fin (N a)) (H : ℝ≥0) (k : ℕ) (ω : Ω) : Option Bool :=
  binaryDetailDecode e d (((E.observed.records H ω a false).val.val k).2)

theorem nativeBinaryDetail_measurable (a : A) (e d : Fin (N a)) (H : ℝ≥0) (k : ℕ) :
    Measurable (nativeBinaryDetail E a e d H k) := by
  have hd : Measurable (binaryDetailDecode e d) := measurable_of_countable _
  exact hd.comp (measurable_snd.comp ((measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
      ((measurable_pi_apply a).comp ((E.observed.measurable_records H).mono (ℱ.le H) le_rfl)))))))

/-- Positive literal binary-report probability is obtained from the
native learned wrong-detail event, rather than postulated by deleting
nonreporting branches. Admission on the product ground remains separate. -/
theorem native_hidden_binary_accuracy (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (e d c : Fin (N a)) (H : ℝ≥0) (D : DetailLearningData E a e d c H)
    (G : Set Ω) (ε : ℝ) (hprob : 1 - ε ≤ μ.real G) (heps : ε < 1)
    (hprep : ∀ ω ∈ G, LearnedDetailPremises E a e d c H D ω) :
    0 < μ.real {ω | nativeBinaryDetail E a e d H D.k ω ≠ none} ∧
    (hiddenLaw μ).real {p | nativeBinaryDetail E a e d H D.k p.1 = some p.2} /
      (hiddenLaw μ).real {p | nativeBinaryDetail E a e d H D.k p.1 ≠ none} = 1 / 2 := by
  have hsub : G ≤ᵐ[μ] {ω | nativeBinaryDetail E a e d H D.k ω ≠ none} := by
    filter_upwards [native_learned_wrong_from_data E floor a e d c H D] with ω hw hmem
    have hev := hw (hprep ω hmem)
    have hed := (hprep ω hmem).probe.different
    simp only [nativeBinaryDetail, native_clock_record, hev, binaryDetailDecode,
      hed, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
  have hm : μ.real G ≤ μ.real {ω | nativeBinaryDetail E a e d H D.k ω ≠ none} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  have hpositive : 0 < μ.real {ω | nativeBinaryDetail E a e d H D.k ω ≠ none} := by
    linarith
  exact ⟨hpositive, (hidden_binary_accuracy μ (nativeBinaryDetail E a e d H D.k)
    (nativeBinaryDetail_measurable E a e d H D.k)).2 hpositive⟩

end
end MindFormal.A881RecallReports
