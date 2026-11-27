import MindFormal.Run.A640Standards.CompletedLaw
import MindFormal.Run.GivenCompleteHistory.Read

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards.NativeRows
open scoped NNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))

def actualRecord : Ω → OfferRecord A N n V Λ Unit :=
  E.observed.offerRecord p.entry p.exit (fun _ ↦ ()) p.entryBefore p.deadlineClosed

theorem actualRecord_measurable : Measurable (actualRecord E p) :=
  E.observed.measurable_offerRecord p.entry_measurable p.exit_measurable measurable_const _ _

/-- The complete record law is the original experiment's pushforward.
This links native event prices to the very law subsequently conditioned
for the game and sampled by independent complete episodes. -/
theorem actualRecord_law :
    p.kernel E ∘ₘ μ.map p.enter = μ.map (actualRecord E p) := by
  rw [← Measure.snd_compProd,p.actual_joint E]
  unfold Measure.snd
  change Measure.map Prod.snd (μ.map (fun ω ↦ (p.enter ω,actualRecord E p ω)))=_
  rw [Measure.map_map measurable_snd
    (p.enter_measurable.prodMk (actualRecord_measurable E p))]
  rfl

def recordActivity (a : A) (t : ℝ≥0) (i : Fin (N a))
    (r : OfferRecord A N n V Λ Unit) : ℝ :=
  mindActivity (r.1.2.1 a t) i

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem recordActivity_measurable [∀ a, Finite (V a)] [∀ a, Finite (Λ a)]
    (a : A) (t : ℝ≥0) (i : Fin (N a)) :
    Measurable (recordActivity (n := n) (V := V) (Λ := Λ) a t i) := by
  have hp : Measurable (fun r : OfferRecord A N n V Λ Unit ↦ r.1.2.1 a) :=
    (measurable_pi_apply a).comp measurable_fst.snd.fst
  exact (measurable_pi_apply (.inr (.inl i))).comp
    ((ContinuousMap.measurable_eval t).comp hp)

theorem recordActivity_actual {H t : ℝ≥0} (ht : t ≤ H)
    (hentry : p.entry = fun _ ↦ 0) (hexit : p.exit = fun _ ↦ (H : WithTop ℝ≥0))
    (a : A) (i : Fin (N a)) (ω : Ω) :
    recordActivity a t i (actualRecord E p ω)=GivenCompleteHistory.activity E.observed a t ω i := by
  unfold actualRecord recordActivity ObservedContinuation.offerRecord
  rw [hentry,hexit]
  dsimp only
  rw [offerPath_at 0 H t _ (by simpa using ht)]
  simp only [zero_add,ObservedContinuation.pathCode,GroupsWorld.pathCode,
    ContinuousMap.coe_mk,GivenCompleteHistory.activity]

/-- The same encounter reads the certified native act, including a time-zero
release and a closed deadline. No off-menu or missing mark is erased. -/
theorem recordAct_actual {H : ℝ≥0}
    (hentry : p.entry = fun _ ↦ 0) (hexit : p.exit = fun _ ↦ (H : WithTop ℝ≥0))
    (hround : H ≤ (p.round : ℝ≥0))
    (hbefore : p.entryBefore = true) (hclose : p.deadlineClosed = true)
    (a : A) (ω : Ω) {t : ℝ} (ht : t ∈ Set.Icc 0 (H : ℝ)) (i : Fin (N a))
    (slot : ((E.observed.records H ω a false).val.val (p.index a)) = (t, Sum.inl i)) :
    (p.actRead (actualRecord E p ω)).2.1 a = some i := by
  unfold EncounterProtocol.actRead recordMark actualRecord ObservedContinuation.offerRecord
  rw [hentry,hexit,hbefore,hclose]
  dsimp only
  have htime : offerTime 0 (H : WithTop ℝ≥0) (p.round : ℝ≥0) = H := by
    simp only [offerTime,clockStop_coe,zero_add,min_eq_right hround]
  rw [htime,slot]
  have hleft : (0 : ℝ) < t ∨ true = true ∧ (0 : ℝ) = t := by
    rcases eq_or_lt_of_le ht.1 with he | he
    · exact Or.inr ⟨rfl,he⟩
    · exact Or.inl he
  have hright : slotTime ((t, Sum.inl i) : ActionSlot (Fin (N a))) ≤
      (H : WithTop ℝ≥0) := by
    change (t.toNNReal : WithTop ℝ≥0) ≤ H
    exact_mod_cast Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hcondition : ((0 : ℝ) < t ∨ true = true ∧ (0 : ℝ) = t) ∧
      (if true then slotTime ((t, Sum.inl i) : ActionSlot (Fin (N a))) ≤ (H : WithTop ℝ≥0)
        else slotTime ((t, Sum.inl i) : ActionSlot (Fin (N a))) < (H : WithTop ℝ≥0)) :=
    ⟨hleft,by simpa only [ite_true] using hright⟩
  unfold encounterSlot
  simp_all

end
end MindFormal.A654StandardsWhole
