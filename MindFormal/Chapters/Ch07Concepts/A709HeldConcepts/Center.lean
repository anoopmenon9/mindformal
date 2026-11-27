import MindFormal.Run.A709HeldConcepts.CenterHeld
import MindFormal.Run.A709HeldConcepts.FullPassage
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal
variable {Ω A J M Z : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  [Fintype M] [Nonempty M]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 10.12.3; L711. P: actual complete prepared experiments for a declared
never-trained central view and every trained member, under the supplied
action-independent presentation and preparation information. No learning
or feature-encoding success is asserted. H: the exact held branch has
common concept start, positive rate/noise/deadline and each view's OWN
complete evaluated target and norm held only through that deadline.
C: the central absence and every member exposure are identified in the
actual training input record. Each single-concept by-deadline comparison, their all-member and
finite-maximum CC3.2 equivalences, exact passage-function difference, and
on all positive branches the separate-pool cross products for EVERY member.
Clipping remains elsewhere. The separate full-learning branch subtracts
actual complete-run hit probabilities and gives a quantitative lower
bound and strict advantage from certified native target envelopes, paying
their failures. It imposes no envelope premises on the exact held branch
and infers no full-learner ordering from current support ratios. -/
@[clause "10.12" 3]
theorem result_10_12_3_L711
    (E : Option M → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (P : ∀ v, PreparedRead (E v) a)
    (view : Option M → Z) (Q : ViewPreparation E view)
    (never : ∀ t, Q.trainingView t ≠ view none)
    (trained : ∀ m, ∃ t, Q.trainingView t = view (some m)) :
    (∀ t ω, Q.trainingView t ≠ view none ∧
      Q.training.observed.input t ω = Q.inputMap t (Q.trainingView t)) ∧
    (∀ m, ∃ t, Q.trainingView t = view (some m) ∧
      ∀ ω, Q.training.observed.input t ω = Q.inputMap t (view (some m))) ∧
    (∀ (_hrate : ∀ v, nativeRate (E v) a = nativeRate (E none) a)
      {χ : ℝ} (hχ : 0 < χ) {H : ℝ≥0} (_hH : 0 < H)
      (hn : ∀ v, ActivityNormHold (E v) a i χ H)
      (_hlo : ∀ v, ((E v).normal.range a).lower (.inr (.inl i)) = some 0)
      (_hup : ∀ v, ((E v).normal.range a).upper (.inr (.inl i)) = none)
      {start α : ℝ} (_hs : 0 ≤ start) (_ha : start < α)
      (_hstart : ∀ v, ∀ᵐ ω ∂μ, activity (E v).observed a 0 ω i = start)
      (_hT : ∀ v, ∀ᵐ ω ∂μ, ∀ s ≤ H,
        target (E v).observed a s ω i = (P v).clippedTarget i),
      let T := fun v ↦ (P v).clippedTarget i
      let p := fun v ↦ nativePassage (E v) a i H α
      let F := heldPassage (apertureScalarGround (E none) a i hχ H (hn none))
        (nativeRate (E none) a) χ H start α
      (∀ v, p v = F (T v)) ∧
      (∀ m, (p (some m) < p none ↔ T (some m) < T none)) ∧
      ((∀ m, p (some m) < p none) ↔ ∀ m, T (some m) < T none) ∧
      ((∀ m, p (some m) < p none) ↔
        Finset.univ.sup' Finset.univ_nonempty (fun m ↦ T (some m)) < T none) ∧
      (∀ m, p none - p (some m) = F (T none) - F (T (some m))) ∧
      ((∀ v, ((E v).observed.member a).activity.g =
        ((E none).observed.member a).activity.g) →
        0 < T none → (∀ m, 0 < T (some m)) →
        ((∀ m, p (some m) < p none) ↔
          ∀ m, (P (some m)).useful i * (P none).remaining i <
            (P none).useful i * (P (some m)).remaining i))) ∧
    (∀ (H : ℝ≥0) (α : ℝ) (envelope : ∀ v, PassageEnvelope (E v) a i H α),
      let p := fun v ↦ nativePassage (E v) a i H α
      let L := (envelope none).lowerChance
      let U := fun m ↦ (envelope (some m)).upperChance
      let Umax := Finset.univ.sup' Finset.univ_nonempty U
      (∀ m, p none - p (some m) =
        μ.real {ω | ∃ t, α ≤ nativeActivityPath (E none) a i H ω t} -
        μ.real {ω | ∃ t, α ≤ nativeActivityPath (E (some m)) a i H ω t}) ∧
      (∀ m, L - U m ≤ p none - p (some m)) ∧
      (∀ m, L - Umax ≤ p none - p (some m)) ∧
      (Umax < L → ∀ m, p (some m) < p none)) := by
  refine ⟨(fun t ω ↦ ⟨never t, Q.training_input t ω⟩), ?_, ?_, ?_⟩
  · intro m
    obtain ⟨t, ht⟩ := trained m
    refine ⟨t, ht, ?_⟩
    intro ω
    simpa only [ht] using Q.training_input t ω
  · intro hrate χ hχ H hH hn hlo hup start α hs ha hstart hT
    exact native_center_held E a i P hrate hχ hH hn hlo hup hs ha hstart hT
  · intro H α envelope p L U Umax
    have hbound m : L - U m ≤ p none - p (some m) :=
      (full_learning_advantage (E none) (E (some m)) a i H α
        (envelope none) (envelope (some m))).1
    have hU m : U m ≤ Umax := Finset.le_sup' U (Finset.mem_univ m)
    refine ⟨fun _ ↦ rfl, hbound, ?_, ?_⟩
    · intro m
      exact (sub_le_sub_left (hU m) L).trans (hbound m)
    · intro h m
      have := hbound m
      have := hU m
      linarith

end
end MindFormal.A709HeldConcepts
