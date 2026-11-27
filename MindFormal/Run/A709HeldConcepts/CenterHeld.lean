import MindFormal.Run.A709HeldConcepts.ViewPreparation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal
variable {Ω A J M : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  [Fintype M] [Nonempty M]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

theorem native_center_held
    (E : Option M → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (P : ∀ v, PreparedRead (E v) a)
    (hrate : ∀ v, nativeRate (E v) a = nativeRate (E none) a)
    {χ : ℝ} (hχ : 0 < χ) {H : ℝ≥0} (hH : 0 < H)
    (hn : ∀ v, ActivityNormHold (E v) a i χ H)
    (hlo : ∀ v, ((E v).normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ v, ((E v).normal.range a).upper (.inr (.inl i)) = none)
    {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (hstart : ∀ v, ∀ᵐ ω ∂μ, activity (E v).observed a 0 ω i = start)
    (hT : ∀ v, ∀ᵐ ω ∂μ, ∀ s ≤ H,
      target (E v).observed a s ω i = (P v).clippedTarget i) :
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
          (P none).useful i * (P (some m)).remaining i)) := by
  intro T p F
  have hν : 0 < nativeRate (E none) a := (E none).observed.member a |>.activity.ν_pos
  have he v : p v = F (T v) := by
    calc
      p v = heldPassage (apertureScalarGround (E v) a i hχ H (hn v))
          (nativeRate (E v) a) χ H start α (T v) :=
        native_held_norm_passage (E v) a i hχ H (hn v) (hlo v) (hup v)
          hs (hstart v) (T v) (hT v) α
      _ = heldPassage (apertureScalarGround (E none) a i hχ H (hn none))
          (nativeRate (E v) a) χ H start α (T v) :=
        heldPassage_same_law _ _ _ _ _ _ _ _
      _ = F (T v) := congrArg (fun rate ↦ heldPassage
        (apertureScalarGround (E none) a i hχ H (hn none)) rate χ H start α (T v)) (hrate v)
  have hF : StrictMono F := heldPassage_strictMono _ hν hχ hH hs ha
  have hi m : p (some m) < p none ↔ T (some m) < T none := by
    rw [he, he, hF.lt_iff_lt]
  have hall : (∀ m, p (some m) < p none) ↔ ∀ m, T (some m) < T none := by
    simp_rw [he]
    exact held_center_advantage (apertureScalarGround (E none) a i hχ H (hn none))
      hν hχ hH hs ha (T none) (fun m ↦ T (some m))
  refine ⟨he, hi, hall, ?_, fun m ↦ by rw [he, he], ?_⟩
  · rw [Finset.sup'_lt_iff]
    simpa using hall
  · intro hg hc hm
    rw [hall]
    apply forall_congr'
    intro m
    dsimp only [T] at hc hm ⊢
    have htC := (P none).clippedTarget_full_load i
    have htM := (P (some m)).clippedTarget_full_load i
    rw [hg (some m)] at htM
    have hc' : 0 < (P none).useful i + (P none).remaining i := by
      rw [(P none).useful_add_remaining]
      exact (P none).completePool_pos
    have hm' : 0 < (P (some m)).useful i + (P (some m)).remaining i := by
      rw [(P (some m)).useful_add_remaining]
      exact (P (some m)).completePool_pos
    exact (by
      rw [htC] at hc
      have hm0 := hm m
      rw [htM] at hm0
      rw [htM, htC]
      exact positive_clip_cross_product hc' hm' hc hm0)

end
end MindFormal.A709HeldConcepts
