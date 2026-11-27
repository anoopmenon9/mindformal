import MindFormal.Run.A709HeldConcepts.IndexedRace
import MindFormal.Run.A709HeldConcepts.Presentation
import MindFormal.Tools.A709HeldConcepts.NoArrival
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal ENNReal
variable {Ω A J I Z : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 10.12.1; L711. P: a complete native experiment and evaluated full
preparation, declared action-independent input map, any finite nonempty
tested concept type and its enumeration, arbitrary declared tie priorities,
common nonnegative subthreshold start and positive rate/noise/deadline.
H: the actual evaluated targets and positive loading NORMS are held through
that deadline only; the normalized ORIGINAL aperture innovations are
independent. Adapted loading directions, all I--V writers, signed uncapped
links and values, D4, clocks and zero-only activity floors remain native.
C: the prepared input is identified with the declared physical map.
Unconditioned first-label masses have exactly the weak, strict and
equality orders of the clipped targets. Largest and uniquely largest
targets are exactly the probability maximizers; clipped targets tie even
for unequal raw inputs. The finite-index transport preserves all rivals
and priorities. The closed-deadline no-arrival mass is explicitly one
minus the sum of label masses, with infinity retained. No acquisition,
response law or independent replacement noise is supplied. -/
@[clause "10.12" 1]
theorem result_10_12_1_L711
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {m : ℕ} (e : Fin (m + 1) ≃ I) (a : A) (concept : I ↪ Fin (N a))
    (P : PreparedRead E a) (presentation : TestPresentation E Z)
    {χ : ℝ} (hχ : 0 < χ) {H : ℝ≥0} (hH : 0 < H)
    (hn : ∀ i, ActivityNormHold E a (concept i) χ H)
    (hind : iIndepFun (fun i ↦ apertureNoisePath E a (concept i) hχ H (hn i)) μ)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start)
    (hT : ∀ᵐ ω ∂μ, ∀ i, ∀ s ≤ H,
      target E.observed a s ω (concept i) = P.clippedTarget (concept i))
    (priority : I → I → Bool) :
    let T := fun i ↦ P.clippedTarget (concept i)
    let p := indexedNativeMass E a concept H α priority
    P.input = presentation.inputMap 0 presentation.view a ∧
    (∀ i, 0 < p i) ∧
    (∀ i j, (p i ≤ p j ↔ T i ≤ T j) ∧ (p i < p j ↔ T i < T j) ∧
      (p i = p j ↔ T i = T j)) ∧
    (∀ i, (∀ j, p j ≤ p i) ↔ ∀ j, T j ≤ T i) ∧
    (∀ i, (∀ j, j ≠ i → p j < p i) ↔ ∀ j, j ≠ i → T j < T i) ∧
    (∀ i j, P.raw (concept i) ≠ P.raw (concept j) → T i = T j → p i = p j) ∧
    (∀ ω i, indexedNativeTimes E a concept H α i ω ≤ H ∨
      indexedNativeTimes E a concept H α i ω = ∞) ∧
    ((μ.real {ω | ∀ i, indexedNativeTimes E a concept H α i ω = ∞} = 1 - ∑ i, p i) ∧
      0 < μ.real {ω | ∀ i, indexedNativeTimes E a concept H α i ω = ∞}) ∧
    (∀ j, p (e j) = nativeRaceMass E a (fun k ↦ concept (e k)) H α
      (fun k l ↦ priority (e k) (e (k.succAbove l))) j) := by
  classical
  intro T p
  refine ⟨presentation.prepared_input P, ?_⟩
  let cf := fun j ↦ concept (e j)
  let nf := fun j ↦ hn (e j)
  let Tf := fun j ↦ T (e j)
  let pf := fun j k ↦ priority (e j) (e (j.succAbove k))
  have hif : iIndepFun (fun j ↦ apertureNoisePath E a (cf j) hχ H (nf j)) μ :=
    hind.precomp e.injective
  have hsf : ∀ᵐ ω ∂μ, ∀ j, activity E.observed a 0 ω (cf j) = start :=
    hstart.mono fun _ h j ↦ h (e j)
  have hTf : ∀ᵐ ω ∂μ, ∀ j, ∀ s ≤ H, target E.observed a s ω (cf j) = Tf j :=
    hT.mono fun _ h j ↦ h (e j)
  let hR := copyBrownian (I := Fin (m + 1))
    (apertureNoise_brownian E a (cf 0) hχ H (nf 0))
    (apertureNoise_measurable E a (cf 0) hχ H (nf 0))
  have he := native_norm_race_mass E a cf hχ H nf hif
    (fun j ↦ hlo (e j)) (fun j ↦ hup (e j)) hs ha hsf Tf hTf
  dsimp only at he
  have hν : 0 < nativeRate E a := (E.observed.member a).activity.ν_pos
  have htransport j : p (e j) = nativeRaceMass E a cf H α pf j :=
    native_indexed_mass E e a concept H α priority j
  have hp j : p (e j) = heldRaceProbability hR (nativeRate E a) χ H start α Tf j :=
    (htransport j).trans (he pf j)
  have hor i j : (p i ≤ p j ↔ T i ≤ T j) ∧ (p i < p j ↔ T i < T j) ∧
      (p i = p j ↔ T i = T j) := by
    have h := held_race_order hR hν hχ hH hs ha Tf (e.symm i) (e.symm j)
    dsimp only at h
    rw [← hp, ← hp] at h
    simpa only [Tf, Equiv.apply_symm_apply] using h
  have hpositive i : 0 < p i := by
    have h := heldRaceProbability_pos hR hν hχ hH hs ha Tf (e.symm i)
    rw [← hp] at h
    simpa only [Equiv.apply_symm_apply] using h
  have hfinite ω i : indexedNativeTimes E a concept H α i ω ≤ H ∨
      indexedNativeTimes E a concept H α i ω = ∞ :=
    compactFirstHit_finite_or_top H α (nativeActivityPath E a (concept i) H ω)
  refine ⟨hpositive, hor, ?_, ?_, fun i j _ ht ↦ (hor i j).2.2.mpr ht,
    hfinite, ?_, htransport⟩
  · intro i
    simp_rw [(hor _ i).1]
  · intro i
    simp_rw [(hor _ i).2.1]
  · have hnt := native_norm_no_ties E a cf hχ H nf hif
      (fun j ↦ hlo (e j)) (fun j ↦ hup (e j)) hs ha hsf Tf hTf
    have hpart := finite_race_partition (nativeConceptTimes E a cf H α)
      (nativeConceptTimes_measurable E a cf H α) H hnt
      (fun ω j ↦ hfinite ω (e j)) ENNReal.coe_ne_top
    have hsum : (∑ j, μ.real (strictFirst (nativeConceptTimes E a cf H α) j H)) =
        ∑ i, p i := by
      apply Fintype.sum_equiv e
      intro j
      rw [strictFirst_raceEvent]
      change nativeRaceMass E a cf H α (fun _ _ ↦ true) j = p (e j)
      rw [he, hp]
    have hset : {ω | ∀ i, indexedNativeTimes E a concept H α i ω = ∞} =
        {ω | ∀ j, nativeConceptTimes E a cf H α j ω = ∞} := by
      ext ω
      constructor
      · intro h j
        exact h (e j)
      · intro h i
        simpa only [cf, nativeConceptTimes, indexedNativeTimes, Equiv.apply_symm_apply]
          using h (e.symm i)
    rw [hset, hpart, hsum]
    refine ⟨rfl, ?_⟩
    have hr := held_no_arrival hR hν hχ H hs ha Tf
    have hsi : (∑ j, heldRaceProbability hR (nativeRate E a) χ H start α Tf j) =
        ∑ i, p i := Fintype.sum_equiv e _ p (fun j ↦ (hp j).symm)
    simpa only [hsi] using hr

end
end MindFormal.A709HeldConcepts
