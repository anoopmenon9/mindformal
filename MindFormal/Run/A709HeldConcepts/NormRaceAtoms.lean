import MindFormal.Run.A709HeldConcepts.NormRace
import MindFormal.Tools.A709HeldConcepts.RaceEvents
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory A699Shared
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Transfer G09's finite atom exclusion through the proved joint compact
distribution of the normalized original innovations. Infinity is retained. -/
theorem native_norm_no_ties {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    {χ : ℝ} (hχ : 0 < χ) (H : ℝ≥0)
    (hn : ∀ i, ActivityNormHold E a (concept i) χ H)
    (hind : iIndepFun (fun i ↦ apertureNoisePath E a (concept i) hχ H (hn i)) μ)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start)
    (T : Fin (m + 1) → ℝ)
    (hT : ∀ᵐ ω ∂μ, ∀ i, ∀ s ≤ H, target E.observed a s ω (concept i) = T i) :
    ∀ᵐ ω ∂μ, ∀ i j, nativeConceptTimes E a concept H α i ω ≤ H →
      nativeConceptTimes E a concept H α i ω = nativeConceptTimes E a concept H α j ω →
        i = j := by
  let hR := copyBrownian (I := Fin (m + 1))
    (apertureNoise_brownian E a (concept 0) hχ H (hn 0))
    (apertureNoise_measurable E a (concept 0) hχ H (hn 0))
  have he : ∀ᵐ ω ∂μ, ∀ i, nativeActivityPath E a (concept i) H ω =
      heldPath (nativeRate E a) χ H (T i) start
        (apertureNoisePath E a (concept i) hχ H (hn i) ω) :=
    ae_all_iff.mpr fun i ↦ native_held_norm_path E a (concept i) hχ H (hn i)
      (hlo i) (hup i) hs (hstart.mono fun _ h ↦ h i) (T i)
      (hT.mono fun _ h ↦ h i)
  have hl := independent_compact_law
    (fun i ↦ apertureNoise_brownian E a (concept i) hχ H (hn i))
    (fun i ↦ apertureNoise_measurable E a (concept i) hχ H (hn i))
    (fun i ↦ apertureNoise_continuous E a (concept i) hχ H (hn i)) H hind
    (apertureNoise_brownian E a (concept 0) hχ H (hn 0))
    (apertureNoise_measurable E a (concept 0) hχ H (hn 0))
  let clocks : Fin (m + 1) → (Fin (m + 1) → C(Icc (0 : ℝ≥0) H, ℝ)) → ℝ≥0∞ :=
    fun j w ↦ heldClock (nativeRate E a) χ H start α (T j) (w j)
  have hm j : Measurable (clocks j) :=
    (heldClock_measurable (nativeRate E a) χ H start α (T j)).comp (measurable_pi_apply j)
  have hmeas : MeasurableSet {w | ∀ i j, clocks i w ≤ H →
      clocks i w = clocks j w → i = j} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    convert
      (measurableSet_le (hm i) (measurable_const (a := (H : ℝ≥0∞)))).compl.union
        ((measurableSet_eq_fun (hm i) (hm j)).compl.union (MeasurableSet.const (i = j)))
      using 1
    ext w
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
  have hr : ∀ᵐ ω ∂Measure.pi (fun _ : Fin (m + 1) ↦ μ), ∀ i j,
      clocks i (sourcePaths hR H ω) ≤ H →
      clocks i (sourcePaths hR H ω) = clocks j (sourcePaths hR H ω) → i = j :=
    held_race_no_ties hR (E.observed.member a).activity.ν_pos hχ H hs ha T
  have hnature := hl.symm.ae_snd hmeas hr
  filter_upwards [he, hnature] with ω hx ht i j hi hij
  change ∀ i j, clocks i (fun i ↦ apertureNoisePath E a (concept i) hχ H (hn i) ω) ≤ H →
    clocks i (fun i ↦ apertureNoisePath E a (concept i) hχ H (hn i) ω) =
      clocks j (fun i ↦ apertureNoisePath E a (concept i) hχ H (hn i) ω) → i = j at ht
  have hc k : nativeConceptTimes E a concept H α k ω =
      clocks k (fun i ↦ apertureNoisePath E a (concept i) hχ H (hn i) ω) := by
    change compactFirstHit _ _ _ = compactFirstHit _ _ _
    rw [hx k]
  exact ht i j (by rwa [← hc]) (by rwa [← hc, ← hc])

end
end MindFormal.A709HeldConcepts
