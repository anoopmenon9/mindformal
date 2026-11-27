import MindFormal.Run.A709HeldConcepts.ApertureActivity
import MindFormal.Tools.A709HeldConcepts.IndependentReference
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

def nativeRaceMass {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    (H : ℝ≥0) (α : ℝ) (priority : Fin (m + 1) → Fin m → Bool) (i : Fin (m + 1)) : ℝ :=
  μ.real (raceEvent (nativeConceptTimes E a concept H α)
    (nativeConceptTimes E a concept H α) i H (priority i))

/-- Actual finite native race masses equal G09's masses. Independence
is imposed only on the normalized original innovation paths on [0,H].
No independence of their artificial later extensions is used. -/
theorem native_norm_race_mass {m : ℕ} (a : A) (concept : Fin (m + 1) → Fin (N a))
    {χ : ℝ} (hχ : 0 < χ) (H : ℝ≥0)
    (hn : ∀ i, ActivityNormHold E a (concept i) χ H)
    (hind : iIndepFun (fun i ↦ apertureNoisePath E a (concept i) hχ H (hn i)) μ)
    (hlo : ∀ i, (E.normal.range a).lower (.inr (.inl (concept i))) = some 0)
    (hup : ∀ i, (E.normal.range a).upper (.inr (.inl (concept i))) = none)
    {start α : ℝ} (hs : 0 ≤ start) (ha : start < α)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, activity E.observed a 0 ω (concept i) = start)
    (T : Fin (m + 1) → ℝ)
    (hT : ∀ᵐ ω ∂μ, ∀ i, ∀ s ≤ H, target E.observed a s ω (concept i) = T i) :
    let hR := copyBrownian (I := Fin (m + 1))
      (apertureNoise_brownian E a (concept 0) hχ H (hn 0))
      (apertureNoise_measurable E a (concept 0) hχ H (hn 0))
    ∀ priority i, nativeRaceMass E a concept H α priority i =
      heldRaceProbability hR (nativeRate E a) χ H start α T i := by
  intro hR priority i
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
  have hp := congrArg ENNReal.toReal (hl.measure_mem_eq
    (raceEvent_measurable clocks clocks hm hm i H (priority i)))
  rw [← held_priority_mass hR (show 0 < nativeRate E a from
    (E.observed.member a).activity.ν_pos) hχ H hs ha T i (priority i)]
  apply Eq.trans _ hp
  apply congrArg ENNReal.toReal (measure_congr _)
  filter_upwards [he] with ω hω
  have ht j : nativeConceptTimes E a concept H α j ω =
      clocks j (fun i ↦ apertureNoisePath E a (concept i) hχ H (hn i) ω) := by
    change compactFirstHit _ _ _ = compactFirstHit _ _ _
    rw [hω j]
  simp only [raceEvent, mem_ofPred_eq, mem_preimage, ht, apertureNoisePath]

end
end MindFormal.A709HeldConcepts
