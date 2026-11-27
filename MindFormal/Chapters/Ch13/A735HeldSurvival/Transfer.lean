import MindFormal.Run.A735HeldSurvival.Native
import MindFormal.Run.GroupsWorld.CompleteNative
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory
open MindFormal.GroupsWorld
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.12.29, (RT1.7): retained independent noisy-reference raised/lowered survival integrals bound
each native first-winner probability in both directions. `E` is any complete admitted experiment
(EQUATIONS' mind with all writers, values, traces, focus, actions, returns and its original noise),
member `a`, action race (`false`), search slot `k`, deadline `H`. The noisy reference is held on the
same probability space: option `j`'s own held reflected path from rest (`refPath`, target `T j`,
amplitude `ς j > 0` on the offered menu `S`, rate `ν`), driven by independent original sources `R`
with any coupling to the mind. The printed certificate is a measurable event `good` with
`P(good) ≥ 1 - Q` on which the slot's release is eligible at zero, every offered actual qualification
read (the action read less its threshold, `O_j - ω`) is within `err` of the reference less its
requirement, `|O_j - (X_j + ω - b_j)| ≤ err` on `[0, H]`, and no unoffered action (the slot's act,
if any, is offered); `0 ≤ err`
and `err < b_j` on the menu. Then for each offered `i`, with `f^±`, `S^±` RT1.6's density and survival
at requirements `b ± err`:
`∫₀ᴴ fᵢ⁺ ∏_{j∈S, j≠i} Sⱼ⁻ dt - Q ≤ P(the actual first act is i by H) ≤ ∫₀ᴴ fᵢ⁻ ∏_{j∈S, j≠i} Sⱼ⁺ dt + Q`.
No independence of the certificate event and the reference noise is assumed; the native event need
not be measurable (outer measure). Steps: none. -/
@[clause "16.12" 29]
theorem result_16_12_29_L735
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (H : ℝ≥0) (k : ℕ) {R : Fin (N a) → ℝ≥0 → Ω → ℝ} {𝒢 : Filtration ℝ≥0 mΩ}
    (hR : BrownianFiltration μ 𝒢 R) (ν : ℝ≥0) (T ς b : Fin (N a) → ℝ)
    (S : Finset (Fin (N a))) (hς : ∀ j ∈ S, 0 < ς j) {err : ℝ} (herr : 0 ≤ err)
    (hneed : ∀ j ∈ S, err < b j) {good : Set Ω} (hgood : MeasurableSet good) {Q : ℝ}
    (hQ : 1 - Q ≤ μ.real good)
    (released : ∀ ω ∈ good, E.observed.nativeRelease H ω a false k = 0)
    (cert : ∀ ω ∈ good, ∀ t ∈ Icc 0 (H : ℝ), ∀ j ∈ S,
      |E.observed.nativeGuard H ω a false t j - (refPath hR ν T ς j t ω - b j)| ≤ err)
    (offered : ∀ ω ∈ good, ∀ t w,
      (E.observed.nativeSearch H ω a false k).event = some (t, w) → w ∈ S)
    (i : Fin (N a)) (hi : i ∈ S) :
    (∫ t in (0 : ℝ)..H, heldF ν (T i) (ς i) (b i + err) t *
        ∏ j ∈ S.erase i, heldS ν (T j) (ς j) (b j - err) t) - Q ≤
      μ.real {ω | ∃ t, (E.observed.nativeSearch H ω a false k).event = some (t, i)} ∧
    μ.real {ω | ∃ t, (E.observed.nativeSearch H ω a false k).event = some (t, i)} ≤
      (∫ t in (0 : ℝ)..H, heldF ν (T i) (ς i) (b i - err) t *
        ∏ j ∈ S.erase i, heldS ν (T j) (ς j) (b j + err) t) + Q :=
  native_first_bounds E.observed a H k hR ν T ς b S hς herr hneed hgood hQ released cert offered
    i hi

/-- 16.12.30, (RT1.7): retained independent noisy-reference survival products bound native deferral
probability in both directions. Same complete admitted experiment, coupled noisy reference and
printed certificate as 16.12.29 (eligible start, every offered qualification read within `err` of
the reference less its requirement on `[0, H]`, no unoffered action, `P(good) ≥ 1 - Q`,
`0 ≤ err < b_j` on the menu). Then
`∏_{j∈S} Sⱼ⁻(H) - Q ≤ P(no actual act by H) ≤ ∏_{j∈S} Sⱼ⁺(H) + Q`,
with `S^±` RT1.6's survival functions at requirements `b ± err`. The no-act mass is the native
slot's absent event. Steps: none. -/
@[clause "16.12" 30]
theorem result_16_12_30_L735
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (H : ℝ≥0) (k : ℕ) {R : Fin (N a) → ℝ≥0 → Ω → ℝ} {𝒢 : Filtration ℝ≥0 mΩ}
    (hR : BrownianFiltration μ 𝒢 R) (ν : ℝ≥0) (T ς b : Fin (N a) → ℝ)
    (S : Finset (Fin (N a))) (hς : ∀ j ∈ S, 0 < ς j) {err : ℝ} (herr : 0 ≤ err)
    (hneed : ∀ j ∈ S, err < b j) {good : Set Ω} (hgood : MeasurableSet good) {Q : ℝ}
    (hQ : 1 - Q ≤ μ.real good)
    (released : ∀ ω ∈ good, E.observed.nativeRelease H ω a false k = 0)
    (cert : ∀ ω ∈ good, ∀ t ∈ Icc 0 (H : ℝ), ∀ j ∈ S,
      |E.observed.nativeGuard H ω a false t j - (refPath hR ν T ς j t ω - b j)| ≤ err)
    (offered : ∀ ω ∈ good, ∀ t w,
      (E.observed.nativeSearch H ω a false k).event = some (t, w) → w ∈ S) :
    (∏ j ∈ S, heldS ν (T j) (ς j) (b j - err) H) - Q ≤
      μ.real {ω | (E.observed.nativeSearch H ω a false k).event = none} ∧
    μ.real {ω | (E.observed.nativeSearch H ω a false k).event = none} ≤
      (∏ j ∈ S, heldS ν (T j) (ς j) (b j + err) H) + Q :=
  native_defer_bounds E.observed a H k hR ν T ς b S hς herr hneed hgood hQ released cert offered

end
end MindFormal.A735HeldSurvival
