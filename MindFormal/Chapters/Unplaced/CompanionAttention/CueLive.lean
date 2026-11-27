/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.LatencyStatistics
import MindTag

/-! Live cue comparisons. The three reference targets are exactly (14.1).
Each latency is tied to the first literal V record; its response interval
is proved from the full changing target and original activity innovation,
not supplied as a latency premise. The result holds for arbitrary native
histories meeting these budgets, hence in particular the learned-cue
histories whose native IV pulse supplies the stated target envelopes. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Fin 3 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def cueTarget (K a b h g : ℝ) : Fin 3 → ℝ :=
  ![(a + h) / (K + a + b + h) - g,
    a / (K + a + b) - g, a / (K + a + b + h) - g]

/-- 02.14.2, ORDER L866. Three complete native experiments with the
reference targets (14.1), full finite-run target and original-noise
budgets, actual first-V latency reads, nonnegative square-integrable
latencies and the separated (13.9) mean intervals have strictly ordered
mean response times. This implication includes the printed matched
learned-cue routes and covering native IV pulse. All II/III/D4 writers,
the common pool, causal world and both clocks stay live. The interval
separation is required even when the reference cue targets are ordered. -/
@[clause "02.14" 2]
theorem result_02_14_2_L866 (a : A) (H : ℝ≥0) (i : Fin 3 → Fin (N a))
    (K load empty h g : ℝ) (z : Fin 3 → ℝ)
    (e₀ dT b ε : ℝ) (G : Fin 3 → Set Ω)
    (C : ∀ s, LiveDetection (E s) a H (i s)
      (cueTarget K load empty h g s) (z s) e₀ dT b (G s) ε)
    (RT : Fin 3 → Ω → ℝ) (hRT : ∀ s, NativeLatencyRead (E s) a (RT s))
    (M : Fin 3 → ℝ) (hM : ∀ s, 0 ≤ M s)
    (hf : ∀ s, MemLp (RT s) 2 μ) (h0 : ∀ s, 0 ≤ᵐ[μ] RT s)
    (hsecond : ∀ s, (∫ ω, RT s ω ^ 2 ∂μ) ≤ M s ^ 2)
    (hVN : detectionUpper (E 0) a (cueTarget K load empty h g 0) (z 0) e₀ dT b +
      M 0 * Real.sqrt ε <
      detectionLower (E 1) a (cueTarget K load empty h g 1) (z 1) e₀ dT b * (1 - ε))
    (hNI : detectionUpper (E 1) a (cueTarget K load empty h g 1) (z 1) e₀ dT b +
      M 1 * Real.sqrt ε <
      detectionLower (E 2) a (cueTarget K load empty h g 2) (z 2) e₀ dT b * (1 - ε)) :
    (∫ ω, RT 0 ω ∂μ) < (∫ ω, RT 1 ω ∂μ) ∧
      (∫ ω, RT 1 ω ∂μ) < (∫ ω, RT 2 ω ∂μ) := by
  have hb (s : Fin 3) := native_latency_mean_bounds (E s) a H (i s)
    (cueTarget K load empty h g s) (z s) e₀ dT b ε (M s) (G s) (C s)
    (RT s) (hRT s) (hf s) (h0 s) (hM s) (hsecond s)
  exact ⟨(hb 0).2.trans_lt (hVN.trans_le (hb 1).1),
    (hb 1).2.trans_lt (hNI.trans_le (hb 2).1)⟩

/-- 02.14.3, ORDER L866. For three complete native experiments with
the reference targets (14.1), printed finite-run and response-release
certificates with failure probability below one half, literal first-V
latency reads and strictly separated possible response intervals,
every choice of their two-sided medians is strictly ordered. This
includes nonunique medians and the printed learned-cue histories.
The full target and original innovation determine the good intervals;
neither the median intervals nor the latency order is supplied. -/
@[clause "02.14" 3]
theorem result_02_14_3_L866 (a : A) (H : ℝ≥0) (i : Fin 3 → Fin (N a))
    (K load empty h g : ℝ) (z : Fin 3 → ℝ)
    (e₀ dT b ε : ℝ) (G : Fin 3 → Set Ω)
    (C : ∀ s, LiveDetection (E s) a H (i s)
      (cueTarget K load empty h g s) (z s) e₀ dT b (G s) ε)
    (RT : Fin 3 → Ω → ℝ) (hRT : ∀ s, NativeLatencyRead (E s) a (RT s))
    (m : Fin 3 → ℝ)
    (hbelow : ∀ s, 1 / 2 ≤ μ.real {ω | RT s ω ≤ m s})
    (habove : ∀ s, 1 / 2 ≤ μ.real {ω | m s ≤ RT s ω})
    (hVN : detectionUpper (E 0) a (cueTarget K load empty h g 0) (z 0) e₀ dT b <
      detectionLower (E 1) a (cueTarget K load empty h g 1) (z 1) e₀ dT b)
    (hNI : detectionUpper (E 1) a (cueTarget K load empty h g 1) (z 1) e₀ dT b <
      detectionLower (E 2) a (cueTarget K load empty h g 2) (z 2) e₀ dT b) :
    m 0 < m 1 ∧ m 1 < m 2 := by
  have hb (s : Fin 3) := native_latency_median_bounds (E s) a H (i s)
    (cueTarget K load empty h g s) (z s) e₀ dT b ε (G s) (C s)
    (RT s) (hRT s) (m s) (hbelow s) (habove s)
  exact ⟨(hb 0).2.trans_lt (hVN.trans_le (hb 1).1),
    (hb 1).2.trans_lt (hNI.trans_le (hb 2).1)⟩

end
end MindFormal.CompanionAttention
