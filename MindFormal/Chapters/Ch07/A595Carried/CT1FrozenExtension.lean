import MindFormal.Chapters.Ch07.A595Carried.CT1ProbeInnovation
import Mathlib.Topology.MetricSpace.Lipschitz

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal

variable {N : ℕ}

def frozenExtension (x : Fin N → ℝ → ℝ) (t : ℝ) (i : Fin N) : ℝ := x i (max t 0)

namespace FrozenSolution
variable {W : Bank N} {x : Fin N → ℝ → ℝ} (hx : FrozenSolution W x)
include hx

omit hx in
theorem extension_eq {t : ℝ} (ht : 0 ≤ t) (i : Fin N) : frozenExtension x t i=x i t := by
  simp only [frozenExtension,max_eq_left ht]

theorem extension_lipschitz (h₀ : ∀ i,x i 0 ≤ 1) (i : Fin N) :
    LipschitzWith 1 (fun t ↦ frozenExtension x t i) := by
  have hd : ∀ t ∈ Ici (0 : ℝ),HasDerivWithinAt (x i)
      (frozenTarget W (fun j ↦ x j t) i-x i t) (Ici 0) t := by
    intro t ht
    by_cases ht0 : t=0
    · subst t
      exact hx.right i 0 le_rfl
    · exact (hx.inner i t (lt_of_le_of_ne ht (Ne.symm ht0))).hasDerivWithinAt
  have hl : LipschitzOnWith 1 (x i) (Ici 0) :=
    (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd (fun t ht ↦ by
      change |frozenTarget W (fun j ↦ x j t) i-x i t| ≤ 1
      rw [abs_le]
      have hT := frozenTarget_bounds W (fun j ↦ x j t) i
      have hu := hx.unit h₀ i ht
      constructor <;> linarith [hT.1,hT.2,hu.1,hu.2])
  intro s t
  have hb := hl (le_max_right s 0) (le_max_right t 0)
  have hm := ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max_const (0 : ℝ)) s t
  simp only [ENNReal.coe_one,one_mul,id_eq] at hb hm
  simpa only [ENNReal.coe_one,one_mul,frozenExtension] using hb.trans hm

theorem extension_unit (h₀ : ∀ i,x i 0 ≤ 1) (t : ℝ) (i : Fin N) :
    frozenExtension x t i ∈ Icc 0 1 := hx.unit h₀ i (le_max_right t 0)

theorem extension_equation {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    frozenExtension x t i=frozenExtension x 0 i+
      ∫ s in (0 : ℝ)..t,frozenTarget W (frozenExtension x s) i-frozenExtension x s i := by
  rw [extension_eq ht,extension_eq le_rfl,hx.equation i ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  have he : frozenExtension x s=fun j ↦ x j s := funext (extension_eq hs.1)
  dsimp only
  rw [he]

/-- The complete probe carries its entering rows, traces and values.
Only the comparison activity uses a frozen bank; the native reference
bank is integrated by both writers from the actual preparation endpoint. -/
theorem controlled_probe (P : Parameters) (H : ℝ≥0) (S : PhysicalState N 1 Unit Unit)
    (h₀ : ∀ i,x i 0 ≤ 1) (hs : ∀ i,mindActivity S.val i=x i 0)
    (hv : ∀ i b a,mindValue S.val i b a=0) :
    Nonempty (ControlledBank P H S (frozenExtension x) (fun _ ↦ 0)) := by
  apply controlled_bank P H S (frozenExtension x) (fun _ ↦ 0)
    (continuous_pi fun i ↦ (hx.extension_lipschitz h₀ i).continuous) continuous_const
    (fun i ↦ (hx.extension_lipschitz h₀ i).lipschitzOnWith.absolutelyContinuousOnInterval)
  · intro i
    rw [extension_eq le_rfl,hs]
  · intro t _ i
    exact hx.extension_unit h₀ t i
  · exact hv

end FrozenSolution
end
end MindFormal.A595Carried.CT1
