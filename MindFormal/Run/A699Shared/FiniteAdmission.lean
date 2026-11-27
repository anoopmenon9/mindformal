import MindFormal.Run.GroupsWorld.FiniteAdmission
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The literal finite coefficient array in Hilbert--Schmidt coordinates.
The continuous linear conversion changes neither sources nor coefficients. -/
def finiteRowsLinear : (I → J → ℝ) →ₗ[ℝ] HilbertLoading I J where
  toFun a := WithLp.toLp 2 (fun i ↦ ⟨a i, Memℓp.all _⟩)
  map_add' a b := by ext i j; rfl
  map_smul' c a := by ext i j; rfl

def finiteRowsCLM : (I → J → ℝ) →L[ℝ] HilbertLoading I J :=
  ⟨finiteRowsLinear, finiteRowsLinear.continuous_of_finiteDimensional⟩

@[simp] theorem finiteRowsCLM_apply (a : I → J → ℝ) (i : I) (j : J) :
    finiteRowsCLM a i j = a i j := rfl

def finiteRowLinear : (J → ℝ) →ₗ[ℝ] HilbertRow J where
  toFun a := ⟨a, Memℓp.all _⟩
  map_add' a b := by ext j; rfl
  map_smul' c a := by ext j; rfl

def finiteRowCLM : (J → ℝ) →L[ℝ] HilbertRow J :=
  ⟨finiteRowLinear, finiteRowLinear.continuous_of_finiteDimensional⟩

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

set_option maxHeartbeats 800000 in
-- The finite-array and Hilbert loading norm instances require extra elaboration.
/-- G01 admission adapter. Takes exactly finite-source primitive C1/C2/C3
admission, including arbitrary state/input/mode-dependent coefficient arrays.
Provides the original-source Hilbert--Schmidt admission required by the
installed strong reflected construction. All norm, growth and Lipschitz
conditions are derived by finite-dimensional linear conversion; no constant
loading, extra physical cap, solver or successful path is supplied. Sol uses
this adapter before constructing the primitive causal world continuation. -/
def hsAdmissionOfFinite {E : EquationInstance N n V Λ J} (hE : InstanceAdmission E) :
    HSInstanceAdmission E where
  toDeterministicAdmission := deterministicAdmissionOfFinite hE
  rows := fun z ↦ finiteRowsCLM (E.amplitude z)
  coordinate _ _ _ := rfl
  amplitude_lipschitz := by
    intro R hR
    obtain ⟨K, hK⟩ := hE.amplitude_lipschitz R hR
    let L := finiteRowsCLM (I := CoordinateIndex (Fin N) n V Λ) (J := J)
    exact ⟨‖L‖₊ * K, L.lipschitzWith.comp_lipschitzOnWith hK⟩
  amplitude_growth := by
    obtain ⟨K, hK, hb⟩ := hE.amplitude_growth
    refine ⟨‖finiteRowsCLM (I := CoordinateIndex (Fin N) n V Λ) (J := J)‖ * K,
      mul_nonneg (norm_nonneg _) hK, fun z hz ↦ ?_⟩
    let L := finiteRowsCLM (I := CoordinateIndex (Fin N) n V Λ) (J := J)
    change ‖L (E.amplitude z)‖ ≤ ‖L‖ * K * (1 + ‖z‖)
    exact (L.le_opNorm _).trans (by
      calc
        ‖L‖ * ‖E.amplitude z‖ ≤ ‖L‖ * (K * (1 + ‖z‖)) :=
          mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)
        _ = _ := by ring)
  activity_amplitude_bounded := by
    obtain ⟨K, hb⟩ := hE.activity_amplitude_bounded
    refine ⟨‖finiteRowCLM (J := J)‖ * K, fun z hz i ↦ ?_⟩
    change ‖finiteRowCLM (E.amplitude z (.inr (.inl i)))‖ ≤ _
    exact (finiteRowCLM.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb z hz i) (norm_nonneg _))
  activity_noise_present := hE.activity_noise_present
  relation_noise_present := hE.relation_noise_present
  value_noise_present := hE.value_noise_present
  trace_noise_zero := hE.trace_noise_zero

end
end MindFormal.A699Shared
