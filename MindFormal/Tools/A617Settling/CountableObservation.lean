import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.ProjIcc
set_option linter.style.header false

/-! Measurability of a time-indexed map obtained from compatible finite horizons. -/
namespace MindFormal.A617Settling
noncomputable section
open MeasureTheory Set
open scoped NNReal

theorem measurable_horizon_glue {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (F : ℝ≥0 → X → Y)
    (f : (H : ℕ) → X × Icc (0 : ℝ) ((H : ℝ≥0) : ℝ) → Y)
    (hf : ∀ H, Measurable (f H))
    (he : ∀ (H : ℕ) (t : ℝ≥0) (ht : t ≤ (H : ℝ≥0)) (x : X),
      f H (x, ⟨t, t.coe_nonneg, ht⟩) = F t x) :
    Measurable (fun p : X × ℝ≥0 ↦ F p.2 p.1) := by
  let g := fun (H : ℕ) (p : X × ℝ≥0) ↦
    f H (p.1, projIcc 0 ((H : ℝ≥0) : ℝ) (H : ℝ≥0).coe_nonneg p.2)
  have hg H : Measurable (g H) :=
    (hf H).comp (measurable_fst.prodMk
      (continuous_projIcc.measurable.comp (measurable_coe_nnreal_real.comp measurable_snd)))
  have hG : Measurable (fun p : ℕ × (X × ℝ≥0) ↦ g p.1 p.2) :=
    measurable_from_prod_countable_right hg
  have hn : Measurable (fun p : X × ℝ≥0 ↦ ⌈(p.2 : ℝ)⌉₊) :=
    (measurable_coe_nnreal_real.comp measurable_snd).nat_ceil
  convert hG.comp (hn.prodMk measurable_id) using 1
  funext p
  have hceil : p.2 ≤ (⌈(p.2 : ℝ)⌉₊ : ℝ≥0) := by
    exact_mod_cast Nat.le_ceil (p.2 : ℝ)
  have hceilR : (p.2 : ℝ) ≤ ((⌈(p.2 : ℝ)⌉₊ : ℝ≥0) : ℝ) := hceil
  dsimp only [Function.comp_def, g, id_eq]
  rw [projIcc_of_mem _ ⟨p.2.coe_nonneg, hceilR⟩]
  exact (he _ p.2 hceil p.1).symm

end
end MindFormal.A617Settling
