import MindFormal.Example.ResponsiveSearch.Paths
import MindFormal.Example.ResponsiveSearch.Worlds

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The two strict gain directions use the source's nonconstant two-coordinate
saturation. No gain is replaced by a scalar constant in either writer. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set
open scoped BigOperators

/-- The pre-return residual is strictly inside (-2,2), on the refined source box. -/
theorem pre_residual_lt_two (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 223/1000) (b : Fin 2) :
    |assembledResidual (mind χ a).drift (presentation 0) s () b| < 2 := by
  rw [residual_eq χ a s ⟨fun i ↦ (hx i).1,fun i _ ↦ (hr i).1⟩]
  have hh := TaskPreparations.sum_bound
    (fun i ↦ (mindActivity s i-2*mindTrace s i ())*mindValue s i b ())
    (A := 446/1000) (fun i ↦ by
      have ht : |mindActivity s i-2*mindTrace s i ()| ≤ 2 :=
        abs_le.mpr ⟨by linarith [(hx i).1,(hr i).2],by linarith [(hx i).2,(hr i).1]⟩
      rw [abs_mul]
      have he := mul_le_mul ht (hv i b) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      linarith)
  have he := abs_add_le ((1:ℝ)/100)
    (∑ i, (mindActivity s i-2*mindTrace s i ())*mindValue s i b ())
  norm_num [presentation] at hh he ⊢
  linarith

/-- The additive return changes exactly one delivery coordinate by four. -/
theorem additive_residual (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hs : PhysicalMindState s) (useful : Bool) (b : Fin 2) :
    assembledResidual (mind χ a).drift (presentation (if useful then 1 else 2)) s () b =
      assembledResidual (mind χ a).drift (presentation 0) s () b+
        (if b = (if useful then 0 else 1) then 4 else 0) := by
  rw [residual_eq χ a s hs,residual_eq χ a s hs]
  cases useful <;> fin_cases b <;> norm_num [presentation] <;> ring

/-- Four added to a number of magnitude below two strictly increases its magnitude. -/
theorem abs_add_four {z : ℝ} (hz : |z| < 2) : |z| < |z+4| := by
  have hh := abs_lt.mp hz
  rw [abs_of_pos (by linarith : 0 < z+4)]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- SR15, additive-return gain sign at the continuous switch state, for either returned port. -/
theorem additive_gain (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 223/1000) (useful : Bool) :
    (mind χ a).gain (fun t b ↦ |assembledResidual (mind χ a).drift (presentation 0) s t b|) <
    (mind χ a).gain (fun t b ↦
      |assembledResidual (mind χ a).drift (presentation (if useful then 1 else 2)) s t b|) := by
  have hs : PhysicalMindState s := ⟨fun i ↦ (hx i).1,fun i _ ↦ (hr i).1⟩
  rw [show (mind χ a).gain = gain from rfl]
  apply gain_strict (if useful then 0 else 1)
  · simp only [abs_abs,additive_residual χ a s hs,ite_true]
    exact abs_add_four (pre_residual_lt_two χ a s hx hr hv _)
  · intro b hb
    simp only [abs_abs,additive_residual χ a s hs,ite_eq_right hb,add_zero]

/-- Difference of the two source saturations; it is strictly increasing on [0,.49]. -/
def switchBalance (z : ℝ) : ℝ := Saturation.ratio z-Saturation.ratio (4-z)

theorem switchBalance_strict : StrictMonoOn switchBalance (Icc (0:ℝ) (49/100)) := by
  intro x hx y hy hxy
  have h1 := Saturation.ratio_strictMono hx.1 hy.1 hxy
  have h2 := Saturation.ratio_strictMono (show 0 ≤ 4-y by linarith [hy.2])
    (show 0 ≤ 4-x by linarith [hx.2]) (by linarith : 4-y < 4-x)
  dsimp [switchBalance]
  linarith

/-- The source loss switch decreases the SAME two-coordinate gain when its
strict offset order is proved. These are local algebra premises, not path certificates. -/
theorem loss_gain_of_offsets {c0 c1 : ℝ} (h0 : 0 < c0) (h01 : c0 < c1) (h1 : c1 < 49/100) :
    gain (fun _ ↦ ![-c0,4-c1]) < gain (fun _ ↦ ![4-c0,-c1]) := by
  have hb := switchBalance_strict ⟨h0.le,by linarith⟩ ⟨by linarith,h1.le⟩ h01
  have hp : 0 ≤ 4-c0 := by linarith
  have hp' : 0 ≤ 4-c1 := by linarith
  simp only [gain,Matrix.cons_val_zero,Matrix.cons_val_one,
    Saturation.magnitude,abs_neg,abs_of_pos h0,abs_of_pos (h0.trans h01),
    abs_of_nonneg hp,abs_of_nonneg hp']
  dsimp only [switchBalance] at hb
  linarith

end
end MindFormal.ResponsiveSearch
