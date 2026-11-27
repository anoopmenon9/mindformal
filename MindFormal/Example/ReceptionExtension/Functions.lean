import MindFormal.Example.ChoicePreparations.CycleFunctions

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set
abbrev Values := Fin 2 → Unit → ℝ
abbrev mass := ChoicePreparations.Cycle.mass

/-- RV1.4–5, in the common coordinates. γ=0 is the base reception. -/
def drive (γ u q : ℝ) (v : Values) : ℝ :=
  (u+q)*(1+Saturation.ratio (mass v)/10)+γ*max (u-2) 0

theorem drive_source (γ u q : ℝ) (v : Values) :
    drive γ u q v=(u+q)*(1+mass v/(10*(1+mass v)))+γ*max (u-2) 0 := by
  unfold drive Saturation.ratio
  have hv : 1+mass v≠0 := by have := ChoicePreparations.Cycle.mass_nonneg v; linarith
  field_simp

theorem drive_local (γ : ℝ) : LocallyLipschitz
    (fun z : ℝ × ℝ × Values ↦ drive γ z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ Saturation.ratio (mass z.2.2)) :=
    ChoicePreparations.Cycle.value_ratio_regular.comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  have hp : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ max (z.1-2) 0) :=
    (LipschitzWith.id.max_const 0).locallyLipschitz.comp (hu.sub (LocallyLipschitz.const 2))
  exact (localLipschitz_real_mul (hu.add hq)
    ((LocallyLipschitz.const 1).add (localLipschitz_real_mul hv
      (LocallyLipschitz.const (10:ℝ)⁻¹)))).add
        (localLipschitz_real_mul (LocallyLipschitz.const γ) hp)

theorem drive_regular (γ : ℝ) : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive γ z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1∈({0,1}:Set ℝ)} :=
  lipschitzOnBalls_of_locallyLipschitz (drive_local γ) _

theorem drive_branch (γ q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive γ z.1 q z.2) {z | 0 ≤ z.1} := by
  apply lipschitzOnBalls_of_locallyLipschitz
  exact (drive_local γ).comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))

theorem drive_bounds {γ u q : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hq : q∈({0,1}:Set ℝ)) (v : Values) :
    0 ≤ drive γ u q v ∧ drive γ u q v ≤ (11/10+γ)*(1+u) := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl  <;>  norm_num
  have hv := Saturation.ratio_bounds (ChoicePreparations.Cycle.mass_nonneg v)
  have hp : 0 ≤ max (u-2) 0 := le_max_right _ _
  have hp' : max (u-2) 0 ≤ u := max_le (by linarith) hu
  have hm := mul_le_mul_of_nonneg_left hp' hγ
  have hh := mul_le_mul_of_nonneg_left hv.2.le (add_nonneg hu hq'.1)
  unfold drive
  constructor
  · exact add_nonneg (mul_nonneg (add_nonneg hu hq'.1) (by linarith [hv.1]))
      (mul_nonneg hγ hp)
  · nlinarith

theorem drive_input_mono {γ : ℝ} (hγ : 0 ≤ γ) {q : ℝ}
    (v : Values) :
    MonotoneOn (fun u ↦ drive γ u q v) (Ici 0) := by
  intro u hu w hw huw
  have hv := (Saturation.ratio_bounds (ChoicePreparations.Cycle.mass_nonneg v)).1
  have hp := mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right huw 2) (le_refl (0:ℝ))) hγ
  unfold drive
  nlinarith

theorem drive_attended (γ u : ℝ) (v : Values) : drive γ u 0 v < drive γ u 1 v := by
  have hv := (Saturation.ratio_bounds (ChoicePreparations.Cycle.mass_nonneg v)).1
  unfold drive
  nlinarith

theorem drive_magnitude_mono (γ : ℝ) {u q : ℝ} (hu : 0 ≤ u)
    (hq : q∈({0,1}:Set ℝ)) (v w : Values) (h : ∀ b t, |v b t| ≤ |w b t|) :
    drive γ u q v ≤ drive γ u q w := by
  have hq' : 0 ≤ q := by rcases hq with rfl | rfl  <;>  norm_num
  have hm : mass v ≤ mass w := add_le_add (h 0 ()) (h 1 ())
  have hr := Saturation.ratio_strictMono.monotoneOn
    (ChoicePreparations.Cycle.mass_nonneg v) (ChoicePreparations.Cycle.mass_nonneg w) hm
  have hh := mul_le_mul_of_nonneg_left hr (add_nonneg hu hq')
  unfold drive
  nlinarith

theorem drive_zero (γ : ℝ) (v : Values) : drive γ 0 0 v=0 := by norm_num [drive]

/-- The extension agrees pointwise on the entire old input range, at
all values and both focus branches, including rare noisy states. -/
theorem drive_old (γ u q : ℝ) (v : Values) (hu : u ≤ 2) :
    drive γ u q v=drive 0 u q v := by
  rw [drive,drive,max_eq_right (sub_nonpos.mpr hu)]
  ring

theorem drive_new (γ : ℝ) (q : ℝ) (v : Values) :
    drive γ (5/2) q v-drive 0 (5/2) q v=γ/2 := by norm_num [drive]; ring

end
end MindFormal.ReceptionExtension
