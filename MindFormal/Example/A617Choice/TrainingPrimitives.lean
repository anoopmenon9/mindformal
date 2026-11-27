import MindFormal.Example.PageFamily
import MindFormal.Example.A617Choice.Primitives

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ

/-- Literal RT1.8 received-input drive and bounded surprise gain. -/
def drive (ε₀ L εF u q : ℝ) (v : Values) : ℝ :=
  u * (ε₀ + min |v 0 ()| L) + εF * q

def gain (m εM : ℝ) (z : Unit → Fin 2 → ℝ) : ℝ :=
  m * (1 + εM * Saturation.ratio (z () 0 + z () 1))

private theorem abs_lipschitz : LipschitzWith 1 (fun x : ℝ ↦ |x|) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le x y

theorem drive_joint_regular (ε₀ L εF : ℝ) :
    LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ drive ε₀ L εF z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ min |z.2.2 0 ()| L) :=
    (abs_lipschitz.comp ((LipschitzWith.eval ()).comp ((LipschitzWith.eval 0).comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd)))).locallyLipschitz.min_const L
  exact (localLipschitz_real_mul hu ((LocallyLipschitz.const ε₀).add hv)).add
    (localLipschitz_real_mul (LocallyLipschitz.const εF) hq)

theorem drive_branch_regular (ε₀ L εF q : ℝ) :
    LocallyLipschitz (fun z : ℝ × Values ↦ drive ε₀ L εF z.1 q z.2) := by
  have h : LocallyLipschitz (fun z : ℝ × Values ↦ (z.1, q, z.2)) :=
    LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz)
  exact (drive_joint_regular ε₀ L εF).comp h

theorem drive_bounds {ε₀ L εF u q : ℝ} (hL : 0 ≤ L)
    (hF : 0 ≤ εF) (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ)) (v : Values) :
    u * ε₀ ≤ drive ε₀ L εF u q v ∧ drive ε₀ L εF u q v ≤ u * (ε₀ + L) + εF := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | h <;> simp_all
  have hc : 0 ≤ min |v 0 ()| L := le_min (abs_nonneg _) hL
  have hcu := min_le_right |v 0 ()| L
  dsimp [drive]
  constructor <;> nlinarith [mul_nonneg hu hc,
    mul_le_mul_of_nonneg_left hcu hu, mul_nonneg hF hq'.1,
    mul_le_mul_of_nonneg_left hq'.2 hF]

theorem drive_input_monotone {ε₀ L : ℝ} (he : 0 ≤ ε₀) (hL : 0 ≤ L)
    (εF q : ℝ) (v : Values) : Monotone (fun u ↦ drive ε₀ L εF u q v) := by
  intro u w huw
  have h := mul_le_mul_of_nonneg_right huw
    (add_nonneg he (le_min (abs_nonneg (v 0 ())) hL))
  dsimp [drive]
  linarith

theorem drive_focus (ε₀ L εF u : ℝ) (v : Values) :
    drive ε₀ L εF u 1 v - drive ε₀ L εF u 0 v = εF := by simp [drive]

theorem drive_magnitude_monotone {u : ℝ} (hu : 0 ≤ u) (ε₀ L εF q : ℝ)
    (v w : Values) (h : ∀ b t, |v b t| ≤ |w b t|) :
    drive ε₀ L εF u q v ≤ drive ε₀ L εF u q w := by
  have hh : min |v 0 ()| L ≤ min |w 0 ()| L := min_le_min (h 0 ()) le_rfl
  have hp := mul_le_mul_of_nonneg_left hh hu
  dsimp [drive]
  nlinarith

theorem drive_affine {L : ℝ} {v : Values} (h0 : 0 ≤ v 0 ()) (hL : v 0 () ≤ L)
    (ε₀ εF u q : ℝ) : drive ε₀ L εF u q v = u * (ε₀ + v 0 ()) + εF * q := by
  simp only [drive, abs_of_nonneg h0, min_eq_left hL]

private theorem balls_of_extension {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  exact ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [he hx.1, he hy.1]
    exact hK.dist_le_mul x hx y hy⟩

theorem gain_regular (m εM : ℝ) : LipschitzOnBalls (gain m εM) {z | 0 ≤ z} := by
  have hz : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦ z () 0 + z () 1) :=
    ((LipschitzWith.eval 0).comp (LipschitzWith.eval ())).locallyLipschitz.add
      ((LipschitzWith.eval 1).comp (LipschitzWith.eval ())).locallyLipschitz
  have hp := (LipschitzWith.id.max_const 0).locallyLipschitz
  have hr : LocallyLipschitz (fun x : ℝ ↦ Saturation.ratio (max x 0)) :=
    localLipschitz_real_mul hp
      (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hp)
        (fun x ↦ ne_of_gt (by positivity)))
  apply balls_of_extension (localLipschitz_real_mul (LocallyLipschitz.const m)
    ((LocallyLipschitz.const 1).add
      (localLipschitz_real_mul (LocallyLipschitz.const εM) (hr.comp hz))))
  intro z h
  simp only [gain, Function.comp_def, max_eq_left (add_nonneg (h () 0) (h () 1))]

theorem gain_bounds {m εM : ℝ} (hm : 0 < m) (hM : 0 ≤ εM)
    (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    m ≤ gain m εM z ∧ gain m εM z ≤ m * (1 + εM) := by
  have h := Saturation.ratio_bounds (add_nonneg (hz () 0) (hz () 1))
  dsimp [gain]
  constructor <;> nlinarith [mul_nonneg hM h.1,
    mul_le_mul_of_nonneg_left h.2.le hM]

theorem gain_monotone {m εM : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ εM) :
    MonotoneOn (gain m εM) {z | 0 ≤ z} := by
  intro z hz w hw hzw
  have hh := Saturation.ratio_strictMono.monotoneOn
    (add_nonneg (hz () 0) (hz () 1)) (add_nonneg (hw () 0) (hw () 1))
    (add_le_add (hzw () 0) (hzw () 1))
  have hs := mul_le_mul_of_nonneg_left hh hM
  exact mul_le_mul_of_nonneg_left (show
    1 + εM * Saturation.ratio (z () 0 + z () 1) ≤
      1 + εM * Saturation.ratio (w () 0 + w () 1) by linarith) hm

theorem gain_nonconstant {m εM : ℝ} (hm : 0 < m) (hM : 0 < εM) :
    gain m εM 0 < gain m εM (fun _ _ ↦ 1) := by
  norm_num [gain, Saturation.ratio]
  nlinarith [mul_pos hm hM]

end
end MindFormal.A617Choice.TrainingFamily
