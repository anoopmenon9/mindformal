import MindFormal.Tools.LocalNoise
import Mathlib
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set
open scoped NNReal BigOperators

abbrev Values := Fin 2 → Unit → ℝ

theorem multiply_locallyLipschitz {E : Type*} [PseudoMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun z ↦ f z*g z) :=
  (show ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1*z.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

def salience (L : ℝ) (v : Values) : ℝ := min |v 0 ()| L
def drive (ε L u q : ℝ) (v : Values) : ℝ := u*(ε+salience L v)+q/8
def noiseBump (R u : ℝ) : ℝ := max (1-2*|u/R-1|) 0
def activityNoise (R quiet on u : ℝ) : ℝ := quiet+(on-quiet)*noiseBump R u

theorem abs_lipschitz : LipschitzWith 1 (abs : ℝ → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

theorem salience_bounds {L : ℝ} (hL : 0 ≤ L) (v : Values) :
    0 ≤ salience L v ∧ salience L v ≤ L :=
  ⟨le_min (abs_nonneg _) hL,min_le_right _ _⟩

theorem salience_lipschitz (L : ℝ) : LipschitzWith 1 (salience L) := by
  have hv : LipschitzWith 1 (fun v : Values ↦ v 0 ()) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Pi.sub_apply] using
      (norm_le_pi_norm ((v-w) 0) ()).trans (norm_le_pi_norm (v-w) 0)
  change LipschitzWith 1 (fun v : Values ↦ min |v 0 ()| L)
  simpa only [one_mul,Function.comp_apply] using (abs_lipschitz.comp hv).min_const L

theorem salience_mono (L : ℝ) (v w : Values)
    (h : ∀ b t, |v b t| ≤ |w b t|) : salience L v ≤ salience L w :=
  min_le_min (h 0 ()) le_rfl

theorem drive_bounds {ε L u q : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ)) (v : Values) :
    0 ≤ drive ε L u q v ∧ drive ε L u q v ≤ u*(ε+L)+1/8 := by
  have hs := salience_bounds hL v
  have hq0 : 0 ≤ q := by
    rcases hq with rfl|hq
    · norm_num
    · rw [hq]; norm_num
  have hq1 : q ≤ 1 := by
    rcases hq with rfl|hq
    · norm_num
    · rw [hq]
  have hs0 := hs.1
  unfold drive
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left hs.2 hu]

theorem drive_locallyLipschitz (ε L : ℝ) :
    LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ drive ε L z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ salience L z.2.2) :=
    (salience_lipschitz L).locallyLipschitz.comp
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  convert (multiply_locallyLipschitz hu ((LocallyLipschitz.const ε).add hv)).add
    (multiply_locallyLipschitz (LocallyLipschitz.const (1/8 : ℝ)) hq) using 1
  ext z
  dsimp only [drive]
  ring

theorem drive_branch_locallyLipschitz (ε L q : ℝ) :
    LocallyLipschitz (fun z : ℝ × Values ↦ drive ε L z.1 q z.2) := by
  have hv : LocallyLipschitz (fun z : ℝ × Values ↦ salience L z.2) :=
    (salience_lipschitz L).locallyLipschitz.comp
    LipschitzWith.prod_snd.locallyLipschitz
  exact (multiply_locallyLipschitz LipschitzWith.prod_fst.locallyLipschitz
    ((LocallyLipschitz.const ε).add hv)).add (LocallyLipschitz.const (q/8))

theorem noiseBump_bounds (R u : ℝ) : 0 ≤ noiseBump R u ∧ noiseBump R u ≤ 1 := by
  exact ⟨le_max_right _ _,max_le (by linarith [abs_nonneg (u/R-1)]) zero_le_one⟩

theorem activityNoise_bounds {R quiet on u : ℝ} (h : quiet ≤ on) :
    quiet ≤ activityNoise R quiet on u ∧ activityNoise R quiet on u ≤ on := by
  have hb := noiseBump_bounds R u
  dsimp only [activityNoise]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) hb.1,
    mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr h)]

theorem activityNoise_locallyLipschitz (R quiet on : ℝ) :
    LocallyLipschitz (activityNoise R quiet on) := by
  have hf : LocallyLipschitz (fun u : ℝ ↦ u/R-1) :=
    (multiply_locallyLipschitz LocallyLipschitz.id (LocallyLipschitz.const R⁻¹)).sub
      (LocallyLipschitz.const 1)
  have ha := abs_lipschitz.locallyLipschitz.comp hf
  have hb := ((LocallyLipschitz.const 1).sub
    (multiply_locallyLipschitz (LocallyLipschitz.const 2) ha)).max (LocallyLipschitz.const 0)
  exact (LocallyLipschitz.const quiet).add
    (multiply_locallyLipschitz (LocallyLipschitz.const (on-quiet)) hb)

theorem activityNoise_on {R : ℝ} (hR : R ≠ 0) (quiet on : ℝ) :
    activityNoise R quiet on R=on := by simp [activityNoise,noiseBump,hR]

theorem activityNoise_quiet_low {R u : ℝ} (hR : 0 < R) (hu : u ≤ R / 2)
    (quiet on : ℝ) : activityNoise R quiet on u=quiet := by
  have hratio : u/R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
  have ha : |u/R-1|=1-u/R := by rw [abs_of_nonpos (by linarith)]; ring
  simp only [activityNoise,noiseBump,ha,max_eq_right (by linarith : 1-2*(1-u/R) ≤ 0),
    mul_zero,add_zero]

theorem activityNoise_quiet_high {R u : ℝ} (hR : 0 < R) (hu : 2 * R ≤ u)
    (quiet on : ℝ) : activityNoise R quiet on u=quiet := by
  have hratio : 2 ≤ u/R := (le_div_iff₀ hR).mpr hu
  have ha : |u/R-1|=u/R-1 := abs_of_nonneg (by linarith)
  simp only [activityNoise,noiseBump,ha,max_eq_right (by linarith : 1-2*(u/R-1) ≤ 0),
    mul_zero,add_zero]

end
end MindFormal.A617Judgment.SupportLearning
