import MindFormal.Example.UnconfinedLearning.Primitives
import MindFormal.Example.PageFamily
set_option linter.style.header false

/-! ST6/ST13 primitive analysis. Both moving value magnitudes and both
nonnegative surprise errors remain in these exact source formulas. -/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set
open scoped NNReal BigOperators

abbrev Values := Fin 2 → Unit → ℝ

def squareSat (x : ℝ) : ℝ := x^2 / (1+x^2)

theorem squareSat_bounds (x : ℝ) : 0 ≤ squareSat x ∧ squareSat x < 1 :=
  Saturation.ratio_bounds (sq_nonneg x)

theorem squareSat_abs_mono {x y : ℝ} (h : |x| ≤ |y|) :
    squareSat x ≤ squareSat y := by
  apply Saturation.ratio_strictMono.monotoneOn (sq_nonneg x) (sq_nonneg y)
  nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]

theorem squareSat_regular : LocallyLipschitz squareSat := by
  have h : ContDiff ℝ 1 squareSat := by
    unfold squareSat
    fun_prop (disch := intro x; exact ne_of_gt (by positivity : 0 < 1+x^2))
  exact h.locallyLipschitz

/-- An extension only for regularity on the physical half-line. -/
theorem ratio_positive_regular : LocallyLipschitz (fun x : ℝ ↦
    max x 0 / (1+max x 0)) := by
  have hp := (LipschitzWith.id.max_const 0).locallyLipschitz
  exact localLipschitz_real_mul hp
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hp)
      (fun _ ↦ ne_of_gt (by positivity)))

theorem physical_balls_of_extension {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  exact ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [he hx.1, he hy.1]; exact hK.dist_le_mul x hx y hy⟩

theorem drive_regular : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)} := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      squareSat (z.2.2 b ())) := squareSat_regular.comp
    ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  apply physical_balls_of_extension
    (localLipschitz_real_mul ((ratio_positive_regular.comp hu).add hq)
      ((LocallyLipschitz.const 1).add (localLipschitz_real_mul
        (LocallyLipschitz.const (1/4)) ((hv 0).add (hv 1)))))
  intro z hz
  simp only [drive, Fin.sum_univ_two, squareSat, Function.comp_def, max_eq_left hz.1]

theorem drive_branch_regular (q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive z.1 q z.2) {z | 0 ≤ z.1} := by
  have hu : LocallyLipschitz (fun z : ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × Values ↦
      squareSat (z.2 b ())) := squareSat_regular.comp
    ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
      LipschitzWith.prod_snd)).locallyLipschitz
  apply physical_balls_of_extension
    (localLipschitz_real_mul ((ratio_positive_regular.comp hu).add (LocallyLipschitz.const q))
      ((LocallyLipschitz.const 1).add (localLipschitz_real_mul
        (LocallyLipschitz.const (1/4)) ((hv 0).add (hv 1)))))
  intro z hz
  simp only [drive, Fin.sum_univ_two, squareSat, Function.comp_def,
    max_eq_left (show 0 ≤ z.1 from hz)]

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (v : Values) : 0 ≤ drive u q v ∧ drive u q v ≤ 3 := by
  have hr := Saturation.ratio_bounds hu
  have h0 := squareSat_bounds (v 0 ())
  have h1 := squareSat_bounds (v 1 ())
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  simp only [drive, Fin.sum_univ_two]
  change 0 ≤ (u/(1+u)+q)*(1+1/4*(squareSat (v 0 ())+squareSat (v 1 ()))) ∧
    (u/(1+u)+q)*(1+1/4*(squareSat (v 0 ())+squareSat (v 1 ()))) ≤ 3
  change 0 ≤ u/(1+u) ∧ u/(1+u) < 1 at hr
  constructor
  · exact mul_nonneg (add_nonneg hr.1 hq'.1) (by linarith)
  · nlinarith [mul_le_mul (show u/(1+u)+q ≤ 2 by linarith)
      (show 1+1/4*(squareSat (v 0 ())+squareSat (v 1 ())) ≤ 3/2 by linarith)
      (show 0 ≤ 1+1/4*(squareSat (v 0 ())+squareSat (v 1 ())) by linarith)
      (by norm_num : (0:ℝ) ≤ 2)]

theorem drive_magnitude_mono {u q : ℝ} (hu : 0 ≤ u)
    (hq : q ∈ ({0,1} : Set ℝ)) (v w : Values)
    (h : ∀ b t, |v b t| ≤ |w b t|) : drive u q v ≤ drive u q w := by
  have hq' : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
  have hs : (∑ b, squareSat (v b ())) ≤ ∑ b, squareSat (w b ()) :=
    Finset.sum_le_sum fun b _ ↦ squareSat_abs_mono (h b ())
  have hf : 0 ≤ u/(1+u)+q := add_nonneg (div_nonneg hu (by linarith)) hq'
  change (u/(1+u)+q)*(1+1/4*∑ b, squareSat (v b ())) ≤
    (u/(1+u)+q)*(1+1/4*∑ b, squareSat (w b ()))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1/4))) hf

theorem drive_input_mono (q : ℝ) (v : Values) :
    MonotoneOn (fun u ↦ drive u q v) (Ici 0) := by
  intro u hu w hw huw
  exact mul_le_mul_of_nonneg_right
    (add_le_add (Saturation.ratio_strictMono.monotoneOn hu hw huw) le_rfl)
    (by have hs : 0 ≤ ∑ b, squareSat (v b ()) :=
          Finset.sum_nonneg fun b _ ↦ (squareSat_bounds _).1
        change 0 ≤ 1+(1/4:ℝ)*∑ b, squareSat (v b ())
        positivity)

theorem drive_attended (u : ℝ) (v : Values) : drive u 0 v < drive u 1 v := by
  have hp : 0 < 1+(1/4:ℝ)*∑ b, squareSat (v b ()) := by
    have hs : 0 ≤ ∑ b, squareSat (v b ()) := Finset.sum_nonneg fun b _ ↦
      (squareSat_bounds _).1
    positivity
  exact mul_lt_mul_of_pos_right (by linarith : u/(1+u)+(0:ℝ) < u/(1+u)+1) hp

theorem gain_bounds (z : Unit → Fin 2 → ℝ) : 1 ≤ gain z ∧ gain z < 3/2 := by
  have h0 := squareSat_bounds (z () 0)
  have h1 := squareSat_bounds (z () 1)
  simp only [gain, Fin.sum_univ_two]
  change 1 ≤ 1+1/4*(squareSat (z () 0)+squareSat (z () 1)) ∧
    1+1/4*(squareSat (z () 0)+squareSat (z () 1)) < 3/2
  constructor <;> linarith

theorem gain_regular : LipschitzOnBalls gain {z | 0 ≤ z} := by
  change LipschitzOnBalls (fun z : Unit → Fin 2 → ℝ ↦
    1+(1/4:ℝ)*∑ b : Fin 2, squareSat (z () b)) {z | 0 ≤ z}
  simp only [Fin.sum_univ_two]
  have hv (b : Fin 2) : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦
      squareSat (z () b)) := squareSat_regular.comp
    ((LipschitzWith.eval b).comp (LipschitzWith.eval ())).locallyLipschitz
  exact lipschitzOnBalls_of_locallyLipschitz
    ((LocallyLipschitz.const 1).add (localLipschitz_real_mul
      (LocallyLipschitz.const (1/4)) ((hv 0).add (hv 1)))) _

theorem gain_monotone : MonotoneOn gain {z | 0 ≤ z} := by
  intro z hz w hw hzw
  change 1+(1/4:ℝ)*∑ b, squareSat (z () b) ≤ 1+(1/4:ℝ)*∑ b, squareSat (w () b)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro b _
  apply squareSat_abs_mono
  rw [abs_of_nonneg (hz () b), abs_of_nonneg (hw () b)]
  exact hzw () b

end
end MindFormal.UnconfinedLearning
