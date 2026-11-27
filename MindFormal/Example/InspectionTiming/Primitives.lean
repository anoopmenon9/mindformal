import MindFormal.Example.PageFunctions

set_option linter.style.header false
set_option linter.style.whitespace false

/-! 03.21 SF1.17: the source's multiplicative value-sensitive drive.
The existing saturation and gain proofs are reused at their actual formulas. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ

/-- SF1.17's single fixed positive scale. -/
def epsilon : ℝ := 1 / 100000000

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon]

/-- Both distinct value elements enter through their absolute magnitudes. -/
def valueFactor (v : Values) : ℝ :=
  1 + epsilon * (Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ()))

/-- This is SF1.17's product, including the value-sensitive focus increment. -/
def drive (u q : ℝ) (v : Values) : ℝ := (u + epsilon * q) * valueFactor v

theorem valueFactor_bounds (v : Values) : 1 ≤ valueFactor v ∧ valueFactor v ≤ 1 + 2*epsilon := by
  have h := PageFamily.value_bounds v
  dsimp [valueFactor]
  constructor <;> nlinarith [epsilon_pos]

theorem valueFactor_regular : LocallyLipschitz valueFactor := by
  have hv (b : Fin 2) : LocallyLipschitz (fun v : Values ↦ Saturation.magnitude (v b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp (LipschitzWith.eval b)).locallyLipschitz
  exact (LocallyLipschitz.const 1).add
    (localLipschitz_real_mul (LocallyLipschitz.const epsilon) ((hv 0).add (hv 1)))

theorem drive_regular : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)} := by
  apply lipschitzOnBalls_of_locallyLipschitz
  exact localLipschitz_real_mul
    (LipschitzWith.prod_fst.locallyLipschitz.add
      (localLipschitz_real_mul (LocallyLipschitz.const epsilon)
        (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz))
    (valueFactor_regular.comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz)

theorem drive_branch_regular (q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive z.1 q z.2) {z | 0 ≤ z.1} := by
  apply lipschitzOnBalls_of_locallyLipschitz
  exact localLipschitz_real_mul
    (LipschitzWith.prod_fst.locallyLipschitz.add (LocallyLipschitz.const (epsilon*q)))
    (valueFactor_regular.comp LipschitzWith.prod_snd.locallyLipschitz)

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ)) (v : Values) :
    u ≤ drive u q v ∧ drive u q v ≤ (u+epsilon)*(1+2*epsilon) := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hf := valueFactor_bounds v
  have he := epsilon_pos
  have huq : 0 ≤ u+epsilon*q := add_nonneg hu (mul_nonneg he.le hq'.1)
  dsimp [drive]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hf.1 huq, epsilon_pos]
  · exact mul_le_mul (by nlinarith [epsilon_pos]) hf.2 (by linarith [hf.1]) (by positivity)

/-- In SF1.18's input range the drive error is at most four epsilon,
uniformly in both values and every native focus mode. -/
theorem drive_reference_error {u q : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 4/3)
    (hq : q ∈ ({0,1} : Set ℝ)) (v : Values) : |drive u q v-u| ≤ 4*epsilon := by
  have h := drive_bounds hu hq v
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  have hc : (u+epsilon)*(1+2*epsilon) ≤ u+4*epsilon := by
    norm_num [epsilon] at *
    linarith
  linarith

theorem drive_input_mono (q : ℝ) (v : Values) : Monotone (fun u ↦ drive u q v) := by
  intro u w huw
  exact mul_le_mul_of_nonneg_right (add_le_add huw le_rfl)
    (zero_le_one.trans (valueFactor_bounds v).1)

theorem drive_attended (u : ℝ) (v : Values) : drive u 0 v < drive u 1 v := by
  have hf : 0 < valueFactor v := lt_of_lt_of_le zero_lt_one (valueFactor_bounds v).1
  dsimp [drive]
  exact mul_lt_mul_of_pos_right (by nlinarith [epsilon_pos]) hf

theorem drive_magnitude_mono {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (v w : Values) (h : ∀ b t, |v b t| ≤ |w b t|) : drive u q v ≤ drive u q w := by
  have hq0 : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
  have he := epsilon_pos
  have hm (b : Fin 2) : Saturation.magnitude (v b ()) ≤ Saturation.magnitude (w b ()) :=
    Saturation.ratio_strictMono.monotoneOn
      (show |v b ()| ∈ Ici 0 by exact abs_nonneg (v b ()))
      (show |w b ()| ∈ Ici 0 by exact abs_nonneg (w b ()))
      (h b ())
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hm 0) (hm 1)) epsilon_pos.le))
    (by positivity)

/-- Global primitive growth uses bounded magnitude effects, not a bound
on the evolving value bank. -/
theorem drive_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ),
    ∀ v : Values, |drive u q v| ≤ K*(1+u+‖v‖) := by
  refine ⟨2, by norm_num, fun u hu q hq v ↦ ?_⟩
  have h := drive_bounds hu hq v
  rw [abs_of_nonneg (hu.trans h.1)]
  have hn := norm_nonneg v
  norm_num [epsilon] at h
  linarith

end
end MindFormal.InspectionTiming
