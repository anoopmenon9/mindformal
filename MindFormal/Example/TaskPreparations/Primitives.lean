import MindFormal.Example.PageFunctions
set_option linter.style.header false

/-! MT18.1.1: the printed primitives. These definitions retain both signed
value coordinates; they do not substitute the page family's different drive. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set
open scoped NNReal

/-- MT18.1's positive existence parameter, not a fitted time scale. -/
def tiny : ℝ := 1 / 10 ^ (80 : ℕ)

theorem tiny_pos : 0 < tiny := by norm_num [tiny]

theorem tiny_lt_one : tiny < 1 := by norm_num [tiny]

abbrev Values := Fin 2 → Unit → ℝ

/-- MT18.1.1's exact drive, with the input multiplying both bounded value effects. -/
def drive (u q : ℝ) (v : Values) : ℝ :=
  u * (1 + tiny * Saturation.magnitude (v 0 ()) +
    tiny * Saturation.magnitude (v 1 ())) + tiny * q

/-- The printed signed linear read, at the attention or action coefficient. -/
def read (a : ℝ) : C(NativeReadState 2 Unit, ℝ) :=
  ⟨fun z ↦ linearRead 1 (fun b _ ↦ if b = 0 then a else -a) z.val,
    (linearRead _ _).continuous.comp continuous_subtype_val⟩

theorem read_eq (a : ℝ) (z : NativeReadState 2 Unit) :
    read a z = z.val.1 + a * (z.val.2 0 () - z.val.2 1 ()) := by
  simp [read, linearRead_apply, Fin.sum_univ_succ]
  ring

/-- No state bound is required for the two saturation factors. -/
theorem factor_bounds (v : Values) :
    1 ≤ 1 + tiny * Saturation.magnitude (v 0 ()) +
      tiny * Saturation.magnitude (v 1 ()) ∧
    1 + tiny * Saturation.magnitude (v 0 ()) +
      tiny * Saturation.magnitude (v 1 ()) ≤ 1 + 2 * tiny := by
  have h0 := Saturation.ratio_bounds (abs_nonneg (v 0 ()))
  have h1 := Saturation.ratio_bounds (abs_nonneg (v 1 ()))
  dsimp [Saturation.magnitude]
  constructor <;> nlinarith [tiny_pos]

/-- The primitive source-to-coefficient drive bound includes every binary focus. -/
theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ))
    (v : Values) : u ≤ drive u q v ∧ drive u q v ≤ (1 + 2 * tiny) * u + tiny := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  obtain ⟨hl, hh⟩ := factor_bounds v
  dsimp [drive]
  constructor <;> nlinarith [tiny_pos]

/-- The source drive is locally Lipschitz in all three primitive arguments. -/
theorem drive_local : LocallyLipschitz
    (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact (localLipschitz_real_mul hu
    (((LocallyLipschitz.const 1).add
      (localLipschitz_real_mul (LocallyLipschitz.const tiny) (hv 0))).add
      (localLipschitz_real_mul (LocallyLipschitz.const tiny) (hv 1)))).add
    (localLipschitz_real_mul (LocallyLipschitz.const tiny) hq)

theorem drive_branch_local (q : ℝ) : LocallyLipschitz
    (fun z : ℝ × Values ↦ drive z.1 q z.2) := by
  exact drive_local.comp
    (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))

theorem drive_magnitude_mono {u : ℝ} (hu : 0 ≤ u) (q : ℝ)
    (v w : Values) (h : ∀ b t, |v b t| ≤ |w b t|) : drive u q v ≤ drive u q w := by
  have h0 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ()))
    (abs_nonneg (w 0 ())) (h 0 ())
  have h1 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ()))
    (abs_nonneg (w 1 ())) (h 1 ())
  unfold drive
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hu
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 tiny_pos.le))
    (mul_le_mul_of_nonneg_left h1 tiny_pos.le)

/-- The independent row loading is the original diagonal PageFamily matrix;
the gain is the original two-coordinate saturation at the printed scale. -/
theorem gain_bounds (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    tiny ≤ PageFamily.gain tiny z ∧ PageFamily.gain tiny z < 2 * tiny :=
  PageFamily.gain_bounds tiny_pos z hz

end
end MindFormal.TaskPreparations
