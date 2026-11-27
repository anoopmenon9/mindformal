import MindFormal.Example.PageFunctions

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! 11.17 paragraph 7: the exact SR15 drive and sum-of-saturations gain.
The absolute-value extension of the gain agrees with SR15 on its domain. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ
abbrev Coord := CoordinateIndex (Fin 3) 2 Unit Unit

def drive (u q : ℝ) (v : Values) : ℝ :=
  u * (1 + (Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ()))/100) + q/50

def gain (z : Unit → Fin 2 → ℝ) : ℝ :=
  (1 + Saturation.magnitude (z () 0) + Saturation.magnitude (z () 1))/10000

/-- SR15: both value elements remain in the drive, bounded uniformly in their signs. -/
theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (v : Values) : u ≤ drive u q v ∧ drive u q v ≤ (102/100:ℝ)*u+1/50 := by
  have hv := PageFamily.value_bounds v
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | h <;> simp_all
  dsimp [drive]
  constructor <;> nlinarith

/-- SR15: the full drive is locally Lipschitz, including either value's zero corner. -/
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
  simp only [drive, div_eq_mul_inv]
  exact (localLipschitz_real_mul hu ((LocallyLipschitz.const 1).add
    (localLipschitz_real_mul ((hv 0).add (hv 1)) (LocallyLipschitz.const (100⁻¹ : ℝ))))).add
      (localLipschitz_real_mul hq (LocallyLipschitz.const (50⁻¹ : ℝ)))

/-- The fixed native mode does not freeze values; its branch retains both. -/
theorem drive_branch (q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive z.1 q z.2) {z | 0 ≤ z.1} := by
  apply lipschitzOnBalls_of_locallyLipschitz
  exact drive_local.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))

/-- SR15: its finite gain bound uses both surprise coordinates separately. -/
theorem gain_bounds (z : Unit → Fin 2 → ℝ) :
    (1/10000:ℝ) ≤ gain z ∧ gain z < 3/10000 := by
  have h0 := Saturation.ratio_bounds (abs_nonneg (z () 0))
  have h1 := Saturation.ratio_bounds (abs_nonneg (z () 1))
  dsimp [gain, Saturation.magnitude]
  constructor <;> linarith

/-- The gain extension is globally locally Lipschitz and agrees on its physical domain. -/
theorem gain_local : LocallyLipschitz gain := by
  have h (b : Fin 2) : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦
      Saturation.magnitude (z () b)) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval b).comp (LipschitzWith.eval ())).locallyLipschitz
  change LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦
    (1 + Saturation.magnitude (z () 0) + Saturation.magnitude (z () 1))/10000)
  simp only [div_eq_mul_inv]
  exact localLipschitz_real_mul (((LocallyLipschitz.const 1).add (h 0)).add (h 1))
    (LocallyLipschitz.const (10000⁻¹ : ℝ))

/-- The declared gain increases coordinatewise on nonnegative magnitudes. -/
theorem gain_monotone : MonotoneOn gain {z | 0 ≤ z} := by
  intro z hz w hw hzw
  have h0 := Saturation.ratio_strictMono.monotoneOn (hz () 0) (hw () 0) (hzw () 0)
  have h1 := Saturation.ratio_strictMono.monotoneOn (hz () 1) (hw () 1) (hzw () 1)
  dsimp [gain, Saturation.magnitude]
  rw [abs_of_nonneg (hz () 0), abs_of_nonneg (hz () 1),
    abs_of_nonneg (hw () 0), abs_of_nonneg (hw () 1)]
  linarith

/-- Both elements contribute: changing either magnitude alone changes the gain strictly. -/
theorem gain_strict {z w : Unit → Fin 2 → ℝ} (b : Fin 2)
    (hb : |z () b| < |w () b|)
    (ho : ∀ a, a ≠ b → |z () a| = |w () a|) : gain z < gain w := by
  have h := Saturation.ratio_strictMono (abs_nonneg (z () b))
    (abs_nonneg (w () b)) hb
  fin_cases b
  · have he := ho 1 (by decide)
    dsimp [gain, Saturation.magnitude]
    rw [he]
    change Saturation.ratio |z () 0| < Saturation.ratio |w () 0| at h
    linarith only [h]
  · have he := ho 0 (by decide)
    dsimp [gain, Saturation.magnitude]
    rw [he]
    change Saturation.ratio |z () 1| < Saturation.ratio |w () 1| at h
    linarith only [h]

end
end MindFormal.ResponsiveSearch
