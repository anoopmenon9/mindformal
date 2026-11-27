import MindFormal.Example.PageFunctions
import MindFormal.Example.ContractPresentation.Primitives

set_option linter.style.header false

/-! The literal W0.2 formulas, as distinct from the saturating-input PageFamily
drive and its different gain. All regularity is derived from these formulas. -/
namespace MindFormal.ReceiptTiming
noncomputable section
open Set

abbrev Values := Fin 2 → Unit → ℝ

def drive (ε u q : ℝ) (v : Values) : ℝ :=
  u + ε*q + ε*u*(Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ()))

def gain (ε : ℝ) (z : Unit → Fin 2 → ℝ) : ℝ :=
  ε*(1 + (Saturation.magnitude (z () 0) + Saturation.magnitude (z () 1))/2)

theorem drive_joint_regular (ε : ℝ) :
    LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ drive ε z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact (hu.add (localLipschitz_real_mul (LocallyLipschitz.const ε) hq)).add
    (localLipschitz_real_mul (localLipschitz_real_mul (LocallyLipschitz.const ε) hu)
      ((hv 0).add (hv 1)))

theorem drive_branch_regular (ε q : ℝ) :
    LocallyLipschitz (fun z : ℝ × Values ↦ drive ε z.1 q z.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × Values ↦
      Saturation.magnitude (z.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        LipschitzWith.prod_snd)).locallyLipschitz
  exact (hu.add (LocallyLipschitz.const (ε*q))).add
    (localLipschitz_real_mul (localLipschitz_real_mul (LocallyLipschitz.const ε) hu)
      ((hv 0).add (hv 1)))

theorem drive_bounds {ε u q : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hq : 0 ≤ q ∧ q ≤ 1) (v : Values) :
    u ≤ drive ε u q v ∧ drive ε u q v ≤ (1+2*ε)*u+ε := by
  have hv := PageFamily.value_bounds v
  have hprod := mul_nonneg (mul_nonneg hε hu) hv.1
  have hup := mul_le_mul_of_nonneg_left hv.2.le (mul_nonneg hε hu)
  have hq₀ := mul_nonneg hε hq.1
  have hq₁ := mul_le_mul_of_nonneg_left hq.2 hε
  dsimp [drive]
  constructor <;> nlinarith

theorem drive_input_mono {ε : ℝ} (hε : 0 ≤ ε) (q : ℝ) (v : Values) :
    Monotone (fun u ↦ drive ε u q v) := by
  intro u w huw
  have h := mul_le_mul_of_nonneg_right huw
    (mul_nonneg hε (PageFamily.value_bounds v).1)
  dsimp [drive]
  nlinarith

theorem drive_attended {ε : ℝ} (hε : 0 < ε) (u : ℝ) (v : Values) :
    drive ε u 0 v < drive ε u 1 v := by
  dsimp [drive]
  linarith

theorem drive_magnitude_mono {ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) (q : ℝ)
    (v w : Values) (h : ∀ b t, |v b t| ≤ |w b t|) :
    drive ε u q v ≤ drive ε u q w := by
  have h₀ := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ()))
    (abs_nonneg (w 0 ())) (h 0 ())
  have h₁ := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ()))
    (abs_nonneg (w 1 ())) (h 1 ())
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁)
    (mul_nonneg hε hu))

theorem gain_regular (ε : ℝ) : LocallyLipschitz (gain ε) := by
  have hm (b : Fin 2) : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦
      Saturation.magnitude (z () b)) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval b).comp (LipschitzWith.eval ())).locallyLipschitz
  exact localLipschitz_real_mul (LocallyLipschitz.const ε)
    ((LocallyLipschitz.const 1).add
      (localLipschitz_real_mul ((hm 0).add (hm 1)) (LocallyLipschitz.const ((2:ℝ)⁻¹))))

theorem gain_bounds {ε : ℝ} (hε : 0 < ε) (z : Unit → Fin 2 → ℝ) :
    ε ≤ gain ε z ∧ gain ε z < 2*ε := by
  have h₀ := Saturation.ratio_bounds (abs_nonneg (z () 0))
  have h₁ := Saturation.ratio_bounds (abs_nonneg (z () 1))
  dsimp [gain, Saturation.magnitude]
  constructor <;> nlinarith

theorem gain_monotone {ε : ℝ} (hε : 0 ≤ ε) :
    MonotoneOn (gain ε) {z | 0 ≤ z} := by
  intro z hz w hw hzw
  have h₀ := Saturation.ratio_strictMono.monotoneOn (hz () 0) (hw () 0) (hzw () 0)
  have h₁ := Saturation.ratio_strictMono.monotoneOn (hz () 1) (hw () 1) (hzw () 1)
  dsimp [gain, Saturation.magnitude]
  rw [abs_of_nonneg (hz () 0), abs_of_nonneg (hz () 1),
    abs_of_nonneg (hw () 0), abs_of_nonneg (hw () 1)]
  exact mul_le_mul_of_nonneg_left (by linarith) hε

theorem gain_nonconstant {ε : ℝ} (hε : 0 < ε) :
    gain ε 0 < gain ε (fun _ _ ↦ 1) := by
  norm_num [gain, Saturation.magnitude, Saturation.ratio]
  linarith

end
end MindFormal.ReceiptTiming
