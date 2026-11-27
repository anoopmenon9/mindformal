import MindFormal.Example.A595Trade.Functions
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set
open A595Trade.Exclusion hiding drive driveExtension drive_regular drive_branch drive_bounds drive_order
abbrev Values := A595Trade.Exclusion.Values
abbrev presence := A595Trade.Exclusion.presence
abbrev gain := A595Trade.Exclusion.gain
abbrev output := A595Trade.Exclusion.output

/-- TR4.4's modified drive is independent of every value coordinate. -/
def drive (ε u q : ℝ) (_v : Values) : ℝ := Saturation.ratio u+ε*q

def driveExtension (ε : ℝ) (z : ℝ × ℝ × Values) : ℝ :=
  Saturation.ratio (max z.1 0)+ε*z.2.1

theorem drive_extension_local (ε : ℝ) : LocallyLipschitz (driveExtension ε) := by
  exact (ratio_extension.comp LipschitzWith.prod_fst.locallyLipschitz).add
    (localLipschitz_real_mul (LocallyLipschitz.const ε)
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz)

theorem drive_regular (ε : ℝ) : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive ε z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)} := by
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz (drive_extension_local ε)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)} R hR
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa only [drive,driveExtension,max_eq_left hx.1.1,max_eq_left hy.1.1]
    using hK.dist_le_mul x hx y hy

theorem drive_branch (ε q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive ε z.1 q z.2) {z | 0 ≤ z.1} := by
  have hl := (drive_extension_local ε).comp
    (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz hl {z | 0 ≤ z.1} R hR
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa only [Function.comp_def,drive,driveExtension,
    max_eq_left (show 0 ≤ x.1 from hx.1),max_eq_left (show 0 ≤ y.1 from hy.1)]
    using hK.dist_le_mul x hx y hy

theorem drive_bounds {ε u q : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hq : q ∈ ({0,1} : Set ℝ)) (v : Values) :
    0 ≤ drive ε u q v ∧ drive ε u q v ≤ 1+3*ε := by
  have hr := Saturation.ratio_bounds hu
  rcases hq with rfl | rfl <;> dsimp [drive] <;> constructor <;> nlinarith

theorem drive_order {ε : ℝ} (hε : 0 < ε) :
    (∀ q v, MonotoneOn (fun u ↦ drive ε u q v) (Ici 0)) ∧
    (∀ u v, drive ε u 0 v < drive ε u 1 v) ∧
    (∀ u, 0 ≤ u → ∀ q v w, (∀ b t, |v b t| ≤ |w b t|) →
      drive ε u q v ≤ drive ε u q w) := by
  refine ⟨fun q v u hu w hw huw ↦ ?_,fun u v ↦ ?_,fun _ _ _ _ _ _ ↦ le_rfl⟩
  · have hh := Saturation.ratio_strictMono.monotoneOn hu hw huw
    dsimp [drive]
    linarith
  · dsimp [drive]
    linarith

end
end MindFormal.A617Transaction.Symmetric
