import MindFormal.Example.A695LogicPaper.Primitives
import MindFormal.Run.A695LogicPaper.CoreComparison

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Live
noncomputable section
open Set A617Judgment.EpisodeFamily NativeCore
variable {N : ℕ}
open scoped BigOperators NNReal

def shape (P : Parameters) : CoreShape := ⟨P.activity,P.β,P.m,P.rate⟩
def neutralData (P : Parameters) := canonicalPresenceData (mind (N := N) P).drift
def liveData (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :=
  canonicalPresenceData (liveMind (N := N) P ε α hε hα).drift

theorem neutral_geometry (P : Parameters) : CoreGeometry (neutralData (N := N) P) (shape P) := by
  refine ⟨rfl,rfl,fun _ ↦ rfl,?_,fun _ ↦ rfl,fun _ ↦ rfl⟩
  intro r
  change (0:ℝ)*r ()=0
  ring

theorem live_geometry (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    CoreGeometry (liveData (N := N) P ε α hε hα) (shape P) :=
  ⟨rfl,rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem neutral_drive (P : Parameters) (u : ℝ) (v : Fin 1 → Unit → ℝ) :
    (neutralData (N := N) P).drive u 0 v=u := by
  change u+(1/8)*0=u
  ring

theorem neutral_gain (P : Parameters) (z : Unit → Fin 1 → ℝ) :
    (neutralData (N := N) P).gain z=(shape P).μ := rfl

theorem neutralRegular (P : Parameters) : PhysicalCoefficientRegularity (neutralData (N := N) P) :=
  canonicalPresence_regular_of_primitives _ (admission (N := N) P).regular
    (admission (N := N) P).presence_derivative_lipschitz

def transferL (P : Parameters) (U R : ℝ) : ℝ :=
  fullBoxLipschitz (neutralData (N := N) P) (neutralRegular (N := N) P) (U+3) R

def transferF (P : Parameters) (U R : ℝ) : ℝ :=
  3*transferL (N := N) P U R+
    fullBoxDriftBound (neutralData (N := N) P) (neutralRegular (N := N) P) (U+3) R

theorem transferL_nonneg (P : Parameters) (U R : ℝ) : 0 ≤ transferL (N := N) P U R :=
  (fullBoxLipschitz _ _ _ _).coe_nonneg

theorem transferF_nonneg (P : Parameters) {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) :
    0 ≤ transferF (N := N) P U R :=
    add_nonneg (mul_nonneg (by norm_num) (transferL_nonneg (N := N) _ _ _))
      (fullBoxDriftBound_nonneg _ _ (by linarith) hR)

/-- LM1.7 supplies the local complete core estimate uniformly over every
actual value and focus history. Both II terms remain in the neutral finite
coefficient constant. No physical state bound on values is used. -/
theorem live_field_comparison (P : Parameters) (ε α : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (hα : 0 < α) {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R)
    (u a q : Fin N → ℝ) (z : MindState (Fin N) 2 Unit Unit)
    (w : MindState (Fin N) 1 Unit Unit)
    (hu : ‖u‖ ≤ U) (hun : 0 ≤ u)
    (ha : ∀ i,u i ≤ a i ∧ a i ≤ u i+ε)
    (hq : ∀ i,q i ∈ ({0,1}:Set ℝ))
    (hz : ‖coreState z‖ ≤ R) (hw : ‖coreState w‖ ≤ R)
    (hzr : ∀ i,0 ≤ mindTrace z i) (hwr : ∀ i,0 ≤ mindTrace w i) :
    ‖coreState (assembledDrift (liveData (N := N) P ε α hε hα) a q z)-
      coreState (assembledDrift (neutralData (N := N) P) u 0 w)‖ ≤
      transferL (N := N) P U R*‖coreState z-coreState w‖+ε*transferF (N := N) P U R := by
  let e : Fin N → ℝ := fun i ↦ liveDrive ε (a i) (q i) (mindValue z i)
  have han : 0 ≤ a := fun i ↦ (hun i).trans (ha i).1
  have he (i : Fin N) : u i ≤ e i ∧ e i ≤ u i+3*ε := by
    have hh := liveDrive_bounds hε.le (han i) (hq i) (mindValue z i)
    dsimp only [e]
    constructor <;> linarith [(ha i).1,(ha i).2]
  have hen : 0 ≤ e := fun i ↦ (hun i).trans (he i).1
  have heU : ‖e‖ ≤ U+3 := by
    apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (hen i)]
    have hui : u i ≤ U := (le_abs_self _).trans ((norm_le_pi_norm u i).trans hu)
    linarith [(he i).2]
  have hediff : ‖e-u‖ ≤ 3*ε := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change |e i-u i| ≤ 3*ε
    rw [abs_of_nonneg (sub_nonneg.mpr (he i).1)]
    linarith [(he i).2]
  let d := liveData (N := N) P ε α hε hα
  let r : ℝ := Saturation.ratio (|assembledResidual d a z () 0|+|assembledResidual d a z () 1|)
  have hr : 0 ≤ r ∧ r ≤ 1 := by
    have hh := Saturation.ratio_bounds
      (add_nonneg (abs_nonneg (assembledResidual d a z () 0))
        (abs_nonneg (assembledResidual d a z () 1)))
    exact ⟨hh.1,hh.2.le⟩
  have hg : d.gain (fun t b ↦ |assembledResidual d a z t b|)=(shape P).μ*(1+ε*r) := by
    exact live_gain_formula (N := N) P ε α hε hα _
  have hgain : |(1+ε*r)-1| ≤ ε := by
    rw [add_sub_cancel_left,abs_of_nonneg (mul_nonneg hε.le hr.1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 hε.le
  rw [assembled_core _ (shape P) (live_geometry (N := N) P ε α hε hα),
    assembled_core _ (shape P) (neutral_geometry (N := N) P)]
  simp only [neutral_gain,Pi.zero_apply,neutral_drive]
  change ‖coreField (shape P) e (d.gain (fun t b ↦ |assembledResidual d a z t b|)) (coreState z)-
    coreField (shape P) u (shape P).μ (coreState w)‖ ≤ _
  rw [hg]
  exact coreField_local (neutralData (N := N) P) (shape P) (neutral_geometry (N := N) P)
    (neutral_drive (N := N) P)
    (neutral_gain (N := N) P) (neutralRegular (N := N) P) (by linarith) hR hε.le
    u e (coreState z) (coreState w)
    (1+ε*r) (hu.trans (by linarith)) heU hun hen hz hw (fun i ↦ hzr i ())
    (fun i ↦ hwr i ()) hediff hgain

end
end MindFormal.A695LogicPaper.Live
