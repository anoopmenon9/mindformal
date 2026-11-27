import MindFormal.Run.FrozenBrownianEvent
import MindFormal.Equations.ScoreSensitivity
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 paragraph 4: the verified reference as a physical path, with
no extension of either native score outside its physical domain. -/
def FrozenReference.physicalPath {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) : C(HorizonTime H, PhysicalState N n T Λ) :=
  ⟨fun t ↦ ⟨R.path t, R.physical t⟩, R.path.continuous.subtype_mk _⟩

/-- 02.20: extend the deterministic physical reference constantly outside
its horizon, for the real-time Tube indexing convention. -/
def FrozenReference.realPath {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (t : ℝ) : PhysicalState N n T Λ :=
  R.physicalPath.IccExtend H.coe_nonneg t

/-- 02.20 RP8: a full finite state norm bounds its activity/value read
norm, including every signed value component, with no positivity of values. -/
theorem physicalReadState_norm (s : PhysicalState N n T Λ) (i : Fin N) :
    ‖(physicalReadState i s).val‖ ≤ ‖s.val‖ := by
  rw [Prod.norm_def]
  apply max_le
  · exact norm_le_pi_norm s.val (.inr (.inl i))
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg s.val)).mpr
    intro b
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg s.val)).mpr
    intro a
    exact norm_le_pi_norm s.val (.inr (.inr (.inl (i, b, a))))

/-- 02.20 RP8: both physical read-coordinate differences are bounded
by the complete finite state distance; this retains the whole value array. -/
theorem physicalReadState_difference (s y : PhysicalState N n T Λ) (i : Fin N) :
    |(physicalReadState i s).val.1-(physicalReadState i y).val.1| ≤ ‖s.val-y.val‖ ∧
    ‖(physicalReadState i s).val.2-(physicalReadState i y).val.2‖ ≤ ‖s.val-y.val‖ := by
  constructor
  · exact norm_le_pi_norm (s.val-y.val) (.inr (.inl i))
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (s.val-y.val))).mpr
    intro b
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (s.val-y.val))).mpr
    intro a
    exact norm_le_pi_norm (s.val-y.val) (.inr (.inr (.inl (i, b, a))))

/-- 02.20 RP8/RP10: the derived compact-box constant for a physical
C1 score; no corridor or score difference is an input to this choice. -/
def physicalScoreConstant (f : C(NativeReadState n T, ℝ))
    (hf : LocallyLipschitz f) (B : ℝ) : ℝ≥0 :=
  (physicalScore_box_sensitivity f hf B).choose

/-- 02.20 RP10, constant-amplitude application: for two physical full
states in radius B and a locally Lipschitz continuous native read, the score
distance is at most twice the derived box constant times full state distance.
The finite state and whole signed value array are retained. -/
theorem physicalScore_fullState_bound (f : C(NativeReadState n T, ℝ))
    (hf : LocallyLipschitz f) {B : ℝ} (s y : PhysicalState N n T Λ)
    (hs : ‖s.val‖ ≤ B) (hy : ‖y.val‖ ≤ B) (i : Fin N) :
    |f (physicalReadState i s)-f (physicalReadState i y)| ≤
      2 * physicalScoreConstant f hf B * ‖s.val-y.val‖ := by
  have h := (physicalScore_box_sensitivity f hf B).choose_spec
    (physicalReadState i s) (physicalReadState i y)
    ((physicalReadState_norm s i).trans hs) ((physicalReadState_norm y i).trans hy)
  have hd := physicalReadState_difference s y i
  have hK : (0 : ℝ) ≤ physicalScoreConstant f hf B := NNReal.coe_nonneg _
  change |f (physicalReadState i s)-f (physicalReadState i y)| ≤
    physicalScoreConstant f hf B * |(physicalReadState i s).val.1-
      (physicalReadState i y).val.1| + physicalScoreConstant f hf B *
      ‖(physicalReadState i s).val.2-(physicalReadState i y).val.2‖ at h
  nlinarith [mul_le_mul_of_nonneg_left hd.1 hK,
    mul_le_mul_of_nonneg_left hd.2 hK]

end
end MindFormal
