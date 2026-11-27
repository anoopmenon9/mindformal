import MindFormal.Chapters.Ch07.PairingHistory
import MindFormal.Equations.AdmittedMind
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! LI4.1 on the complete structural writer and its verified reference.
The full gain, presence, competing predictions and changing input/focus remain. -/
namespace MindFormal.ExtinctionWriter
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def other (_d : MindDriftData (Fin N) n T Λ) (s : MindState (Fin N) n T Λ) (i k : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, mindRelation s i j*mindActivity s j

def loss (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i k : Fin N) : ℝ :=
  currentGain d u s*((1-d.β)*d.presence (mindTrace s k)*mindActivity s k+d.β*mindActivity s i)

def force (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i k : Fin N) : ℝ :=
  currentGain d u s*d.presence (mindTrace s k)*
    ((1-d.β)*(d.drive (u i) (q i) (mindValue s i)-other d s i k)+d.β*mindActivity s i)

omit [Fintype T] in
theorem full_writer (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i k : Fin N) :
    assembledDrift d u q s (.inl (i,k))=force d u q s i k-loss d u s i k*mindRelation s i k := by
  rw [relation_drift_eq]
  have hsum : (∑ j, mindRelation s i j*mindActivity s j)=
      mindRelation s i k*mindActivity s k+other d s i k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  simp only [structuralBracket,force,loss,hsum]
  ring

omit [Fintype T] in
theorem forcing_sign {d : MindDriftData (Fin N) n T Λ} (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i k : Fin N) (hb : d.β<1)
    (hm : 0<currentGain d u s) (hc : 0<d.presence (mindTrace s k)) :
    force d u q s i k<0 ↔ other d s i k>
      d.drive (u i) (q i) (mindValue s i)+d.β*mindActivity s i/(1-d.β) := by
  have hpos : 0<1-d.β := by linarith
  unfold force
  have hmc := mul_pos hm hc
  have hsign : currentGain d u s*d.presence (mindTrace s k)*
      ((1-d.β)*(d.drive (u i) (q i) (mindValue s i)-other d s i k)+d.β*mindActivity s i)<0 ↔
      (1-d.β)*(d.drive (u i) (q i) (mindValue s i)-other d s i k)+d.β*mindActivity s i<0 := by
    constructor <;> intro h <;> nlinarith
  rw [hsign]
  rw [gt_iff_lt,add_div_eq_mul_add_div _ _ hpos.ne',div_lt_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- The integrating factor is formed from the actual complete reference
coefficients. Neither its weighted forcing nor the acquired sign is supplied. -/
theorem reference {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i k : Fin N) {t : ℝ} (ht : 0≤t) (hH : t≤H)
    (hL : IntervalIntegrable (fun w ↦ loss d (R.input w) (R.realPath w).val i k) volume 0 t)
    (hF : IntervalIntegrable (fun w ↦ force d (R.input w) (R.mode w) (R.realPath w).val i k) volume 0 t) :
    let L := fun w ↦ loss d (R.input w) (R.realPath w).val i k
    let F := fun w ↦ force d (R.input w) (R.mode w) (R.realPath w).val i k
    let W := fun w ↦ mindRelation (R.realPath w).val i k
    W t=Real.exp (-(∫ w in (0:ℝ)..t, L w))*(W 0+∫ w in (0:ℝ)..t,
      Real.exp (∫ u in (0:ℝ)..w, L u)*F w) ∧
    (W t<0 ↔ W 0+∫ w in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..w,L u)*F w<0) := by
  intro L F W
  have heq : ∀ s ∈ Icc 0 t, W s=W 0+∫ w in (0:ℝ)..s, F w-L w*W w := by
    intro s hs
    have h := learningReference_relation R i k hs.1 (hs.2.trans hH)
    change W s=W 0+∫ w in (0:ℝ)..s, assembledDrift d (R.input w) (R.mode w)
      (R.realPath w).val (.inl (i,k)) at h
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr
    intro w _
    exact full_writer d (R.input w) (R.mode w) (R.realPath w).val i k
  have hcont : ContinuousOn W (Icc 0 t) :=
    ((continuous_apply _).comp (R.path.IccExtend H.coe_nonneg).continuous).continuousOn
  have he := segment_linear ht W L F hcont hL hF heq
  refine ⟨he,?_⟩
  rw [he]
  have hp := Real.exp_pos (-(∫ w in (0:ℝ)..t,L w))
  constructor <;> intro h <;> nlinarith

theorem nonnegative {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i k : Fin N) {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hL : IntervalIntegrable (fun w ↦ loss d (R.input w) (R.realPath w).val i k) volume 0 t)
    (hF : IntervalIntegrable (fun w ↦ force d (R.input w) (R.mode w) (R.realPath w).val i k) volume 0 t)
    (initial : 0 ≤ mindRelation (R.realPath 0).val i k)
    (forcing : ∀ w ∈ Icc 0 t, 0 ≤ force d (R.input w) (R.mode w) (R.realPath w).val i k) :
    0 ≤ mindRelation (R.realPath t).val i k := by
  have h := reference R i k ht hH hL hF
  dsimp only at h
  rw [h.1]
  apply mul_nonneg (Real.exp_pos _).le
  apply add_nonneg initial
  apply intervalIntegral.integral_nonneg ht
  intro w hw
  exact mul_nonneg (Real.exp_pos _).le (forcing w hw)

/-- The source's throughout control derives the forcing sign; that sign is
not an extra hypothesis supplied to the nonnegative-coordinate conclusion. -/
theorem control {J : Type*} [Fintype J] (I : EquationInstance N n T Λ J)
    (A : InstanceAdmission I) {H : ℝ≥0} (R : LearningReference I.drift H) (i k : Fin N)
    {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hL : IntervalIntegrable (fun w ↦ loss I.drift (R.input w) (R.realPath w).val i k) volume 0 t)
    (hF : IntervalIntegrable (fun w ↦ force I.drift (R.input w) (R.mode w) (R.realPath w).val i k) volume 0 t)
    (initial : 0 ≤ mindRelation (R.realPath 0).val i k)
    (bounded_other : ∀ w ∈ Icc 0 t, other I.drift (R.realPath w).val i k ≤
      I.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)+
        I.β*mindActivity (R.realPath w).val i/(1-I.β)) :
    0 ≤ mindRelation (R.realPath t).val i k := by
  apply nonnegative R i k ht hH hL hF initial
  intro w hw
  have hm := currentGain_pos A (R.input w) (R.realPath w).val
  have hc : 0 ≤ I.presence (mindTrace (R.realPath w).val k) :=
    A.presence_nonnegative _ ((R.realPath w).property.2 k)
  have hb : 0 < 1-I.β := by linarith [A.binding_lt_one]
  have h := bounded_other w hw
  have hh := (le_div_iff₀ hb).mp
    (show other I.drift (R.realPath w).val i k-
      I.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i) ≤
        I.β*mindActivity (R.realPath w).val i/(1-I.β) by linarith)
  unfold force
  change 0 ≤ currentGain I.drift (R.input w) (R.realPath w).val*
    I.presence (mindTrace (R.realPath w).val k)*
    ((1-I.β)*(I.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)-
      other I.drift (R.realPath w).val i k)+I.β*mindActivity (R.realPath w).val i)
  apply mul_nonneg (mul_nonneg hm.le hc)
  nlinarith

end
end MindFormal.ExtinctionWriter
