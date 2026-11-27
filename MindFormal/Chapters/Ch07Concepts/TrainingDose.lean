import MindFormal.Chapters.Ch07Concepts.WriterGrowth
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch07Concepts.FeatureReads
import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-! BF2.4's zero-row full-writer reference with an arbitrary gain dose.
The row is constructed from the held coefficients and verified in II. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology

/-- The complete held row, with separate fixed activities and presences. -/
def trainingDoseRow {C : Type*} [Fintype C] (presence activity : C → ℝ)
    (β drive receiver : ℝ) (M : ℝ → ℝ) (t : ℝ) (j : C) : ℝ :=
  presence j*((1-β)*drive+β*receiver)/
    ((1-β)*(∑ k,presence k*activity k)+β*receiver)*
      (1-Real.exp (-((1-β)*(∑ k,presence k*activity k)+β*receiver)*
        ∫ s in (0:ℝ)..t,M s))

/-- Both prediction and binding give the constructed dose curve. No
proportional-row premise or constant gain is assumed. -/
theorem fixed_training_reference {C : Type*} [Fintype C]
    (presence activity : C → ℝ) (β drive receiver : ℝ)
    (M : ℝ → ℝ) {H : ℝ}
    (hM : IntervalIntegrable M volume 0 H)
    (hL : 0<(1-β)*(∑ k,presence k*activity k)+β*receiver) :
    (∀ j,trainingDoseRow presence activity β drive receiver M 0 j=0) ∧
    ∀ j,trainingDoseRow presence activity β drive receiver M H j=
      ∫ s in (0:ℝ)..H,M s*((1-β)*presence j*
        (drive-∑ k,trainingDoseRow presence activity β drive receiver M s k*activity k)+
        β*receiver*(presence j-trainingDoseRow presence activity β drive receiver M s j)) := by
  let S := ∑ k,presence k*activity k
  let L := (1-β)*S+β*receiver
  let F := (1-β)*drive+β*receiver
  let μ := fun s ↦ M s*L
  let r := doseRetention μ
  have hμ : IntervalIntegrable μ volume 0 H := hM.mul_const L
  have hr : ∀ t,Real.exp (-L*∫ s in (0:ℝ)..t,M s)=r t := by
    intro t
    dsimp [r,doseRetention,μ]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    ring
  have hrow t j : trainingDoseRow presence activity β drive receiver M t j=
      presence j*F/L*(1-r t) := by
    unfold trainingDoseRow
    rw [hr]
  have hsum t : (∑ k,trainingDoseRow presence activity β drive receiver M t k*activity k)=
      F/L*(1-r t)*S := by
    simp_rw [hrow]
    dsimp [S]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hLi : L≠0 := hL.ne'
  refine ⟨fun j ↦ by simp [trainingDoseRow],fun j ↦ ?_⟩
  have halg s : M s*((1-β)*presence j*
      (drive-∑ k,trainingDoseRow presence activity β drive receiver M s k*activity k)+
      β*receiver*(presence j-trainingDoseRow presence activity β drive receiver M s j))=
      -(presence j*F/L)*(-μ s*r s) := by
    rw [hsum,hrow]
    dsimp [μ,F,L] at *
    field_simp
    ring
  simp_rw [halg]
  rw [intervalIntegral.integral_const_mul]
  have hi := doseRetention_integral hμ
  change r H=1+(∫ s in (0:ℝ)..H,-μ s*r s) at hi
  rw [hrow]
  rw [hi]
  ring

/-- A positive complete held coefficient grows strictly in dose and
approaches its full-writer balance. The clock is dose, however M varies. -/
theorem training_dose_saturates {L coefficient : ℝ} (hL : 0<L) (hc : 0<coefficient) :
    StrictMono (fun D : ℝ ↦ coefficient*(1-Real.exp (-L*D))) ∧
    (∀ D ∈ Ici (0:ℝ),coefficient*(1-Real.exp (-L*D)) ∈ Ico (0:ℝ) coefficient) ∧
    Tendsto (fun D : ℝ ↦ coefficient*(1-Real.exp (-L*D))) atTop (𝓝 coefficient) := by
  refine ⟨?_,?_,?_⟩
  · intro D E hDE
    have hh := Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hDE (neg_neg_of_pos hL))
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hh 1) hc
  · intro D hD
    have hle : Real.exp (-L*D) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) hD)
    exact ⟨mul_nonneg hc.le (sub_nonneg.mpr hle),
      by have hh := mul_pos hc (Real.exp_pos (-L*D)); nlinarith only [hh]⟩
  · have hh : Tendsto (fun D : ℝ ↦ -L*D) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hL)
    have hex := Real.tendsto_exp_atBot.comp hh
    simpa using ((tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ (1:ℝ)) atTop (𝓝 1)).sub hex).const_mul coefficient


/-- The matched read's explicit increasing saturating dose-to-pull curve.
The gain's time variation has already been integrated into dose. -/
theorem feedback_dose_saturates {P L A : ℝ} (hP : 0<P) (hL : 0<L) (hA : 0<A) :
    let charge := fun D : ℝ ↦ A*(1-Real.exp (-L*D))
    let pull := fun D : ℝ ↦ charge D/(P+charge D)
    StrictMonoOn pull (Ici (0:ℝ)) ∧
      (∀ D ∈ Ici (0:ℝ),pull D ∈ Ico (0:ℝ) (A/(P+A))) ∧
      Tendsto pull atTop (𝓝 (A/(P+A))) := by
  intro charge pull
  have hc := training_dose_saturates hL hA
  have hmono : ∀ x y,0 ≤ x → 0 ≤ y → x<y → x/(P+x)<y/(P+y) := by
    intro x y hx hy hxy
    exact (relative_feedback hP hP hx hy).mpr (div_lt_div_of_pos_right hxy hP)
  refine ⟨?_,?_,?_⟩
  · intro D hD E hE hDE
    exact hmono _ _ (hc.2.1 D hD).1 (hc.2.1 E hE).1 (hc.1 hDE)
  · intro D hD
    exact ⟨div_nonneg (hc.2.1 D hD).1
      (add_nonneg hP.le (hc.2.1 D hD).1),
      hmono _ _ (hc.2.1 D hD).1 hA.le (hc.2.1 D hD).2⟩
  · exact hc.2.2.div (tendsto_const_nhds.add hc.2.2) (by positivity)

/-- BF2.4: the constructed complete II row at arbitrary gain dose,
verification of both writers, all positive-coordinate saturations, and
its matched-read saturating feedback curve. -/
theorem complete_training_dose {C : Type*} [Fintype C]
    (presence activity : C → ℝ) (β drive receiver : ℝ)
    (M : ℝ → ℝ) {H : ℝ} (hM : IntervalIntegrable M volume 0 H)
    (hL : 0<(1-β)*(∑ k,presence k*activity k)+β*receiver) :
    let L := (1-β)*(∑ k,presence k*activity k)+β*receiver
    let F := (1-β)*drive+β*receiver
    (∀ j,trainingDoseRow presence activity β drive receiver M 0 j=0) ∧
    (∀ j,trainingDoseRow presence activity β drive receiver M H j=
      ∫ s in (0:ℝ)..H,M s*((1-β)*presence j*
        (drive-∑ k,trainingDoseRow presence activity β drive receiver M s k*activity k)+
        β*receiver*(presence j-trainingDoseRow presence activity β drive receiver M s j))) ∧
    (∀ j,0<presence j*F/L →
      StrictMono (fun D : ℝ ↦ presence j*F/L*(1-Real.exp (-L*D))) ∧
      (∀ D ∈ Ici (0:ℝ),presence j*F/L*(1-Real.exp (-L*D)) ∈ Ico (0:ℝ) (presence j*F/L)) ∧
      Tendsto (fun D : ℝ ↦ presence j*F/L*(1-Real.exp (-L*D))) atTop (𝓝 (presence j*F/L))) ∧
    (∀ P A : ℝ,0<P → 0<A →
      StrictMonoOn (fun D : ℝ ↦ A*(1-Real.exp (-L*D))/(P+A*(1-Real.exp (-L*D)))) (Ici 0) ∧
      (∀ D ∈ Ici (0:ℝ),A*(1-Real.exp (-L*D))/(P+A*(1-Real.exp (-L*D))) ∈ Ico 0 (A/(P+A))) ∧
      Tendsto (fun D : ℝ ↦ A*(1-Real.exp (-L*D))/(P+A*(1-Real.exp (-L*D))))
        atTop (𝓝 (A/(P+A)))) := by
  intro L F
  have hw := fixed_training_reference presence activity β drive receiver M hM hL
  exact ⟨hw.1,hw.2,fun _ hc ↦ training_dose_saturates hL hc,
    fun _ _ hP hA ↦ feedback_dose_saturates hP hL hA⟩

end
end MindFormal.Concepts
