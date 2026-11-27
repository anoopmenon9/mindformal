import MindFormal.Example.A695LearningValue.LearningLong
import MindFormal.Example.A595Carried.OmissionNoise
import MindFormal.Example.A595Carried.OmissionBox

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission LearningKernels
open scoped NNReal

def spacingError (P : Parameters) (p gap d L : ℝ) : ℝ :=
  P.m^2*uniformConstant 2 (2*p+gap)+P.m*(d+2)*Real.exp (-2*d)+P.m*(L+3)*p^3

theorem paired_native_error (P : Parameters) {p gap d L : ℝ} (hp : 0 < p)
    (hg : gap ∈ Icc 0 L) (hd : 0 ≤ d) (H : ℝ≥0) (htime : (H : ℝ) = 2 * p + gap + d)
    (hsmall : 3 * (4 * P.m * H) ≤ 1) (hhalf : 2 * (4 * P.m * H) ≤ 1 / 2)
    (hfinal : 2 * (P.m * (4 * (2 * p + gap) + 4)) ≤ 1 / 2) (i j : Fin 2) :
    |mindRelation ((reference P (pairedDisplay p gap)).state H) i j-
      P.m*p^2*(b0 P.β+kernel P.β gap)| ≤ spacingError P p gap d L := by
  let D := pairedDisplay p gap
  let a := 2*p+gap
  have ha : 0 < a := by dsimp only [a]; linarith [hg.1]
  have haH : a ≤ H := by dsimp only [a]; linarith
  have hu : ∀ s ∈ Ioc a (H : ℝ),D.input s=0 := by
    intro s hs
    exact paired_blank hg.1 hp.le hs.1
  have hu' : ∀ s ∈ Ioo a (a+d),D.input s=0 := by
    intro s hs
    exact paired_blank hg.1 hp.le hs.1
  have he := long_blank_error P D H ha haH
    (by simpa only [Nat.cast_ofNat,show (2 : ℝ)+1=3 by norm_num] using hsmall)
    (by simpa using hhalf) (by simpa using hfinal) hu i j
  have htail := full_tail_bound P D ha.le hd hu' i j
  have hcf : fullCoefficient P D i j H=fullCoefficient P D i j a := by
    rw [htime]
    exact fullCoefficient_blank P D ha.le hd hu' i j
  have hc : |fullCoefficient P D i j H-p^2*(b0 P.β+kernel P.β gap)| ≤ (L+3)*p^3 := by
    rw [hcf]
    exact paired_coefficient_error P hp.le hg i j
  have ht' : |coefficient P D i j H-fullCoefficient P D i j H| ≤
      (d+2)*Real.exp (-2*d) := by
    rw [htime]
    simpa only [abs_sub_comm] using htail
  have hcoeff := (abs_sub_le (coefficient P D i j H) (fullCoefficient P D i j H)
    (p^2*(b0 P.β+kernel P.β gap))).trans (add_le_add ht' hc)
  have hm := mul_le_mul_of_nonneg_left hcoeff P.m_pos.le
  have hscale : |P.m*coefficient P D i j H-P.m*p^2*(b0 P.β+kernel P.β gap)| ≤
      P.m*((d+2)*Real.exp (-2*d)+(L+3)*p^3) := by
    rw [show P.m*coefficient P D i j H-P.m*p^2*(b0 P.β+kernel P.β gap)=
      P.m*(coefficient P D i j H-p^2*(b0 P.β+kernel P.β gap)) by ring,
      abs_mul,abs_of_pos P.m_pos]
    exact hm
  have hh := (abs_sub_le (mindRelation ((reference P D).state H) i j)
    (P.m*coefficient P D i j H) (P.m*p^2*(b0 P.β+kernel P.β gap))).trans
      (add_le_add he hscale)
  dsimp only [spacingError]
  change |mindRelation ((reference P D).state H) i j-_| ≤ _
  dsimp only [a] at hh
  nlinarith

/-- Arbitrarily small positive innovations transfer the complete finite
spacing calculation to the native original-source run. The interval cap
and race protection are derived, rather than supplied as events. -/
theorem paired_noise_error {Ω : Type*} [MeasurableSpace Ω] (P : Parameters)
    {p gap d L : ℝ} (hp : 0 < p) (hg : gap ∈ Icc 0 L) (hd : 0 ≤ d)
    (H : ℝ≥0) (htime : (H : ℝ) = 2 * p + gap + d)
    (hsmall : 3 * (4 * P.m * H) ≤ 1) (hhalf : 2 * (4 * P.m * H) ≤ 1 / 2)
    (hfinal : 2 * (P.m * (4 * (2 * p + gap) + 4)) ≤ 1 / 2)
    {δ failure : ℝ} (hδ : 0 < δ) (hf : 0 < failure) :
    ∃ ε : ℝ,∃ hε : 0 < ε,
      ∀ (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B),
        ∃ good : Set Ω,MeasurableSet good ∧ 1-failure ≤ B.μ.real good ∧
          ∀ z ∈ good,
            CertifiedPath P (pairedDisplay p gap) B hB hε H δ z ∧
            ∀ i j,|mindRelation
              (((experiment P (pairedDisplay p gap) B hB hε H).supportHistory z).state H)
                i j-P.m*p^2*(b0 P.β+kernel P.β gap)| ≤
                δ+spacingError P p gap d L := by
  let D := pairedDisplay p gap
  have hH : 0 < (H : ℝ) := by linarith [hg.1]
  have hm0 := P.m_pos
  have hcap := reference_relation_cap P D H hH
    (by simpa only [Nat.cast_ofNat,show (2 : ℝ)+1=3 by norm_num] using hsmall)
  have hK : 4*P.m*H ≤ 1 := by linarith
  have hbox : ∀ t ∈ Icc (0 : ℝ) H,‖(reference P D).state t‖ ≤ 1 := by
    intro t ht
    exact reference_norm P D ht.1 (fun i j ↦ (hcap t ht i j).le.trans hK)
  obtain ⟨ε,hε,he⟩ := exists_corridor (Ω := Ω) P D H hH hbox hδ hf
  refine ⟨ε,hε,fun B hB ↦ ?_⟩
  obtain ⟨good,hm,hprob,hgood⟩ := he B hB
  refine ⟨good,hm,hprob,fun z hz ↦ ⟨hgood z hz,?_⟩⟩
  intro i j
  have hc := (hgood z hz).state H ⟨H.coe_nonneg,le_rfl⟩
  have hcoord := (pi_norm_le_iff_of_nonneg hδ.le).mp hc (.inl (i,j))
  change ‖mindRelation (((experiment P D B hB hε H).supportHistory z).state H) i j-
    mindRelation ((reference P D).state H) i j‖ ≤ δ at hcoord
  rw [Real.norm_eq_abs] at hcoord
  exact (abs_sub_le _ (mindRelation ((reference P D).state H) i j) _).trans
    (add_le_add hcoord (paired_native_error P hp hg hd H htime hsmall hhalf hfinal i j))

end
end MindFormal.A695LearningValue.LearningLeading
