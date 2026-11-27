import MindFormal.Chapters.Ch05.RetellingBounds
import MindFormal.Chapters.Ch05.RetellingSource
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def cornerDenom (β pc xc xi : ℝ) := (1-β)*pc*xc+β*xi
def cornerRate (β m pc xc xi : ℝ) := m*cornerDenom β pc xc xi
def cornerLevel (β pc xc xi de ds : ℝ) := (1-β)*pc*(de-ds)/cornerDenom β pc xc xi

theorem cornerDenom_pos (β pc xc xi : ℝ) (hβ : 0 < β) (hβ1 : β < 1)
    (hp : 0 < pc) (hc : 0 < xc) (hi : 0 < xi) : 0 < cornerDenom β pc xc xi :=
  add_pos (mul_pos (mul_pos (sub_pos.mpr hβ1) hp) hc) (mul_pos hβ hi)

/-- The source's named noise-free coefficient corner only. Every hold is
printed explicitly and applies to complete actual coefficients; no held
laboratory history or report is constructed by this calculation. -/
theorem detail_corner (E : StateExperiment Ω N n T Λ J) (ω : Ω) (d b c : Fin N)
    {m pc xc xi de ds t : ℝ} (ht : 0 ≤ t) (hm : 0 < m) (hp : 0 < pc)
    (hc : 0 < xc) (hi : 0 < xi)
    (hh : ∀ s ∈ Icc 0 t,
      (E.supportHistory ω).gain s = m ∧ (E.supportHistory ω).p s c = pc ∧
      (E.supportHistory ω).x s c = xc ∧ (E.supportHistory ω).x s d = xi ∧
      (E.supportHistory ω).x s b = xi ∧
      ((E.supportHistory ω).data.drive ((E.supportHistory ω).input s d)
        ((E.supportHistory ω).pulse s d) (mindValue ((E.supportHistory ω).state s) d)-
      (E.supportHistory ω).data.drive ((E.supportHistory ω).input s b)
        ((E.supportHistory ω).pulse s b) (mindValue ((E.supportHistory ω).state s) b)) = de ∧
      (∑ j ∈ Finset.univ.erase c,
        ((E.supportHistory ω).W s d j-(E.supportHistory ω).W s b j)*(E.supportHistory ω).x s j) = ds)
    (hn : ∀ s ∈ Icc 0 t, detailNoise (E.supportHistory ω) d b c s = 0) :
    detail (E.supportHistory ω) d b c t =
      cornerLevel E.mind.β pc xc xi de ds+
        (detail (E.supportHistory ω) d b c 0-cornerLevel E.mind.β pc xc xi de ds)*
          Real.exp (-cornerRate E.mind.β m pc xc xi*t) := by
  have hd := cornerDenom_pos E.mind.β pc xc xi E.admission.binding_positive
    E.admission.binding_lt_one hp hc hi
  have hprod : cornerDenom E.mind.β pc xc xi * cornerLevel E.mind.β pc xc xi de ds = (1-E.mind.β)*pc*(de-ds) := by
    unfold cornerLevel
    field_simp [ne_of_gt hd]
  have hγ : 0 < cornerRate E.mind.β m pc xc xi := mul_pos hm hd
  have hb := detail_comparison (E.supportHistory ω) d b c hγ ht
    (start := detail (E.supportHistory ω) d b c 0) (e0 := 0) (ε := 0) (noise := 0)
    (w := cornerLevel E.mind.β pc xc xi de ds) (by simp) (by
      intro s hs
      obtain ⟨hM,hp',hc',hd',hb',he,hS⟩ := hh s hs
      have heq : detailResidual (E.supportHistory ω) d b c
          (cornerRate E.mind.β m pc xc xi) (cornerLevel E.mind.β pc xc xi de ds) s = 0 := by
        unfold detailResidual detailForcing detailLoss detailPhi detailMu
        rw [hM,hp',hc',hd',hb',he,hS]
        change m*((1-E.mind.β)*pc*(de-ds)+E.mind.β*(xi-xi)*(pc-_))-
          m*((1-E.mind.β)*pc*xc+E.mind.β*xi)*detail (E.supportHistory ω) d b c s-
          cornerRate E.mind.β m pc xc xi*(cornerLevel E.mind.β pc xc xi de ds-detail (E.supportHistory ω) d b c s) = 0
        change m*((1-E.mind.β)*pc*(de-ds)+E.mind.β*(xi-xi)*(pc-_))-
          m*cornerDenom E.mind.β pc xc xi*detail (E.supportHistory ω) d b c s-
          (m*cornerDenom E.mind.β pc xc xi)*(cornerLevel E.mind.β pc xc xi de ds-detail (E.supportHistory ω) d b c s) = 0
        linear_combination -m*hprod
      rw [heq,abs_zero]) (by intro s hs; rw [hn s hs,abs_zero])
  simp only [zero_mul,zero_div,mul_zero,add_zero] at hb
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))

/-- The separate absent-source corner has the receiver's clock, with no
comparison to an observed V answer. -/
theorem source_corner (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j l : Fin N)
    {m xi t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ s ∈ Icc 0 t, (E.supportHistory ω).gain s = m ∧
      (E.supportHistory ω).x s i = xi ∧ (E.supportHistory ω).p s j = 0 ∧
      (E.supportHistory ω).p s l = 0)
    (hn : ∀ s ∈ Icc 0 t, sourceNoise (E.supportHistory ω) i j l s = 0) :
    source (E.supportHistory ω) i j l t =
      source (E.supportHistory ω) i j l 0*Real.exp (-E.mind.β*m*xi*t) := by
  have hb := source_comparison E ω i j l ht (noise := 0) (by intro s hs; rw [hn s hs,abs_zero])
  dsimp only at hb
  have hmajor : (∫ s in (0 : ℝ)..t,
      doseKernel (ProjectedHistory.loss (E.supportHistory ω) i) t s*
        sourceMajorant (E.supportHistory ω) i j l s) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        obtain ⟨_,_,hj,hl⟩ := hh s hs
        simp only [sourceMajorant,hj,hl,sub_self,abs_zero,mul_zero,zero_mul]
      _ = 0 := by simp
  have hret : doseRetention (ProjectedHistory.loss (E.supportHistory ω) i) t =
      Real.exp (-E.mind.β*m*xi*t) := by
    unfold doseRetention
    have hI : (∫ s in (0 : ℝ)..t, ProjectedHistory.loss (E.supportHistory ω) i s) =
        t*(m*(E.mind.β*xi)) := by
      calc
        _ = ∫ s in (0 : ℝ)..t, m*(E.mind.β*xi) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le ht] at hs
          obtain ⟨hM,hx,_,_⟩ := hh s hs
          simp only [ProjectedHistory.loss,hM,hx]
          rfl
        _ = _ := by simp; ring
    rw [hI]
    congr 1
    ring
  rw [hmajor,hret] at hb
  simp only [mul_zero,add_zero] at hb
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))).trans (mul_comm _ _)
end
end MindFormal.Retelling
