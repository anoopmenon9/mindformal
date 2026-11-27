import MindFormal.Example.CompanionTransactions.KernelWitness.Native
import MindFormal.Tools.CompanionTransactions.QuadraticFactor
import MindFormal.Run.WritingVariation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionTransactions.KernelWitness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def difference (z : State) : ℝ := mindValue z 0 0 () - mindValue z 0 1 ()

def presenceRate (z : State) : ℝ :=
  (mindActivity z 0 - mindTrace z 0 ()) / (1 + mindTrace z 0 ())^2

theorem presence_rate (P : Parameters) (z : State) (hz : PhysicalMindState z)
    (i : Fin 2) :
    assembledPresenceRate (mind P).drift z i =
      (mindActivity z i - mindTrace z i ()) / (1 + mindTrace z i ())^2 := by
  change (∑ l : Unit, canonicalPresenceGradient (PageFamily.presence true)
    (mindTrace z i) l * 1 * (mindActivity z i - mindTrace z i l)) = _
  simp only [Fintype.sum_unique, canonicalPresenceGradient]
  rw [PageFamily.presence_fderiv true (mindTrace z i) (hz.2 i)]
  simp
  ring

theorem drift_difference (P : Parameters) (u q : Fin 2 → ℝ) (z : State)
    (hz : PhysicalMindState z)
    (hx : mindActivity z 1 = mindActivity z 0)
    (hr : mindTrace z 1 = mindTrace z 0)
    (hv : mindValue z 1 = mindValue z 0) :
    difference (assembledDrift (mind P).drift u q z) =
      PageFamily.presence true (mindTrace z 0) * (u 0 - u 1) +
      2 * PageFamily.presence true (mindTrace z 0) *
        (presenceRate z - PageFamily.presence true (mindTrace z 0)) * difference z := by
  have hd (j : Fin 2) : assembledPresenceRate (mind P).drift z j = presenceRate z := by
    rw [presence_rate P z hz]
    fin_cases j
    · rfl
    · change (mindActivity z 1 - mindTrace z 1 ()) / (1 + mindTrace z 1 ())^2 = _
      rw [hx,hr]; rfl
  change _ * 1 * (u 0 + ∑ j : Fin 2, (_ - _ / 1) * mindValue z j 0 ()) -
    _ * 1 * (u 1 + ∑ j : Fin 2, (_ - _ / 1) * mindValue z j 1 ()) = _
  simp only [div_one,mul_one,Fin.sum_univ_two]
  change PageFamily.presence true (mindTrace z 0) *
    (u 0 + ((_ - PageFamily.presence true (mindTrace z 0)) * mindValue z 0 0 () +
      (_ - PageFamily.presence true (mindTrace z 1)) * mindValue z 1 0 ())) -
    PageFamily.presence true (mindTrace z 0) *
    (u 1 + ((_ - PageFamily.presence true (mindTrace z 0)) * mindValue z 0 1 () +
      (_ - PageFamily.presence true (mindTrace z 1)) * mindValue z 1 1 ())) = _
  rw [hr,hv,hd 0,hd 1]
  unfold difference
  ring

variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Parameters) (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
  (W : ConstructedWorld (mind P) G)

theorem presence_continuous (ω : Ω) : Continuous (presence (global P G hG W ω)) := by
  apply (PageFamily.presence_lipschitz true).continuousOn.comp_continuous
    (by unfold mindTrace; fun_prop) (fun t ↦ ?_)
  exact ((global P G hG W ω).realPath t).property.2 0

theorem presenceRate_continuous (ω : Ω) :
    Continuous (fun t ↦ presenceRate ((global P G hG W ω).state t)) := by
  unfold presenceRate mindActivity mindTrace
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  apply pow_ne_zero
  have h := ((global P G hG W ω).realPath t).property.2 0 ()
  change 0 ≤ (global P G hG W ω).state t (.inr (.inr (.inr (0,())))) at h
  linarith

theorem presence_derivative (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (presence (global P G hG W ω))
      (presenceRate ((global P G hG W ω).state t)) (Ici 0) t := by
  let R := global P G hG W ω
  have hd := physicalGlobal_trace_derivative R t ht 0 ()
  have he : R.data.rate () = 1 := rfl
  rw [he,one_mul] at hd
  have hr := (R.realPath t).property.2 0 ()
  have hc := hd.div (hd.const_add 1) (show 1 + mindTrace (R.state t) 0 () ≠ 0 by positivity)
  change HasDerivWithinAt (presence R) _ (Ici 0) t at hc
  convert hc using 1
  unfold presenceRate
  congr 1
  ring

theorem presence_zero (ω : Ω) : presence (global P G hG W ω) 0 = 1 / 2 := by
  unfold presence
  rw [global_start]
  change Saturation.ratio (1 : ℝ) = 1 / 2
  norm_num [Saturation.ratio]

/-- Exact III after subtracting its two live value components. The original
common value innovation cancels; the full residual and the actual primary
input remain. No acceptance or scalar trajectory is supplied. -/
theorem ae_variation : ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
    difference ((global P G hG W ω).state t) =
      quadraticFactor (presence (global P G hG W ω)) t *
        (-1 + ∫ s in (0 : ℝ)..t,
          (quadraticFactor (presence (global P G hG W ω)) s)⁻¹ *
          presence (global P G hG W ω) s *
          ((global P G hG W ω).input s 0 - (global P G hG W ω).input s 1)) := by
  filter_upwards [ae_fields P G hG W,ae_content_symmetry P G hG W] with ω hω hs t ht
  let R := global P G hG W ω
  let p := presence R
  let r := fun s ↦ presenceRate (R.state s)
  let w := fun s ↦ difference (R.state s)
  let μ := fun s ↦ 2*p s*(p s-r s)
  let F := fun s ↦ p s*(R.input s 0-R.input s 1)
  have hp : Continuous p := presence_continuous P G hG W ω
  have hr : Continuous r := presenceRate_continuous P G hG W ω
  have hw : Continuous w := by unfold w difference mindValue; fun_prop
  have hμ : Continuous μ := (continuous_const.mul hp).mul (hp.sub hr)
  have hd (s : ℝ) (hs0 : 0 ≤ s) :
      difference (assembledDrift R.data (R.input s) (R.pulse s) (R.state s)) =
        F s-μ s*w s := by
    have he := hs s hs0
    change difference (assembledDrift (mind P).drift _ _ _) = _
    rw [drift_difference P _ _ (R.state s) (R.realPath s).property he.1 he.2.1 he.2.2]
    change p s*(R.input s 0-R.input s 1)+2*p s*(r s-p s)*w s = _
    dsimp only [F,μ]
    ring
  have hi (s : ℝ) (hs0 : 0 ≤ s) :
      IntervalIntegrable (fun u ↦ difference
        (assembledDrift R.data (R.input u) (R.pulse u) (R.state u))) volume 0 s :=
    (physicalGlobal_drift_coordinate_integrable R (.inr (.inr (.inl (0,0,())))) le_rfl hs0).sub
      (physicalGlobal_drift_coordinate_integrable R (.inr (.inr (.inl (0,1,())))) le_rfl hs0)
  have hF : IntervalIntegrable F volume 0 t := by
    apply ((hi t ht).add ((hμ.mul hw).intervalIntegrable 0 t)).congr
    intro s hs'
    rw [uIoc_of_le ht] at hs'
    dsimp only
    rw [hd s hs'.1.le]
    simp only [Pi.mul_apply]
    ring
  have heq (s : ℝ) (hs' : s ∈ Icc 0 t) :
      w s = -1 + (∫ u in (0 : ℝ)..s, F u-μ u*w u) + 0 := by
    have h0 := physicalGlobal_increment R (.inr (.inr (.inl (0,0,())))) rfl le_rfl hs'.1
    have h1 := physicalGlobal_increment R (.inr (.inr (.inl (0,1,())))) rfl le_rfl hs'.1
    have hn (a : ℝ≥0) :
        R.driver a (.inr (.inr (.inl (0,0,())))) =
          R.driver a (.inr (.inr (.inl (0,1,())))) := by
      change (global P G hG W ω).driver a _ = (global P G hG W ω).driver a _
      rw [hω.1 a,driver_coordinates,driver_coordinates]
    rw [hn s.toNNReal,hn (0 : ℝ).toNNReal] at h0
    have hz : w 0 = -1 := by
      dsimp [w]
      rw [global_start]
      norm_num [difference,mindValue,startValue]
    have hI : (∫ u in (0 : ℝ)..s, F u-μ u*w u) =
        ∫ u in (0 : ℝ)..s, difference
          (assembledDrift R.data (R.input u) (R.pulse u) (R.state u)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hs'.1] at hu
      exact (hd u hu.1).symm
    rw [hI]
    unfold difference mindValue
    rw [intervalIntegral.integral_sub
      (physicalGlobal_drift_coordinate_integrable R _ le_rfl hs'.1)
      (physicalGlobal_drift_coordinate_integrable R _ le_rfl hs'.1)]
    change R.state s _-R.state s _ = _
    change R.state 0 _-R.state 0 _ = -1 at hz
    linarith
  have hv := linear_variation ht w (fun _ ↦ 0) μ F
    (hμ.intervalIntegrable 0 t) hF hw continuous_const heq
  simp only [mul_zero,intervalIntegral.integral_zero,sub_self,add_zero] at hv
  rw [← quadratic_factor_eq_loss p r hp hr
    (fun s hs0 ↦ presence_derivative P G hG W ω hs0) ht] at hv
  change w t = quadraticFactor p t *
    (-1 + ∫ s in (0 : ℝ)..t, (quadraticFactor p s)⁻¹*p s*(R.input s 0-R.input s 1))
  rw [hv]
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs'
  rw [uIcc_of_le ht] at hs'
  dsimp only
  rw [quadratic_factor_eq_loss p r hp hr
    (fun a ha ↦ presence_derivative P G hG W ω ha) hs'.1,Real.exp_neg,inv_inv]
  dsimp only [F,μ]
  ring

theorem factor_bounds (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    0 < quadraticFactor (presence (global P G hG W ω)) t ∧
      Real.exp (-1/4-2*t) ≤ quadraticFactor (presence (global P G hG W ω)) t ∧
      quadraticFactor (presence (global P G hG W ω)) t ≤ Real.exp (3/4) ∧
      quadraticFactor (presence (global P G hG W ω)) t < Real.exp 1 := by
  apply quadratic_factor_bounds _ (presence_continuous P G hG W ω)
    (presence_zero P G hG W ω) ht
  intro s hs
  have h := presence_bounds P G hG W ω s hs.1
  exact ⟨h.1.le,h.2.1.le⟩

end
end MindFormal.CompanionTransactions.KernelWitness
