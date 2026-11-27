import MindFormal.Example.A595Carried.ScalarPreparations
import MindTag

set_option linter.style.header false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal

def initialWriter {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (i j : Fin N) (ω : Ω) : ℝ :=
  assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
    ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inl (i,j))

/-- 12.24.1. P: every real grounded beta in (0,1), every positive constant
innovation scale, a completed original finite Brownian ground, and any finite
episode calendar. H: these are admission and ground data only. Both native
experiments below are constructed, with one instance, the same positive link,
activity 1/4 and trace w, thresholds above that activity, and bounded constant
sensory preparations 0 and w/2. C: admission, actual entering states and absent
entering pulses, opposite conditional mean infinitesimal II writers, and zero
conditional means for every original structural innovation increment. Both II
terms, III, D4 and activity reflection remain in the continued native run.
No future activity or trace path is held. Supplied proof steps: none. -/
@[clause "12.24" 1]
theorem result_12_24_1_L598 {Ω : Type*} [MeasurableSpace Ω]
    {β ε : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (C : EpisodeCalendar) :
    InstanceAdmission (scalarMind β ε) ∧ ∀ w : ℝ, ∀ hw : 0 < w,
      let Eminus := scalarExperiment hβ hβ1 hε (le_of_lt hw) (le_refl 0) G hG C
      let Eplus := scalarExperiment hβ hβ1 hε (le_of_lt hw) (half_pos hw).le G hG C
      Eminus.mind = Eplus.mind ∧
      (∀ ω, (Eminus.supportHistory ω).state 0 = scalarState w ∧
        (Eplus.supportHistory ω).state 0 = scalarState w ∧
        (Eminus.supportHistory ω).pulse 0 = 0 ∧ (Eplus.supportHistory ω).pulse 0 = 0) ∧
      (G.μ[initialWriter Eminus 0 0 | G.filtration 0] =ᵐ[G.μ]
        fun _ ↦ -(1 - β) * w ^ 2 / 4) ∧
      (G.μ[initialWriter Eplus 0 0 | G.filtration 0] =ᵐ[G.μ]
        fun _ ↦ (1 - β) * w ^ 2 / 4) ∧
      -(1 - β) * w ^ 2 / 4 < 0 ∧ 0 < (1 - β) * w ^ 2 / 4 ∧
      (∀ s t : ℝ≥0, s ≤ t → t ≤ C.boundary 4 →
        (G.μ[fun ω ↦ Eminus.ownPath t ω (.inl (0,0)) -
          Eminus.ownPath s ω (.inl (0,0)) | G.filtration s] =ᵐ[G.μ] 0) ∧
        (G.μ[fun ω ↦ Eplus.ownPath t ω (.inl (0,0)) -
          Eplus.ownPath s ω (.inl (0,0)) | G.filtration s] =ᵐ[G.μ] 0)) := by
  refine ⟨scalarMind_admitted hβ hβ1 hε, ?_⟩
  intro w hw
  dsimp only
  refine ⟨rfl, fun ω ↦ ⟨scalar_initial hβ hβ1 hε hw.le (le_refl 0) G hG C ω,
    scalar_initial hβ hβ1 hε hw.le (half_pos hw).le G hG C ω,
    scalar_initial_pulse hβ hβ1 hε hw.le (le_refl 0) G hG C ω,
    scalar_initial_pulse hβ hβ1 hε hw.le (half_pos hw).le G hG C ω⟩, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [scalar_native_write_mean hβ hβ1 hε hw.le (le_refl 0) G hG C] with ω h
    exact h.trans (by ring)
  · filter_upwards [scalar_native_write_mean hβ hβ1 hε hw.le (half_pos hw).le G hG C] with ω h
    exact h.trans (by ring)
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hw))
      (by norm_num)
  · exact div_pos (mul_pos (by linarith) (sq_pos_of_pos hw)) (by norm_num)
  · intro s t hst ht
    exact ⟨scalar_own_innovation_mean hβ hβ1 hε hw.le (le_refl 0) G hG C hst ht,
      scalar_own_innovation_mean hβ hβ1 hε hw.le (half_pos hw).le G hG C hst ht⟩

/-- 12.24.2. P: the same admitted scalar preparations for any grounded
beta; V is differentiable on a positive interval. H: V's derivative is
nonpositive along each of the two exact conditional mean writes at every
point of that interval. These are the definition of a common decreasing
measure, not a supplied vanishing derivative or constant measure. C: its
derivative vanishes everywhere, V is constant throughout the interval, and
neither nonzero write can give strict descent there. Thus no nonconstant
differentiable common strict descent measure exists on positive links.
Supplied proof steps: none. -/
@[clause "12.24" 2]
theorem result_12_24_2_L598 {β a b : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (ha : 0 ≤ a) (V : ℝ → ℝ) (hV : DifferentiableOn ℝ V (Ioo a b))
    (hm : ∀ w ∈ Ioo a b, deriv V w * (-(1 - β) * w ^ 2 / 4) ≤ 0)
    (hp : ∀ w ∈ Ioo a b, deriv V w * ((1 - β) * w ^ 2 / 4) ≤ 0) :
    (∀ ε : ℝ, 0 < ε → InstanceAdmission (scalarMind β ε)) ∧
    (∀ w ∈ Ioo a b, deriv V w = 0 ∧
      deriv V w * (-(1 - β) * w ^ 2 / 4) = 0 ∧ deriv V w * ((1 - β) * w ^ 2 / 4) = 0) ∧
    (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, V x = V y) := by
  have hz : ∀ w ∈ Ioo a b, deriv V w = 0 := by
    intro w hw
    have hw0 : 0 < w := lt_of_le_of_lt ha hw.1
    have hc : 0 < (1 - β) * w ^ 2 / 4 :=
      div_pos (mul_pos (by linarith) (sq_pos_of_pos hw0)) (by norm_num)
    have hn : 0 ≤ deriv V w := by
      by_contra h
      have hneg := mul_pos_of_neg_of_neg (lt_of_not_ge h) (neg_neg_of_pos hc)
      have he : -(1 - β) * w ^ 2 / 4 = -((1 - β) * w ^ 2 / 4) := by ring
      rw [← he] at hneg
      exact (not_lt_of_ge (hm w hw)) hneg
    have hpos : deriv V w ≤ 0 := by
      by_contra h
      exact (not_lt_of_ge (hp w hw)) (mul_pos (lt_of_not_ge h) hc)
    exact le_antisymm hpos hn
  refine ⟨fun ε hε ↦ scalarMind_admitted hβ hβ1 hε,
    fun w hw ↦ ⟨hz w hw, by rw [hz w hw, zero_mul], by rw [hz w hw, zero_mul]⟩, ?_⟩
  intro x hx y hy
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected hV hz hx hy

end
end MindFormal.A595Carried
