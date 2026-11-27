import MindFormal.Example.A617Settling.ResidualCrossing
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The actual forecast coefficient cannot remain zero on an initial
positive interval. Otherwise D4 would make activity locally Lipschitz,
contradicting its original positive Brownian innovation and floor regulator. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_forecast_nonzero (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∀ᵐ ω ∂G.μ, ∀ δ : ℝ≥0, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
      presenceRate ((native ε hε G complete s a ω).state t) -
        presence ((native ε hε G complete s a ω).state t) ≠ 0 := by
  let : IsProbabilityMeasure G.μ := G.probability
  let jx : A × UnconfinedLearning.Coord := (a, .inr (.inl 0))
  let jv : A × UnconfinedLearning.Coord := (a, .inr (.inr (.inl (0,0,()))))
  let jw : A × UnconfinedLearning.Coord := (a, .inr (.inr (.inl (0,1,()))))
  have hτ : IsStoppingTime G.filtration (fun _ : Ω ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) :=
    isStoppingTime_const _ 0
  filter_upwards [stopping_cone_dominates (groundBrownian G) jx jv jw
    (by simp [jx,jv]) (by simp [jx,jw]) hτ,
    native_activity_innovation ε hε G complete s a] with ω hc hi δ hδ
  let R := native ε hε G complete s a ω
  let H : ℝ≥0 := min (δ / 2) 1
  have hH : 0 < H := lt_min (by positivity) (by norm_num)
  have hHδ : H < δ := (min_le_left _ _).trans_lt (by exact half_lt_self hδ)
  have hH1 : H ≤ 1 := min_le_right _ _
  by_contra hn
  push Not at hn
  have hfc : Continuous (fun t : ℝ ↦ presenceRate (R.state t) - presence (R.state t)) := by
    have hr (t : ℝ) : 0 ≤ trace (R.state t) :=
      (R.realPath t).property.2 0 ()
    have hx : Continuous (fun t : ℝ ↦ activity (R.state t)) := by
      unfold activity mindActivity
      fun_prop
    have hrc : Continuous (fun t : ℝ ↦ trace (R.state t)) := by
      unfold trace mindTrace
      fun_prop
    exact ((hx.sub hrc).div ((continuous_const.add hrc).pow 2)
      (fun t ↦ pow_ne_zero 2 (by
        change 1 + trace (R.state t) ≠ 0
        linarith [hr t]))).sub
        (hrc.div (continuous_const.add hrc) (fun t ↦ by
          change 1 + trace (R.state t) ≠ 0
          linarith [hr t]))
  have hzero : Icc (0 : ℝ) H ⊆ {t | presenceRate (R.state t) - presence (R.state t) = 0} := by
    rw [← closure_Ioo (show (0 : ℝ) ≠ H from (show (0 : ℝ) < H from hH).ne)]
    apply closure_minimal _ (isClosed_eq hfc continuous_const)
    intro t ht
    exact hn ⟨t,ht.1.le⟩ ht.1 (lt_trans ht.2 hHδ)
  obtain ⟨K, hK, hb⟩ := nativeDrift_locally_bounded ε hε G complete s a ω H
  have hb' (u : ℝ≥0) (hu : u ≤ H) :
      ‖assembledDrift R.data (R.input u) (R.pulse u) (R.state u)‖ ≤ K := hb u hu
  let r₀ := trace (R.state 0)
  have hr₀ : 0 ≤ r₀ := (R.realPath 0).property.2 0 ()
  let L := (2 + 2 * r₀ + K) * K
  obtain ⟨t, ht0, htH, hcone⟩ := hc ε hε (K + L) H hH
  have ht1 : (t : ℝ) ≤ 1 := htH.le.trans hH1
  have hr : 0 ≤ trace (R.state t) := (R.realPath t).property.2 0 ()
  have htr := R.coordinate_increment_bound (.inr (.inr (.inr (0,())))) rfl hb'
    0 t bot_le htH.le
  change |trace (R.state t) - trace (R.state 0) -
    (mindTrace (R.driver t) 0 () - mindTrace (R.driver 0) 0 ())| ≤ _ at htr
  rw [R.driver_trace, R.driver_trace] at htr
  simp only [sub_self, sub_zero, NNReal.coe_zero] at htr
  have htK := (abs_le.mp htr).2
  have he (u : ℝ≥0) (hu : u ≤ H) : activity (R.state u) =
      2 * trace (R.state u) + trace (R.state u)^2 := by
    have hf := hzero ⟨u.coe_nonneg,hu⟩
    change presenceRate (R.state u) - presence (R.state u) = 0 at hf
    have hru : 0 ≤ trace (R.state u) := (R.realPath u).property.2 0 ()
    unfold presenceRate presence at hf
    field_simp [show 1 + trace (R.state u) ≠ 0 by linarith] at hf
    nlinarith only [hf]
  have hupper : activity (R.state t) - activity (R.state 0) ≤ L * t := by
    have he0 := he 0 bot_le
    simp only [NNReal.coe_zero] at he0
    rw [he t htH.le, he0]
    calc
      _ = (2 + trace (R.state t) + r₀) * (trace (R.state t) - r₀) := by dsimp [r₀]; ring
      _ ≤ (2 + trace (R.state t) + r₀) * (K * t) :=
        mul_le_mul_of_nonneg_left htK (by positivity)
      _ ≤ (2 + 2 * r₀ + K) * (K * t) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : K * (t : ℝ) ≤ K := mul_le_of_le_one_right hK ht1
        dsimp only [r₀] at *
        linarith only [htK,this]
      _ = L * t := by dsimp [L]; ring
  have hx := R.activity_increment_bound 0 hb' 0 t bot_le htH.le
  change (native ε hε G complete s a ω).driver t _ -
    (native ε hε G complete s a ω).driver 0 _ - _ ≤ _ at hx
  rw [hi,hi,← mul_sub] at hx
  simp only [NNReal.coe_zero,sub_zero] at hx
  simp only [BrownianFiltration.futureAt, BrownianFiltration.future, zero_add,
    jx,jv,jw] at hcone
  have habs : 0 ≤ |G.brownian (a,.inr (.inr (.inl (0,0,())))) t ω -
      G.brownian (a,.inr (.inr (.inl (0,0,())))) 0 ω| +
      |G.brownian (a,.inr (.inr (.inl (0,1,())))) t ω -
        G.brownian (a,.inr (.inr (.inl (0,1,())))) 0 ω| := by positivity
  dsimp only [activity] at hupper
  nlinarith only [hcone,hx,hupper,mul_nonneg hε.le habs]

end
end MindFormal.A617Settling.Residual
