import MindFormal.Example.A699Shared.CommonSymmetry
import MindFormal.Run.ReflectedOU.Coordinates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem zero_gap {a z : ℝ → ℝ} (ha : Continuous a) (hz : Continuous z)
    (he : ∀ t, 0 ≤ t → z t = ∫ s in (0 : ℝ)..t, a s * z s) :
    ∀ t, 0 ≤ t → z t = 0 := by
  intro t ht
  let A : C(HorizonTime t,ℝ) := ⟨fun s ↦ a s,ha.comp continuous_subtype_val⟩
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := ‖A‖) (f' := fun s ↦ a s*z s) hz.continuousOn ?_ ?_ ?_ t ⟨ht,le_rfl⟩
  · intro s hs
    have hd := (intervalIntegral.integral_hasDerivAt_right
      ((ha.mul hz).intervalIntegrable 0 s) ((ha.mul hz).stronglyMeasurableAtFilter _ _)
      (ha.mul hz).continuousAt).hasDerivWithinAt (s := Ici s)
    exact hd.congr (fun u hu ↦ he u (hs.1.trans hu)) (he s hs.1)
  · simpa using he 0 le_rfl
  · intro s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (A.norm_coe_le_norm ⟨s,hs.1,hs.2.le⟩) (norm_nonneg _)

theorem relation_drift_gap (P : Parameters) (u q : Fin 2 → ℝ) (z : State)
    (hr : mindTrace z 0 = mindTrace z 1) (i : Fin 2) :
    assembledDrift (canonicalPresenceData (mind P).drift) u q z (.inl (i,0)) -
      assembledDrift (canonicalPresenceData (mind P).drift) u q z (.inl (i,1)) =
      (-P.β*P.γW*mindActivity z i)*(mindRelation z i 0-mindRelation z i 1) := by
  have h := congrFun hr ()
  change ((_ * mindTrace z 0 () * _ + P.β*mindActivity z i*
    (mindTrace z 0 ()-mindRelation z i 0))*P.γW) -
    ((_ * mindTrace z 1 () * _ + P.β*mindActivity z i*
    (mindTrace z 1 ()-mindRelation z i 1))*P.γW) = _
  rw [h]
  ring

/-- The common relation innovation cancels in each column difference. Both
writers remain in its equation; trace equality leaves a homogeneous linear
equation with zero initial difference, so compact uniqueness makes it zero. -/
theorem ae_relation_columns (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 2,
      mindRelation ((global P G hG ω).state t) i 0 =
        mindRelation ((global P G hG ω).state t) i 1 := by
  filter_upwards [ae_fields P G hG,ae_content_symmetry P G hG] with ω hω hs t ht i
  let R := global P G hG ω
  let z := fun s ↦ mindRelation (R.state s) i 0-mindRelation (R.state s) i 1
  let a := fun s ↦ -P.β*P.γW*mindActivity (R.state s) i
  have hc (j : Coord) : Continuous (fun s ↦ R.state s j) :=
    (continuous_apply j).comp R.state.continuous
  have hz : Continuous z := (hc _).sub (hc _)
  have ha : Continuous a := continuous_const.mul (hc _)
  have he (s : ℝ) (hs0 : 0 ≤ s) : z s = ∫ u in (0:ℝ)..s, a u*z u := by
    have h0 := physicalGlobal_coordinate_equation R s hs0 (.inl (i,0))
    have h1 := physicalGlobal_coordinate_equation R s hs0 (.inl (i,1))
    have hw : R.driver s.toNNReal (.inl (i,0)) = R.driver s.toNNReal (.inl (i,1)) := by
      rw [hω.1,loading_formula,loading_formula]
      rfl
    have hi0 := ReflectedOU.global_coordinate_integrable R ⟨s,hs0⟩ (.inl (i,0))
    have hi1 := ReflectedOU.global_coordinate_integrable R ⟨s,hs0⟩ (.inl (i,1))
    change IntervalIntegrable _ volume 0 s at hi0 hi1
    have hi : (∫ u in (0:ℝ)..s, a u*z u) =
        (∫ u in (0:ℝ)..s, assembledDrift R.data (R.input u) (R.pulse u)
          (R.state u) (.inl (i,0))) -
        (∫ u in (0:ℝ)..s, assembledDrift R.data (R.input u) (R.pulse u)
          (R.state u) (.inl (i,1))) := by
      rw [← intervalIntegral.integral_sub hi0 hi1]
      apply intervalIntegral.integral_congr_Ioo_of_le hs0
      intro u hu
      exact (relation_drift_gap P (R.input u) (R.pulse u) (R.state u)
        (hs u hu.1.le).2.1 i).symm
    rw [hi]
    dsimp only [z]
    change R.state s (.inl (i,0))-R.state s (.inl (i,1)) = _
    rw [h0,h1,hw,global_start P G hG ω]
    change P.W₀+_+_+0-(P.W₀+_+_+0) = _
    ring
  exact sub_eq_zero.mp (zero_gap ha hz he t ht)

theorem ae_all_relations (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin 2,
      mindRelation ((global P G hG ω).state t) i j =
        mindRelation ((global P G hG ω).state t) 0 0 := by
  filter_upwards [ae_content_symmetry P G hG,ae_relation_columns P G hG]
    with ω hs hc t ht i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hc t ht 0).symm
  · exact (hc t ht 1).trans (hs t ht).2.2.2.1.symm
  · exact (hs t ht).2.2.2.1.symm

end
end MindFormal.A699Shared.CommonNoise
