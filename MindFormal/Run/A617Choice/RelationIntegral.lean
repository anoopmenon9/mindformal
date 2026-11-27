import MindFormal.Run.A617Choice.RelationLoss

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration OwnNoiseToolkit
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def relationForwardIntegral (a : A) (i j : Fin (N a))
    (k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (relationForwardLoss E a i j k).integral (B := B)
    ((E.equations.window k).rows a (.inl (i, j))) t ω

theorem relationForwardIntegral_parts (a : A) (i j : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ k →
      relationForwardIntegral E a i j k t ω =
        Real.exp (∫ s in (0 : ℝ)..(t : ℝ), relationLoss E a i j ω s) *
          GivenCompleteHistory.innovation E k a (.inl (i, j)) ω t -
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (∫ u in (0 : ℝ)..s, relationLoss E a i j ω u) *
            relationLoss E a i j ω s * GivenCompleteHistory.innovation E k a (.inl (i, j)) ω s := by
  filter_upwards [relationForwardLoss_native E a i j,
    ae_all_iff.mpr fun k : ℕ ↦ (relationForwardLoss E a i j k).integral_parts hB
      ((E.equations.window k).rows a (.inl (i, j))),
    ae_all_iff.mpr fun k : ℕ ↦ rowCont_finite hB k
      ((E.equations.window k).rows a (.inl (i, j)))]
    with ω hl hi hn k t ht
  have he : (fun s ↦ (relationForwardLoss E a i j k).coefficient s ω) =
      relationLoss E a i j ω := funext (hl k)
  have hh := hi k t ht
  simp_rw [he] at hh
  change relationForwardIntegral E a i j k t ω = _ at hh
  rw [hh]
  simp only [integratedLossFactor, integratedLoss, GivenCompleteHistory.innovation]
  rw [Real.toNNReal_coe, hn k t]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [hn k s.toNNReal, hl k s]
  ring

theorem native_relation_integrating_factor
    (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (i j : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      relationCurve E a i j ω t =
        Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), relationLoss E a i j ω s) *
          (relationCurve E a i j ω 0 +
            (∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (∫ u in (0 : ℝ)..s, relationLoss E a i j ω u) *
                relationForce E a i j ω s) + relationForwardIntegral E a i j k t ω) := by
  filter_upwards [native_bank_transport E boundary,
    GivenCompleteHistory.coordinate_dynamics E,
    GivenCompleteHistory.innovation_continuous E,
    relationForwardIntegral_parts E a i j, relationForwardLoss_native E a i j]
    with ω hb hd hc hn hl k t ht
  have htk : t ≤ (k : ℝ≥0) := ht.trans ((E.equations.window k).time_le ω)
  have hμ : IntervalIntegrable (relationLoss E a i j ω) volume 0 (t : ℝ) := by
    have he : relationLoss E a i j ω =
        fun s ↦ (relationForwardLoss E a i j t).coefficient s ω := (funext (hl t)).symm
    rw [he]
    exact (relationForwardLoss E a i j t).integrable ω
  have hw : Continuous (relationCurve E a i j ω) := by
    change Continuous (fun s : ℝ ↦ E.observed.path a s.toNNReal ω (.inl (i, j)))
    exact (continuous_apply _).comp ((E.observed.continuous a ω).comp continuous_real_toNNReal)
  have hf : IntervalIntegrable (relationForce E a i j ω) volume 0 (t : ℝ) := by
    have hi := ((hd k a t ht (.inl (i, j))).1).add
      (hμ.mul_continuousOn hw.continuousOn)
    convert hi using 1
    funext s
    have hh := relation_drift_split E a i j ω s
    linarith
  have hh := linear_variation t.coe_nonneg (relationCurve E a i j ω)
    (GivenCompleteHistory.innovation E k a (.inl (i, j)) ω)
    (relationLoss E a i j ω) (relationForce E a i j ω) hμ hf hw (hc k a _) (W0 :=
      relationCurve E a i j ω 0) (by
        intro s hs
        have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have he' := (hb k a s.toNNReal (hst.trans ht)).1 i j
        rw [Real.coe_toNNReal _ hs.1] at he'
        change relationCurve E a i j ω s = relationCurve E a i j ω 0 + _ + _
        have hw' : relationCurve E a i j ω s = relationCurve E a i j ω 0 +
            (∫ u in (0 : ℝ)..s, GivenCompleteHistory.writer E a ω u.toNNReal (.inl (i, j))) +
              GivenCompleteHistory.innovation E k a (.inl (i, j)) ω s := by
          simpa only [relationCurve, mindRelation, Real.toNNReal_zero] using he'
        rw [hw']
        congr 2
        apply intervalIntegral.integral_congr
        intro u _
        exact relation_drift_split E a i j ω u)
  rw [ ← hn k t htk] at hh
  exact hh

end
end MindFormal.A617Choice
