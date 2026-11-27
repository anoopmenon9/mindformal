import MindFormal.Tools.A753ReadRepairs.ClockComparison
import MindFormal.Tools.A739PassageEvaluation.GridFormula

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! SE5's printed dyadic Gaussian integral for a clock `V`: on the grid `z_ℓ = ℓt/2^m`, independent
centered increments of variances `V(z_ℓ) - V(z_{ℓ-1})`, integrated over the event that the grid
reflected values stay below the level. It is the grid survival probability of the clock-read
comparison, and its limit is the continuous survival. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open MindFormal.A699Shared MindFormal.ReflectedOU MindFormal.A739PassageEvaluation
open scoped NNReal ENNReal Topology

/-- SE5's finite Gaussian integral on the dyadic grid of `[0, t]` at level `m` for the clock `V`. -/
def clockGridSurvival (ν x0 α : ℝ) (V : ℝ → ℝ) (c : ℝ → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  ∫ h in {h : Fin (2 ^ m) → ℝ | ∀ l : Fin (2 ^ m),
      gridValue ν x0 c t m h l.succ - gridMin (gridValue ν x0 c t m h) l.succ <
        α * Real.exp (ν * gridTime t m l.succ)},
    ∏ k : Fin (2 ^ m), gaussianPDFReal 0
      (V (gridTime t m k.succ) - V (gridTime t m k.castSucc)).toNNReal (h k)

theorem toNNReal_sub_of_nonneg {p q : ℝ} (hq : 0 ≤ q) :
    (p - q).toNNReal = p.toNNReal - q.toNNReal := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sub_def, Real.coe_toNNReal', Real.coe_toNNReal', Real.coe_toNNReal _ hq]
  rcases le_total 0 p with hp | hp
  · rw [max_eq_left hp]
  · rw [max_eq_right hp, max_eq_right (by linarith), zero_sub,
      max_eq_right (by linarith : -q ≤ 0)]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The grid survival probability of the clock-read comparison is the printed Gaussian integral. -/
theorem clock_grid_survival {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℝ≥0} (hH : 0 < H)
    (ν : ℝ≥0) {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 H) {x0 : ℝ} (hx0 : 0 ≤ x0)
    (K : ClockData H) {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z μ)
    (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (hZ0 : ∀ ω, Z 0 ω = 0) {α : ℝ} (hxα : x0 < α)
    (m : ℕ) :
    μ.real {ω | ¬ sampledQuorum ν (dyadicGrid H.coe_nonneg m)
        ((fun ω (_ : Unit) ↦ clockG ν c hc x0 K Z hZc ω) ω) (fun _ ↦ α) 1} =
      clockGridSurvival ν x0 α K.V c H m := by
  rw [show dyadicGrid H.coe_nonneg m = Finset.univ.image (dyadicPoint H.coe_nonneg m) from rfl,
    clock_grid_law ν hc x0 K hZ hZc hZ0 α (dyadicPoint H.coe_nonneg m)
      (dyadicPoint_strictMono (show (0 : ℝ) < H from hH) m) (dyadicPoint_zero H.coe_nonneg m)]
  let e := MeasurableEquiv.funUnique Unit (Fin (2 ^ m) → ℝ)
  have hpres := (volume_preserving_funUnique Unit (Fin (2 ^ m) → ℝ)).symm
  rw [← hpres.setIntegral_preimage_emb e.symm.measurableEmbedding]
  unfold clockGridSurvival
  simp only [Fintype.prod_unique]
  congr 1
  · congr 1
    ext h
    simp only [mem_preimage, mem_ofPred_eq, finiteGridQuorum, not_exists, not_and]
    change (∀ l (S : Finset Unit), S.card = 1 → ¬ ∀ i ∈ S, α ≤ finiteGridActivity ν
      (fun k ↦ (dyadicPoint H.coe_nonneg m k : ℝ))
      (gridPrimitive (fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..(dyadicPoint H.coe_nonneg m k : ℝ),
        Real.exp ((ν : ℝ) * s) * c s) h) l) ↔ _
    have hval (l : Fin (2 ^ m + 1)) : gridPrimitive (fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..
        (dyadicPoint H.coe_nonneg m k : ℝ), Real.exp ((ν : ℝ) * s) * c s) h l =
        gridValue ν x0 c H m h l := by
      simp only [gridPrimitive, gridValue, targetSupport, gridTime_dyadic]
    have hact (l : Fin (2 ^ m + 1)) : finiteGridActivity ν
        (fun k ↦ (dyadicPoint H.coe_nonneg m k : ℝ))
        (gridPrimitive (fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..(dyadicPoint H.coe_nonneg m k : ℝ),
          Real.exp ((ν : ℝ) * s) * c s) h) l < α ↔
        gridValue ν x0 c H m h l - gridMin (gridValue ν x0 c H m h) l <
          α * Real.exp (ν * gridTime H m l) := by
      have hfun : gridPrimitive (fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..
          (dyadicPoint H.coe_nonneg m k : ℝ), Real.exp ((ν : ℝ) * s) * c s) h =
          gridValue ν x0 c H m h := funext hval
      unfold finiteGridActivity
      dsimp only
      rw [gridPush_eq, gridTime_dyadic, hfun]
      have hE := Real.exp_pos ((ν : ℝ) * gridTime H m l)
      rw [show Real.exp (-(ν : ℝ) * gridTime H m l) = (Real.exp (ν * gridTime H m l))⁻¹ by
        rw [← Real.exp_neg]; ring_nf, ← div_eq_inv_mul, div_lt_iff₀ hE]
      constructor <;> intro hh <;> linarith
    constructor
    · intro hall l
      have h1 := hall l.succ {()} rfl
      push Not at h1
      obtain ⟨_, _, hlt⟩ := h1
      exact (hact l.succ).mp hlt
    · intro hall l S hS hS'
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS
      have hge := hS' () (by simp [hi])
      refine absurd hge (not_le.mpr ((hact l).mpr ?_))
      refine Fin.cases ?_ (fun l ↦ hall l) l
      have h0 : gridValue ν x0 c H m h 0 = x0 := by
        simp [gridValue, gridTime, targetSupport]
      have hinf : (Finset.univ.filter (· ≤ (0 : Fin (2 ^ m + 1)))).inf' ⟨0, by simp⟩
          (gridValue ν x0 c H m h) = gridValue ν x0 c H m h 0 := by
        apply le_antisymm
        · exact Finset.inf'_le _ (by simp)
        · apply Finset.le_inf'
          intro k hk
          have : k = 0 := by simpa using hk
          rw [this]
      have hm0 : gridMin (gridValue ν x0 c H m h) 0 = min 0 x0 := by
        unfold gridMin
        rw [hinf, h0]
      have hz : gridTime H m 0 = 0 := by simp [gridTime]
      rw [h0, hm0, min_eq_left hx0, sub_zero, hz, mul_zero, Real.exp_zero, mul_one]
      exact hxα
  · funext h
    apply Finset.prod_congr rfl
    intro k _
    congr 1
    rw [← gridTime_dyadic, ← gridTime_dyadic,
      toNNReal_sub_of_nonneg (K.nonneg (dyadicPoint H.coe_nonneg m k.castSucc).2)]
    rfl

/-- SE5 for the clock-read comparison: the printed Gaussian integrals converge to one minus the
passage probability. -/
theorem clock_grid_formula {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℝ≥0} (hH : 0 < H)
    (ν : ℝ≥0) {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 H)
    (hcn : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ c s) {x0 : ℝ} (hx0 : 0 ≤ x0) (K : ClockData H)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z μ) (hZm : ∀ v, Measurable (Z v))
    (hZc : ∀ ω, Continuous fun v ↦ Z v ω) (hZ0 : ∀ ω, Z 0 ω = 0) {α : ℝ} (hxα : x0 < α) :
    Tendsto (fun m ↦ clockGridSurvival ν x0 α K.V c H m) atTop
      (𝓝 (1 - μ.real {ω | ∃ t, α ≤ liftedActivity ν (clockG ν c hc x0 K Z hZc ω) t})) := by
  have hα : 0 < α := lt_of_le_of_lt hx0 hxα
  have h := clock_grid_limit hH ν hc hcn hx0 K hZ hZm hZc hZ0 hα
  have hset : {ω | ∃ t : HorizonTime (H : ℝ), ∃ s : Finset Unit, s.card = 1 ∧ ∀ i ∈ s,
      (fun _ : Unit ↦ α) i ≤ liftedActivity ν
        ((fun ω (_ : Unit) ↦ clockG ν c hc x0 K Z hZc ω) ω i) t} =
      {ω | ∃ t, α ≤ liftedActivity ν (clockG ν c hc x0 K Z hZc ω) t} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨t, s, hs, hi⟩
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hs
      exact ⟨t, hi () (by simp [hu])⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, {()}, rfl, fun _ _ ↦ ht⟩
  rw [hset] at h
  exact h.congr fun m ↦ clock_grid_survival hH ν hc hx0 K hZ hZc hZ0 hxα m

end
end MindFormal.A753ReadRepairs
