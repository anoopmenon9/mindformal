import MindFormal.Tools.A739PassageEvaluation.HeldBracket
import MindFormal.Tools.A699Shared.QuorumIntegralLimit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G10, SE4 and SE5 for the comparison with a moving deterministic target. SE4:
the comparison is the reflected integrating-factor formula
`x(z) = e^{-νz}(𝒢(z) - min{0, inf_{w ≤ z} 𝒢(w)})`, `𝒢(z) = x⁰ + 𝒜(z) + Z(𝒱(z))`, with
`Z` a standard Brownian motion and `𝒱(z) = χ²(e^{2νz}-1)/(2ν)` the noise clock. SE5:
the passage probability is one minus the limit of the explicit dyadic Gaussian
integrals of the grid survival events, SF9's limit read for one comparison. -/

namespace MindFormal.A739PassageEvaluation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open MindFormal.DeterministicBrownianShift MindFormal.DeterministicBrownianShift.Joint
open MindFormal.A699Shared MindFormal.ReflectedOU
open scoped NNReal ENNReal Topology

/-- SE4's noise clock `𝒱(z) = χ²(e^{2νz}-1)/(2ν)` at constant norm `χ`. -/
def noiseClock (ν χ z : ℝ) : ℝ := χ ^ 2 * (Real.exp (2 * ν * z) - 1) / (2 * ν)

/-- SE4's integrated target support `𝒜(z) = ν∫₀^z e^{νw} 𝒯(w) dw`. -/
def targetSupport (ν : ℝ) (c : ℝ → ℝ) (z : ℝ) : ℝ := ν * ∫ w in (0 : ℝ)..z, Real.exp (ν * w) * c w

/-- SE5's dyadic grid time `z_ℓ = ℓ t / 2^m`. -/
def gridTime (t : ℝ) (m : ℕ) (l : Fin (2 ^ m + 1)) : ℝ := t * l / 2 ^ m

/-- SE5's grid value `𝒢_ℓ = x⁰ + 𝒜(z_ℓ) + h₁ + ⋯ + h_ℓ`. -/
def gridValue (ν x0 : ℝ) (c : ℝ → ℝ) (t : ℝ) (m : ℕ) (h : Fin (2 ^ m) → ℝ)
    (l : Fin (2 ^ m + 1)) : ℝ :=
  x0 + targetSupport ν c (gridTime t m l) + Fin.partialSum h l

/-- SE5's running grid minimum `ℒ_ℓ = min(0, 𝒢₀, …, 𝒢_ℓ)`. -/
def gridMin {n : ℕ} (u : Fin (n + 1) → ℝ) (l : Fin (n + 1)) : ℝ :=
  min 0 ((Finset.univ.filter (· ≤ l)).inf' ⟨l, by simp⟩ u)

/-- SE5's finite Gaussian integral on the dyadic grid of `[0, t]` at level `m`:
the product of the centered increment densities of variances `𝒱(z_ℓ) - 𝒱(z_{ℓ-1})`
over the survival event `𝒢_ℓ - ℒ_ℓ < α e^{ν z_ℓ}`, `ℓ = 1, …, 2^m`. -/
def gridSurvival (ν χ x0 α : ℝ) (c : ℝ → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  ∫ h in {h : Fin (2 ^ m) → ℝ | ∀ l : Fin (2 ^ m),
      gridValue ν x0 c t m h l.succ - gridMin (gridValue ν x0 c t m h) l.succ <
        α * Real.exp (ν * gridTime t m l.succ)},
    ∏ k : Fin (2 ^ m), gaussianPDFReal 0
      (noiseClock ν χ (gridTime t m k.succ) - noiseClock ν χ (gridTime t m k.castSucc)).toNNReal
        (h k)

/-- The finite running reflection's push is minus the running grid minimum. -/
theorem gridPush_eq {n : ℕ} (u : Fin (n + 1) → ℝ) (l : Fin (n + 1)) :
    (((Finset.univ.sup fun k : Fin (n + 1) ↦ Real.toNNReal (-u (min k l)) : ℝ≥0) : ℝ)) =
      -gridMin u l := by
  classical
  set S := Finset.univ.filter (· ≤ l) with hS
  have hSne : S.Nonempty := ⟨l, by simp [S]⟩
  set m := S.inf' hSne u with hm
  have hgm : gridMin u l = min 0 m := rfl
  obtain ⟨k0, hk0, hk0m⟩ := Finset.exists_mem_eq_inf' hSne u
  have hk0l : k0 ≤ l := (Finset.mem_filter.mp hk0).2
  have hle : ∀ k, m ≤ u (min k l) := fun k ↦
    Finset.inf'_le (s := S) u (show min k l ∈ S from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_le_right k l⟩)
  rw [hgm]
  apply le_antisymm
  · have h : (Finset.univ.sup fun k : Fin (n + 1) ↦ Real.toNNReal (-u (min k l))) ≤
        Real.toNNReal (-min 0 m) := by
      apply Finset.sup_le
      intro k _
      apply Real.toNNReal_le_toNNReal
      linarith [hle k, min_le_right (0 : ℝ) m]
    calc _ ≤ ((Real.toNNReal (-min 0 m) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h
      _ = -min 0 m := Real.coe_toNNReal _ (by linarith [min_le_left (0 : ℝ) m])
  · have hk := Finset.le_sup (f := fun k : Fin (n + 1) ↦ Real.toNNReal (-u (min k l)))
      (Finset.mem_univ k0)
    have h1 := NNReal.coe_le_coe.mpr hk
    have hu : u (min k0 l) = m := by rw [min_eq_left hk0l, hm, hk0m]
    simp only [hu] at h1
    rcases le_total 0 m with h | h
    · rw [min_eq_left h, neg_zero]
      exact NNReal.coe_nonneg _
    · rw [min_eq_right h]
      exact (Real.le_coe_toNNReal (-m)).trans h1

theorem gridTime_dyadic {H : ℝ≥0} (m : ℕ) (l : Fin (2 ^ m + 1)) :
    ((dyadicPoint H.coe_nonneg m l : HorizonTime (H : ℝ)) : ℝ) = gridTime H m l := by
  simp [dyadicPoint, gridTime]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- SE4: on every sample the comparison with any interval-integrable target is the
reflected integrating-factor formula of `𝒢(z) = x⁰ + 𝒜(z) + Z(𝒱(z))`, `Z` the
integrating-factor driver on its clock. -/
theorem sourceComparison_SE4 (hB : BrownianFiltration μ ℱ B) {ν : ℝ≥0} (hν : 0 < ν)
    {χ : ℝ} (hχ : 0 < χ) (H : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H)
    {x0 : ℝ} (hx0 : 0 ≤ x0) (ω : Ω) (z : HorizonTime (H : ℝ)) :
    let G : ℝ → ℝ := fun w ↦ x0 + targetSupport ν c w +
      sourceClock hB (show (0 : ℝ) < ν from hν) hχ (noiseClock ν χ w).toNNReal ω
    sourceComparison hB H ν c hc x0 χ ω z =
      Real.exp (-(ν : ℝ) * z) * (G z - min 0 (sInf (G '' Icc 0 (z : ℝ)))) := by
  intro G
  have hν' : (0 : ℝ) < ν := hν
  let f := A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc +
    lift H.coe_nonneg ν (loadedCompactPath χ H (sourcePaths hB H ω ()))
  have hfG (s : HorizonTime (H : ℝ)) : f s = G s := by
    change A617Judgment.weightedTarget H.coe_nonneg ν x0 c hc s +
      lift H.coe_nonneg ν (loadedCompactPath χ H (sourcePaths hB H ω ())) s = _
    rw [A617Judgment.weightedTarget_eq, loadedCompactPath_source, lift_loadedPath,
      integralProcess_clock hν' hχ]
    simp only [G, targetSupport, sourceClock]
    congr 2
    apply NNReal.eq
    change clock ν χ s = Real.toNNReal (noiseClock ν χ s)
    rw [Real.coe_toNNReal _ (show 0 ≤ noiseClock ν χ s from clock_nonneg hν' s.2.1)]
    rfl
  rw [sourceComparison_formula hB H ν c hc hx0 χ ω z]
  congr 1
  change f z + floorRegulator f z = _
  rw [hfG]
  congr 1
  -- the push is minus the running minimum with zero
  have hcont : ContinuousOn G (Icc 0 (z : ℝ)) := by
    intro w hw
    have hwH : w ∈ Icc (0 : ℝ) H := ⟨hw.1, hw.2.trans z.2.2⟩
    have he : ∀ v ∈ Icc (0 : ℝ) (z : ℝ), G v = f.IccExtend H.coe_nonneg v := by
      intro v hv
      simp only [ContinuousMap.coe_IccExtend]
      rw [Set.IccExtend_of_mem H.coe_nonneg _ ⟨hv.1, hv.2.trans z.2.2⟩, hfG]
    exact ((f.IccExtend H.coe_nonneg).continuous.continuousWithinAt).congr he (he w hw)
  obtain ⟨w0, hw0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr z.2.1) hcont
  have hinf : sInf (G '' Icc 0 (z : ℝ)) = G w0 :=
    (IsLeast.csInf_eq ⟨⟨w0, hw0, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩)
  rw [hinf]
  let s0 : HorizonTime (H : ℝ) := ⟨w0, hw0.1, hw0.2.trans z.2.2⟩
  apply le_antisymm
  · apply floorRegulator_le f z (by simp only [neg_nonneg]; exact min_le_left _ _)
    intro s hs
    have hsz : (s : ℝ) ∈ Icc 0 (z : ℝ) := ⟨s.2.1, hs⟩
    rw [hfG]
    have := isMinOn_iff.mp hmin _ hsz
    linarith [min_le_right (0 : ℝ) (G w0)]
  · have h := floorRegulator_ge f s0 z (show s0 ≤ z from hw0.2)
    rw [hfG] at h
    rcases le_total 0 (G w0) with hg | hg
    · rw [min_eq_left hg, neg_zero]
      exact (le_max_right _ _).trans h
    · rw [min_eq_right hg]
      exact (le_max_left _ _).trans h

/-- SE5 for the comparison: with deadline `t > 0`, start `0 ≤ x⁰ < α`, positive norm
`χ`, rate `ν > 0` and nonnegative interval-integrable target `c`, the dyadic Gaussian
integrals converge to one minus the passage probability. -/
theorem source_grid_limit (hB : BrownianFiltration μ ℱ B) {ν : ℝ≥0} (hν : 0 < ν)
    {χ : ℝ} (hχ : 0 < χ) {t : ℝ≥0} (ht : 0 < t) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 t) (hcn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ c s)
    {x0 α : ℝ} (hx0 : 0 ≤ x0) (hxα : x0 < α) :
    Tendsto (fun m ↦ gridSurvival ν χ x0 α c t m) atTop
      (𝓝 (1 - sourcePassage hB t ν c hc x0 χ α)) := by
  have hα : 0 < α := lt_of_le_of_lt hx0 hxα
  have hlim := quorum_gaussian_integral_limit hB hν ht (fun _ ↦ c) (fun _ ↦ hc)
    (fun _ ↦ hcn) (fun _ ↦ x0) (fun _ ↦ χ) (fun _ ↦ α) (fun _ ↦ hx0) (fun _ ↦ hχ)
    (fun _ ↦ hα) 1
  have hP : sourceQuorumProbability hB t ν (fun _ ↦ c) (fun _ ↦ hc) (fun _ ↦ x0) (fun _ ↦ χ)
      (fun _ ↦ α) 1 = sourcePassage hB t ν c hc x0 χ α := by
    unfold sourceQuorumProbability sourcePassage sourceComparison
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨s, S, hS, hh⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS
      exact ⟨s, hh () (by simp [hi])⟩
    · rintro ⟨s, hh⟩
      exact ⟨s, {()}, rfl, fun i _ ↦ hh⟩
  rw [hP] at hlim
  refine hlim.congr fun m ↦ ?_
  -- the quorum integral over `Unit`-indexed increments is the printed integral
  have hν' : (0 : ℝ) < ν := hν
  let e := MeasurableEquiv.funUnique Unit (Fin (2 ^ m) → ℝ)
  have hpres := (volume_preserving_funUnique Unit (Fin (2 ^ m) → ℝ)).symm
  unfold gaussianQuorumSurvival
  dsimp only
  rw [show (Fintype.ofFinite Unit) = (inferInstance : Fintype Unit) from Subsingleton.elim _ _]
  rw [← hpres.setIntegral_preimage_emb e.symm.measurableEmbedding]
  unfold gridSurvival
  simp only [Fintype.prod_unique]
  congr 1
  · congr 1
    ext h
    simp only [mem_preimage, mem_ofPred_eq, finiteGridQuorum, not_exists, not_and]
    change (∀ l (S : Finset Unit), S.card = 1 → ¬ ∀ i ∈ S, α ≤ finiteGridActivity ν
      (fun k ↦ (dyadicPoint t.coe_nonneg m k : ℝ))
      (gridPrimitive (fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..(dyadicPoint t.coe_nonneg m k : ℝ),
        Real.exp ((ν : ℝ) * s) * c s) h) l) ↔ _
    have hval (l : Fin (2 ^ m + 1)) : gridPrimitive (fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..
        (dyadicPoint t.coe_nonneg m k : ℝ), Real.exp ((ν : ℝ) * s) * c s) h l =
        gridValue ν x0 c t m h l := by
      simp only [gridPrimitive, gridValue, targetSupport, gridTime_dyadic]
    have hact (l : Fin (2 ^ m + 1)) : finiteGridActivity ν
        (fun k ↦ (dyadicPoint t.coe_nonneg m k : ℝ))
        (gridPrimitive (fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..(dyadicPoint t.coe_nonneg m k : ℝ),
          Real.exp ((ν : ℝ) * s) * c s) h) l < α ↔
        gridValue ν x0 c t m h l - gridMin (gridValue ν x0 c t m h) l <
          α * Real.exp (ν * gridTime t m l) := by
      have hfun : gridPrimitive (fun k ↦ x0 + ν * ∫ s in (0 : ℝ)..
          (dyadicPoint t.coe_nonneg m k : ℝ), Real.exp ((ν : ℝ) * s) * c s) h =
          gridValue ν x0 c t m h := funext hval
      unfold finiteGridActivity
      dsimp only
      rw [gridPush_eq, gridTime_dyadic, hfun]
      have hE := Real.exp_pos ((ν : ℝ) * gridTime t m l)
      rw [show Real.exp (-(ν : ℝ) * gridTime t m l) = (Real.exp (ν * gridTime t m l))⁻¹ by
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
      have h0 : gridValue ν x0 c t m h 0 = x0 := by
        simp [gridValue, gridTime, targetSupport]
      have hinf : (Finset.univ.filter (· ≤ (0 : Fin (2 ^ m + 1)))).inf' ⟨0, by simp⟩
          (gridValue ν x0 c t m h) = gridValue ν x0 c t m h 0 := by
        apply le_antisymm
        · exact Finset.inf'_le _ (by simp)
        · apply Finset.le_inf'
          intro k hk
          have : k = 0 := by simpa using hk
          rw [this]
      have hm0 : gridMin (gridValue ν x0 c t m h) 0 = min 0 x0 := by
        unfold gridMin
        rw [hinf, h0]
      have hz : gridTime t m 0 = 0 := by simp [gridTime]
      rw [h0, hm0, min_eq_left hx0, sub_zero, hz, mul_zero, Real.exp_zero, mul_one]
      exact hxα
  · funext h
    apply Finset.prod_congr rfl
    intro k _
    congr 1
    rw [NNReal.sub_def]
    congr 1
    change clock ν χ (dyadicPoint t.coe_nonneg m k.succ : ℝ) -
      clock ν χ (dyadicPoint t.coe_nonneg m k.castSucc : ℝ) = _
    rw [gridTime_dyadic, gridTime_dyadic]
    rfl

end
end MindFormal.A739PassageEvaluation
