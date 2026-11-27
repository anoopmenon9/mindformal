import MindFormal.Run.A630TwoRaces.Quiet
import MindFormal.Tools.A630TwoRaces.Depth
import MindFormal.Tools.A630TwoRaces.Pulse
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

namespace FiniteData
variable (C : FiniteData P)

def routeRow (i k : Fin (N a)) : ℝ :=
  C.Lψ / (E.observed.member a).activity.σ * max (mindRelation P.center i k) 0

def routeGain : ℝ := C.Lψ / (E.observed.member a).activity.σ *
  (((Finset.univ : Finset (Fin (N a))).sup
    (fun i ↦ (∑ k, (max (mindRelation P.center i k) 0).toNNReal : ℝ≥0)) : ℝ≥0) : ℝ)

theorem routeGain_nonneg : 0 ≤ C.routeGain :=
  mul_nonneg (div_nonneg C.Lψ.coe_nonneg (E.observed.member a).activity.σ_pos.le)
    (NNReal.coe_nonneg _)

theorem routeGain_row (i : Fin (N a)) : ∑ k, C.routeRow i k ≤ C.routeGain := by
  have hh := Finset.le_sup (f := fun i : Fin (N a) ↦
    (∑ k, (max (mindRelation P.center i k) 0).toNNReal : ℝ≥0)) (Finset.mem_univ i)
  have hr : (∑ k, max (mindRelation P.center i k) 0) =
      ((∑ k, (max (mindRelation P.center i k) 0).toNNReal : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_sum, Real.coe_toNNReal _ (le_max_right _ _)]
  simp only [routeRow, routeGain, ← Finset.mul_sum]
  rw [hr]
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hh)
    (div_nonneg C.Lψ.coe_nonneg (E.observed.member a).activity.σ_pos.le)

/-- The source's depth definition is stated on the frozen initial row:
rest, zero direct drive at positive depth, nonpositive residue and positive
incoming edges from the preceding depth. The transform bound is its
primitive Lipschitz estimate against zero on the reached input range. -/
structure RouteData where
  depth : Fin (N a) → ℕ
  rest : ∀ i, mindActivity P.center i = 0
  direct : ∀ t ∈ Icc 0 (H : ℝ), ∀ i, depth i ≠ 0 →
    (E.observed.member a).drive (C.referenceInput t i) 0 (mindValue P.center i) = 0
  residue : ∀ i, (E.observed.member a).residue (mindTrace P.center i) ≤ 0
  incoming : ∀ i k, depth i ≠ 0 → 0 < mindRelation P.center i k →
    depth k + 1 = depth i
  transform : ∀ t ∈ Icc 0 (H : ℝ), ∀ i,
    |(E.observed.member a).transform.ψ (corridorRaw (E.observed.member a).drift
      (C.referenceInput t) 0 (heldState P.center (C.reference t)) i)| ≤
      C.Lψ * |corridorRaw (E.observed.member a).drift
        (C.referenceInput t) 0 (heldState P.center (C.reference t)) i|

theorem route_target (D : C.RouteData) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) (hi : D.depth i ≠ 0) :
    C.referenceTarget i t ≤ ∑ k, C.routeRow i k * C.reference t k := by
  let I := E.observed.member a
  let z := corridorRaw I.drift (C.referenceInput t) 0 (heldState P.center (C.reference t)) i
  let S := ∑ k, max (mindRelation P.center i k) 0 * C.reference t k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (le_max_right _ _) (C.reference_bounds t ht k).1
  have hz : z ≤ S := by
    have hh := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (N a)))) ↦
      mul_le_mul_of_nonneg_right (le_max_left (mindRelation P.center i k) 0)
        (C.reference_bounds t ht k).1
    change (E.observed.member a).drive (C.referenceInput t i) 0 (mindValue P.center i) +
      (E.observed.member a).residue (mindTrace P.center i) +
        (∑ k, mindRelation P.center i k * C.reference t k) ≤ S
    rw [D.direct t ht i hi]
    have hr := D.residue i
    linarith
  have hJ : I.transform.ψ z ≤ C.Lψ * S := by
    by_cases hn : z ≤ 0
    · rw [I.transform.zero_of_nonpos z hn]
      exact mul_nonneg C.Lψ.coe_nonneg hS
    · have h := D.transform t ht i
      change |I.transform.ψ z| ≤ C.Lψ * |z| at h
      rw [abs_of_nonneg (I.transform.nonneg z), abs_of_pos (lt_of_not_ge hn)] at h
      exact h.trans (mul_le_mul_of_nonneg_left hz C.Lψ.coe_nonneg)
  have hpool : I.activity.σ ≤ pool I.activity.σ
      (assembledInputs I.drift (C.referenceInput t) 0 (heldState P.center (C.reference t))) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ I.transform.nonneg _)
  have hj0 : 0 ≤ I.transform.ψ z := I.transform.nonneg z
  have hshare := div_le_div_of_nonneg_left hj0 I.activity.σ_pos hpool
  have hj := div_le_div_of_nonneg_right hJ I.activity.σ_pos.le
  have hbound : C.referenceTarget i t ≤ C.Lψ * S / I.activity.σ := by
    change max (I.transform.ψ z / pool I.activity.σ
      (assembledInputs I.drift (C.referenceInput t) 0 (heldState P.center (C.reference t))) -
        I.activity.g) 0 ≤ _
    apply max_le
    · linarith [I.activity.g_pos]
    · exact div_nonneg (mul_nonneg C.Lψ.coe_nonneg hS) I.activity.σ_pos.le
  apply hbound.trans_eq
  dsimp [S, routeRow, I]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- A row-sum cap can equal the maximum defining Gamma_route, including
the empty-content case. It is a bound on the primitive initial row. -/
theorem reference_depth (D : C.RouteData) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hrow : ∀ i, ∑ k, C.routeRow i k ≤ Γ)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    C.reference t i ≤ (1 - (E.observed.member a).activity.g) * Γ ^ D.depth i *
      depthKernel (E.observed.member a).activity.ν (D.depth i) t := by
  apply route_depth_bound (ν := (E.observed.member a).activity.ν)
    (M := 1 - (E.observed.member a).activity.g) (E.observed.member a).activity.ν_pos
    (by have := (E.observed.member a).activity.g_lt_one; linarith) hΓ D.depth C.routeRow
    (fun i k ↦ mul_nonneg (div_nonneg C.Lψ.coe_nonneg
      (E.observed.member a).activity.σ_pos.le) (le_max_right _ _)) hrow
    (fun i k hi hk ↦ D.incoming i k hi (by
      by_contra hn
      have hz : C.routeRow i k = 0 := by
        simp [routeRow, max_eq_right (le_of_not_gt hn)]
      rw [hz] at hk; exact lt_irrefl _ hk))
    (fun t i ↦ C.reference t i) (fun t i ↦ C.referenceTarget i t)
    C.reference_integrable
    (fun t ht i ↦ by simpa only [D.rest i] using C.reference_formula t ht i)
    (fun t ht i _ ↦ (assembledTarget_bounds (E.observed.member a).drift
      (C.referenceInput t) 0 (heldState P.center (C.reference t)) i).2.le)
    (fun t ht i hi ↦ C.route_target D t ht i hi) t ht i

end FiniteData

/-- The constant-increment comparison begins at an attained native focus.
Its convolution pays no earlier route integrations. All mode dependence
before that first focus is proved zero from the actual records. -/
theorem native_direct_segment {ω : Ω} (R : SharpRealization E a ω)
    (hr : E.observed.release a ω true = 0)
    (hrem : ∀ i, E.observed.pulseRemaining a ω i = 0)
    {F : ℝ} {j : Fin (N a)}
    (hit : (firstSearch E.observed H ω a true hr).event = some (F, j))
    (i : Fin (N a)) {t d : ℝ} (ht : F ≤ t)
    (hconstant : ∀ s ∈ Ioo F t,
      R.path.target i s - unfocusedTarget R.path i s = d) :
    directPulse R.path (unfocusedTarget R.path) i t =
      d * (1 - Real.exp (-R.path.data.activity.ν * (t - F))) := by
  have ha := (firstSearch E.observed H ω a true hr).attained F j hit
  have hF := firstQualification_of_event E.observed a true H ω hr hit
  have ht0 := ha.1.trans ht
  let ν := R.path.data.activity.ν
  let f := fun s ↦ Real.exp (-ν * (t - s)) *
    (R.path.target i s - unfocusedTarget R.path i s)
  have hu := native_unfocused_integrable R i t.toNNReal
  rw [Real.coe_toNNReal t ht0] at hu
  have hi : IntervalIntegrable f volume 0 t :=
    ((R.path.target_integrable i ht0).sub hu).continuousOn_mul (by fun_prop)
  have h0F : (∫ s in (0 : ℝ)..F, f s) = 0 := by
    calc
      _ = ∫ _s in (0 : ℝ)..F, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ha.1
        intro s hs
        have hsF : s.toNNReal < F.toNNReal := by
          apply NNReal.coe_lt_coe.mp
          rw [Real.coe_toNNReal s hs.1.le, Real.coe_toNNReal F ha.1]
          exact hs.2
        have hm : R.path.pulse s = 0 := by
          rw [R.mode]
          apply rawMode_zero_before_first E.observed a ω hr hrem
          rw [hF]
          exact WithTop.coe_lt_coe.mpr hsF
        simp only [f, SharpPath.target, unfocusedTarget, hm, sub_self, mul_zero]
      _ = 0 := by simp
  have hFt : (∫ s in F..t, f s) = ∫ s in F..t, Real.exp (-ν * (t - s)) * d := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro s hs
    simp only [f, hconstant s hs]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (by
      rw [uIcc_of_le ha.1, uIcc_of_le ht0]; exact Icc_subset_Icc le_rfl ht))
    (hi.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le ht0]; exact Icc_subset_Icc ha.1 le_rfl))
  have hc := rectangular_contribution R.path.data.activity.ν_pos
    (sub_nonneg.mpr ht) ht d
  have hm : min t (F + (t - F)) = t := by ring_nf; simp
  rw [hm] at hc
  have hw : pulseWeight ν (t - F) (t - F) = 1 - Real.exp (-ν * (t - F)) := by
    rw [pulseWeight_eq (sub_nonneg.mpr ht) (sub_nonneg.mpr ht), min_self]
    simp
  change directPulse R.path (unfocusedTarget R.path) i t = d * (1 - Real.exp (-ν * (t-F)))
  rw [directPulse, expConv_eq]
  change Real.exp (-ν * t) * 0 + ν * (∫ s in (0 : ℝ)..t, f s) = _
  rw [← hsplit, h0F, zero_add, hFt]
  simpa only [ν, mul_zero, zero_add, hw] using hc

end
end MindFormal.A630TwoRaces
