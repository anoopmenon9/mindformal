import MindFormal.Run.GivenCompleteHistory.Projection
import MindFormal.Run.CountableScopeRepair.CompleteEstimates
import MindFormal.Run.ProjectedHistory

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.CompleteProjected
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def noise (a : A) (i : Fin (N a)) (b : Fin (N a) → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  CountableScopeRepair.CompleteProjection.innovation E a (ProjectedHistory.rowFunctional i b) t.toNNReal ω

/-- The original projected innovation on every covering window is the
remainder of this same complete history, at all times, before taking a tail. -/
theorem noise_window : ∀ᵐ ω ∂μ, ∀ k a (H : ℝ≥0),
    H ≤ (E.equations.window k).time ω → ∀ i b (t : ℝ≥0), t ≤ H →
      projectedNoise E k a ω i b t = noise E a i b t ω := by
  filter_upwards [ae_all_iff.mpr (fun k : ℕ ↦ CountableScopeRepair.CompleteProjection.window_innovation E k)] with ω he k a H hH i b t ht
  unfold noise CountableScopeRepair.CompleteProjection.innovation
  rw [ProjectedHistory.rowFunctional_apply]
  unfold projectedNoise
  apply Finset.sum_congr rfl
  intro j _
  have hh := he k a t (ht.trans (hH.trans ((E.equations.window k).time_le ω))) (.inl (i, j))
  rw [min_eq_left (ht.trans hH)] at hh
  simpa only [innovation, Real.toNNReal_coe] using congrArg (b j * ·) hh.symm

def vector {D : Type*} (a : A) (ω : Ω) (i : Fin (N a))
    (b : D → Fin (N a) → ℝ) (t : ℝ) : EuclideanSpace ℝ D :=
  WithLp.toLp 2 fun d ↦ row E a ω i (b d) t

def vectorForcing {D : Type*} (a : A) (ω : Ω) (i : Fin (N a))
    (b : D → Fin (N a) → ℝ) (t : ℝ) : EuclideanSpace ℝ D :=
  WithLp.toLp 2 fun d ↦ forcing E a ω i (b d) t

def windowNoise {D : Type*} (k : ℕ) (a : A) (ω : Ω) (i : Fin (N a))
    (b : D → Fin (N a) → ℝ) (t : ℝ) : EuclideanSpace ℝ D :=
  WithLp.toLp 2 fun d ↦ projectedNoise E k a ω i (b d) t

/-- General complete-continuation vector accounting and bill. Original
state-dependent correlated loadings are allowed. Absence of W walls is the
physical domain; all clocks, pointwise receipts and III writers stay native. -/
theorem history_bill
    (lower : ∀ a i j, (E.normal.range a).lower (.inl (i, j)) = none)
    (upper : ∀ a i j, (E.normal.range a).upper (.inl (i, j)) = none)
    {D : A → Type*} [∀ a, Fintype (D a)] (b : (a : A) → D a → Fin (N a) → ℝ) :
    ∀ᵐ ω ∂μ, ∀ (H : ℝ≥0), ∃ k, H ≤ (E.equations.window k).time ω ∧
      ∀ a i (t : ℝ≥0), t ≤ H → ∀ allowance : ℝ,
        (∀ s ∈ Icc (0 : ℝ) t, ‖windowNoise E k a ω i (b a) s‖ ≤ allowance) →
        ‖vector E a ω i (b a) t‖ ≤
          doseRetention (loss E a ω i) t * ‖vector E a ω i (b a) 0‖ +
            forcingBill (loss E a ω i) (vectorForcing E a ω i (b a)) t + 2 * allowance := by
  filter_upwards [projected_equation E, projection_history E, innovation_continuous E,
    E.observed.physical, E.equations.coverage, E.normal.net,
    E.normal.lower_absent, E.normal.upper_absent] with ω he hh hn hp hc hnet hl hu H
  obtain ⟨k,hk⟩ := hc H
  refine ⟨k,hk,?_⟩
  intro a i t ht allowance hallow
  have hμ := (he k a t (ht.trans hk) i (fun _ ↦ 0)).1
  have hF : IntervalIntegrable (vectorForcing E a ω i (b a)) volume 0 t :=
    intervalIntegrable_euclidean fun d ↦ (he k a t (ht.trans hk) i (b a d)).2.1
  have hnc : Continuous (windowNoise E k a ω i (b a)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d ↦
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hn k a (.inl (i, j))))
  have hμ0 (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) (t : ℝ)) : 0 ≤ loss E a ω i s := by
    exact mul_nonneg ((E.admitted a).gain_positive _ (fun _ _ ↦ abs_nonneg _)).le
      (mul_nonneg (E.admitted a).binding_positive.le ((hp a s.toNNReal).1 i))
  have hpush (s : ℝ) : (fun d ↦ projectedPush E a ω i (b a d) s) = fun _ ↦ 0 := by
    funext d
    unfold projectedPush
    apply Finset.sum_eq_zero
    intro j _
    rw [hnet a s.toNNReal, Pi.sub_apply, hl a _ (lower a i j), hu a _ (upper a i j)]
    ring
  have hFi := hF.continuousOn_smul (doseKernel_continuousOn hμ)
  have hNi := (doseKernel_loss_integrable hμ).smul_continuousOn hnc.continuousOn
  apply damped_vector_bound t.coe_nonneg hμ hμ0 hnc.continuousOn hallow
  ext d
  have hfd := (EuclideanSpace.proj d : EuclideanSpace ℝ (D a) →L[ℝ] ℝ).intervalIntegral_comp_comm hFi
  have hnd := (EuclideanSpace.proj d : EuclideanSpace ℝ (D a) →L[ℝ] ℝ).intervalIntegral_comp_comm hNi
  change (∫ s in (0 : ℝ)..(t : ℝ), doseKernel (loss E a ω i) t s * forcing E a ω i (b a d) s) =
    (∫ s in (0 : ℝ)..(t : ℝ), doseKernel (loss E a ω i) t s • vectorForcing E a ω i (b a) s) d at hfd
  change (∫ s in (0 : ℝ)..(t : ℝ), (doseKernel (loss E a ω i) t s * loss E a ω i s) *
      projectedNoise E k a ω i (b a d) s) =
    (∫ s in (0 : ℝ)..(t : ℝ), (doseKernel (loss E a ω i) t s * loss E a ω i s) •
      windowNoise E k a ω i (b a) s) d at hnd
  change row E a ω i (b a d) t = doseRetention (loss E a ω i) t * row E a ω i (b a d) 0 +
    (∫ s in (0 : ℝ)..(t : ℝ), doseKernel (loss E a ω i) t s • vectorForcing E a ω i (b a) s).ofLp d +
    (projectedNoise E k a ω i (b a d) t - (∫ s in (0 : ℝ)..(t : ℝ),
      (doseKernel (loss E a ω i) t s * loss E a ω i s) • windowNoise E k a ω i (b a) s).ofLp d)
  rw [← hfd, ← hnd]
  have hv := hh k a t (ht.trans hk) i (b a d)
  have hz (s : ℝ) : projectedPush E a ω i (b a d) s = 0 := congrFun (hpush s) d
  simp only [forcingDose, byParts, hz, mul_zero, intervalIntegral.integral_zero,
    sub_self, add_zero] at hv
  simpa only [mul_assoc] using hv

section Battery
variable [Finite J]

/-- All recipients, rows and transverse coordinates share one constructed
event. The bracket bound concerns the actual stopped sum of original rows,
before squaring. The common enclosure is paid once. -/
theorem joint_bill
    (lower : ∀ a i j, (E.normal.range a).lower (.inl (i, j)) = none)
    (upper : ∀ a i j, (E.normal.range a).upper (.inl (i, j)) = none)
    {D : A → Type*} [∀ a, Fintype (D a)] (b : (a : A) → D a → Fin (N a) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (allowance cap : (a : A) → Fin (N a) → D a → ℝ)
    (ha : ∀ a i d, 0 < allowance a i d) (hcap : ∀ a i d, 0 ≤ cap a i d)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ μ.real enclosure)
    (hstop : ∀ ω ∈ enclosure, (H : WithTop ℝ≥0) ≤ τ ω)
    (hbracket : ∀ ω ∈ enclosure, ∀ a i d,
      CountableScopeRepair.CompleteProjection.stoppedBracket E a
        (ProjectedHistory.rowFunctional i (b a d)) H τ ω ≤ ENNReal.ofReal (cap a i d)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ p : (a : A) × (Fin (N a) × D a),
        CountableScopeRepair.rowPrice (allowance p.1 p.2.1 p.2.2) (cap p.1 p.2.1 p.2.2)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ a i (t : ℝ≥0), t ≤ H →
        ‖vector E a ω i (b a) t‖ ≤ doseRetention (loss E a ω i) t *
          ‖vector E a ω i (b a) 0‖ +
            forcingBill (loss E a ω i) (vectorForcing E a ω i (b a)) t +
              2 * Real.sqrt (∑ d, allowance a i d ^ 2) := by
  classical
  let K := (a : A) × (Fin (N a) × D a)
  let member (p : K) := p.1
  let weight (p : K) := @ProjectedHistory.rowFunctional (N p.1) (n p.1) (V p.1) (Λ p.1)
    p.2.1 (b p.1 p.2.2)
  obtain ⟨good,hgm,hge,hg,hprob⟩ := finite_certificate_event μ enclosure hm he
    (fun p : K ↦ {ω | (∃ t ≤ H, allowance p.1 p.2.1 p.2.2 ≤
      |CountableScopeRepair.CompleteProjection.stoppedInnovation E (member p) (weight p) τ t ω|) ∧
      CountableScopeRepair.CompleteProjection.stoppedBracket E (member p) (weight p) H τ ω ≤
        ENNReal.ofReal (cap p.1 p.2.1 p.2.2)})
    (fun p ↦ CountableScopeRepair.rowPrice (allowance p.1 p.2.1 p.2.2) (cap p.1 p.2.1 p.2.2))
    (fun p ↦ CountableScopeRepair.CompleteProjection.stopped_tail E (member p) (weight p)
      H τ hτ (hcap p.1 p.2.1 p.2.2) (ha p.1 p.2.1 p.2.2))
    ((history_bill E lower upper b).and (noise_window E))
  refine ⟨good,hgm,hge,hprob,?_⟩
  intro ω hω a i t ht
  obtain ⟨k,hk,hbill⟩ := (hg ω hω).1.1 H
  apply hbill a i t ht
  intro s hs
  apply euclidean_norm_le_allowances
  intro d
  change |projectedNoise E k a ω i (b a d) s| ≤ allowance a i d
  have hsH : s.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (show (t : ℝ) ≤ H from ht))
  have hn := (hg ω hω).1.2 k a H hk i (b a d) s.toNNReal hsH
  rw [Real.coe_toNNReal _ hs.1] at hn
  rw [hn]
  apply le_of_lt
  by_contra hh
  apply (hg ω hω).2 ⟨a,i,d⟩
  refine ⟨⟨s.toNNReal,hsH,?_⟩,hbracket ω (hge hω) a i d⟩
  simpa only [member,weight,CountableScopeRepair.CompleteProjection.stoppedInnovation,
    ItoFiltration.stopTime_of_le ((WithTop.coe_le_coe.mpr hsH).trans (hstop ω (hge hω))),
    noise, Real.toNNReal_coe] using le_of_not_gt hh

end Battery

end
end MindFormal.A641Awareness.CompleteProjected
