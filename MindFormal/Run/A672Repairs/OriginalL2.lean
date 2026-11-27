import MindFormal.Run.CountableScopeRepair.WindowEstimates
import MindFormal.Run.CountableScopeRepair.CompleteProjection
import MindFormal.Tools.GroupsWorld.StochasticMean
import MindFormal.Tools.GroupsWorld.RowProducts

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration
open CountableScopeRepair CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A genuine original predictable L2 row, identified by its coefficients,
not by a terminal moment or a desired expectation. -/
structure OriginalL2 (H : ℝ≥0) (σ : ℝ≥0 × Ω → J → ℝ) where
  row : OriginalRow ℱ μ H J
  native : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
    ∀ j, row j (t,ω) = σ (t,ω) j

/-- Uniqueness against every original native window identifies the unstopped
integral. Coverage, rather than an expectation-limit premise, removes stops. -/
theorem originalL2_identifies {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    {σ : ℝ≥0 × Ω → J → ℝ}
    (h : OriginalL2 (ℱ := ℱ) (μ := μ) H σ)
    (w : ℕ → OriginalWindows.Window hB H X σ)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, X t ω = rowCont hB H h.row t ω := by
  have eqrow (k : ℕ) : (w k).row = restrictRow H
      (stopSet (fun ω ↦ ((w k).time ω : WithTop ℝ≥0)))
      (measurableSet_stopSet (w k).stopping) h.row := by
    let cut := restrictRow H (stopSet (fun ω ↦ ((w k).time ω : WithTop ℝ≥0)))
      (measurableSet_stopSet (w k).stopping) h.row
    have he : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
        ∀ j, (w k).row j (t,ω) = cut j (t,ω) := by
      filter_upwards [(w k).row_native,h.native,
        ae_time_of_pred (ae_all_iff.mpr fun j ↦ coeFn_indicatorCLM
          (stopSet (fun ω ↦ ((w k).time ω : WithTop ℝ≥0)))
          (measurableSet_stopSet (w k).stopping) (h.row j))] with ω hw hn hc
      filter_upwards [hw,hn,hc] with t hw hn hc j
      change _ = restrictPred _ _ (h.row j) (t,ω)
      rw [hc j,hw j]
      have hm : (t,ω) ∈ stopSet (fun ω ↦ ((w k).time ω : WithTop ℝ≥0)) ↔
          t ≤ (w k).time ω := WithTop.coe_le_coe
      by_cases ht : t ≤ (w k).time ω
      · rw [ite_eq_left ht,indicator_of_mem (hm.mpr ht),hn j]
      · rw [ite_eq_right ht,indicator_of_notMem (hm.not.mpr ht)]
    have hp := ae_pred_of_time (ℱ := ℱ) (H := H)
      (P := fun z ↦ ∀ j, (w k).row j z = cut j z) (by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j ↦
          (Lp.stronglyMeasurable ((w k).row j)).measurableSet_eq_fun
            (Lp.stronglyMeasurable (cut j))) he
    apply Subtype.ext
    funext j
    exact Lp.ext (hp.mono fun _ hz ↦ hz j)
  have stopped (k : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      X (min t ((w k).time ω)) ω = rowCont hB H h.row (min t ((w k).time ω)) ω := by
    filter_upwards [(w k).path_native,
      rowCont_stopSet hB H h.row (w k).stopping] with ω hp hs t ht
    rw [eqrow k] at hp
    have hh := (hp t ht).symm.trans (hs t)
    change X (min t ((w k).time ω)) ω =
      rowCont hB H h.row (stopTime ((w k).time ω) t) ω at hh
    have hstop : stopTime ((w k).time ω) t = min t ((w k).time ω) := by
      apply WithTop.coe_injective
      simp only [coe_stopTime,WithTop.coe_min]
    simpa only [hstop] using hh
  filter_upwards [cover,ae_all_iff.mpr stopped] with ω ⟨k,hk⟩ hs t ht
  simpa only [hk,min_eq_left ht] using hs k t ht

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

def coordinateLoading (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (z : ℝ≥0 × Ω) (j : J) : ℝ :=
  (E.observed.member a).amplitude
    (E.observed.path a z.1 z.2,E.observed.input z.1 z.2 a,E.observed.rawMode z.1 z.2 a) c j

theorem coordinate_originalL2 (a : A) (H : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (h : OriginalL2 (ℱ:=ℱ) (μ:=μ) H (coordinateLoading E a c)) :
    (∀ᵐ ω ∂μ, ∀ t ≤ H, coordinateInnovation E a c t ω = rowCont hB H h.row t ω) ∧
    MemLp (coordinateInnovation E a c H) 2 μ ∧
    Integrable (coordinateInnovation E a c H) μ ∧
    (∫ ω,coordinateInnovation E a c H ω ∂μ)=0 := by
  let b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ := Pi.single c 1
  have hb (f : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) :
      (∑ d,b d*f d)=f c := by
    rw [Finset.sum_eq_single c]
    · simp only [b,Pi.single_eq_same,one_mul]
    · intro d _ hd
      simp only [b,Pi.single_eq_of_ne hd,zero_mul]
    · intro hc
      exact False.elim (hc (Finset.mem_univ c))
  have hl : loading E a b = coordinateLoading E a c := by
    funext z j
    exact hb _
  let hp : OriginalL2 (ℱ:=ℱ) (μ:=μ) H (loading E a b) :=
    ⟨h.row,by rw [hl]; exact h.native⟩
  have hi : CompleteProjection.innovation E a b = coordinateInnovation E a c := by
    funext t ω
    exact hb _
  have hid : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      coordinateInnovation E a c t ω = rowCont hB H h.row t ω := by
    simpa only [hi] using
      originalL2_identifies hp (window E a b H) (window_covers E a b H)
  have ht : coordinateInnovation E a c H =ᵐ[μ] rowCont hB H h.row H :=
    hid.mono fun _ hh ↦ hh H le_rfl
  have hLp := (rowCont_memLp hB H H h.row).ae_eq ht.symm
  refine ⟨hid,hLp,hLp.integrable one_le_two,?_⟩
  rw [integral_congr_ae ht]
  exact rowCont_integral_zero hB H H h.row

end
end MindFormal.A672Repairs
