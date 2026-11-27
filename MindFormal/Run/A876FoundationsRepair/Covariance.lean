import MindFormal.Run.A876FoundationsRepair.WindowIntegral
import MindFormal.Run.CompanionFoundations.Writers
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open CountableScopeRepair CountableScopeRepair.OriginalWindows
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit mΩ [Fintype A] [Fintype J] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  [IsProbabilityMeasure μ] in
theorem weighted_single {K : Type*} [Fintype K] [DecidableEq K] (c : K) (f : K → ℝ) :
    (∑ x, (Pi.single c (1 : ℝ) : K → ℝ) x * f x) = f c := by
  classical
  calc
    _ = (Pi.single c (1 : ℝ) : K → ℝ) c * f c :=
      Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
    _ = _ := by simp

def actualLoading (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (z : ℝ≥0 × Ω) (j : J) : ℝ :=
  (E.observed.member a).amplitude (E.observed.path a z.1 z.2,
    E.observed.input z.1 z.2 a, E.observed.rawMode z.1 z.2 a) c j

theorem actual_trace_loading_zero (a : A) (i : Fin (N a)) (l : Λ a)
    (z : ℝ≥0 × Ω) (j : J) :
    actualLoading E a (.inr (.inr (.inr (i,l)))) z j = 0 :=
  (E.admitted a).trace_noise_zero _ i l j

def coordinateWindow (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (H : ℝ≥0) (k : ℕ) :
    Window hB H (CompleteProjection.coordinateInnovation E a c) (actualLoading E a c) := by
  classical
  let w := CompleteProjection.window E a (Pi.single c 1) H k
  have hl : CompleteProjection.loading E a (Pi.single c 1) = actualLoading E a c := by
    funext z j
    exact weighted_single c _
  have hn : CompleteProjection.innovation E a (Pi.single c 1) =
      CompleteProjection.coordinateInnovation E a c := by
    funext t ω
    exact weighted_single c _
  exact {
    time := w.time
    time_le := w.time_le
    stopping := w.stopping
    row := w.row
    row_native := by
      filter_upwards [w.row_native] with ω hω
      filter_upwards [hω] with t ht
      intro j
      rw [← hl]
      exact ht j
    path_native := by
      simpa only [hn] using w.path_native }

theorem coordinateWindow_covers (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ k, (coordinateWindow E a c H k).time ω = H := by
  classical
  exact CompleteProjection.window_covers E a (Pi.single c 1) H

def actualIncrement (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0) (ω : Ω) : ℝ :=
  E.observed.path a (stopTime (τ ω) H) ω c - E.observed.path a 0 ω c

def actualDrift (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 (stopTime (τ ω) H), CompleteProjection.writer E a s ω c ∂timeMeasure

def actualInnovation (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0) (ω : Ω) : ℝ :=
  CompleteProjection.coordinateInnovation E a c (stopTime (τ ω) H) ω

def stoppedLoading (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (τ : Ω → WithTop ℝ≥0) (z : ℝ≥0 × Ω) (j : J) : ℝ :=
  (stopSet τ).indicator (fun z ↦ actualLoading E a c z j) z

/-- Full deterministic horizons are obtained by τ=∞; arbitrary bounded
stopping is obtained by a stopping time τ≤H. Only the requested stopped
loading and accumulated drift need second moments. -/
theorem native_innovation_identification (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (H : ℝ≥0)
    (hΓ : ∀ j, MemLp (fun z ↦ stoppedLoading E a c τ z j) 2 (predMeasure ℱ μ H)) :
    actualInnovation E a c τ H =ᵐ[μ] rowCont hB H (fullRow hΓ) H := by
  exact (windows_identify_full (fun k ↦ (coordinateWindow E a c H k).stop τ hτ)
    (coordinateWindow_covers E a c H) hΓ).mono fun _ h ↦ h H le_rfl

theorem native_increment_identification (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hc : CompanionFoundations.Unreflected c) (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0) :
    actualIncrement E a c τ H =ᵐ[μ]
      actualDrift E a c τ H + actualInnovation E a c τ H := by
  filter_upwards [CompanionFoundations.unreflected_push E floor] with ω hp
  dsimp [actualIncrement, actualDrift, actualInnovation, CompleteProjection.coordinateInnovation]
  rw [hp a _ c hc]
  ring

/-- The bracket is expressed in the actual original loading on the actual
stopped interval, rather than in a window representative. -/
theorem actual_bracket (a : A)
    (c d : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0)
    (hc : ∀ j, MemLp (fun z ↦ stoppedLoading E a c τ z j) 2 (predMeasure ℱ μ H))
    (hd : ∀ j, MemLp (fun z ↦ stoppedLoading E a d τ z j) 2 (predMeasure ℱ μ H)) :
    rowCovPath (fullRow hc) (fullRow hd) H =ᵐ[μ] fun ω ↦
      ∫ s in Ioc 0 (stopTime (τ ω) H),
        ∑' j, actualLoading E a c (s, ω) j * actualLoading E a d (s, ω) j ∂timeMeasure := by
  filter_upwards [full_covariance_path hc hd le_rfl] with ω hω
  rw [hω]
  calc
    _ = ∫ s in Ioc 0 H, (Iic (stopTime (τ ω) H)).indicator
        (fun s ↦ ∑' j, actualLoading E a c (s, ω) j * actualLoading E a d (s, ω) j) s
        ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hm : (s, ω) ∈ stopSet τ ↔ s ≤ stopTime (τ ω) H := by
        change (s : WithTop ℝ≥0) ≤ τ ω ↔ _
        have he : s ≤ stopTime (τ ω) H ↔ (s : WithTop ℝ≥0) ≤ τ ω := by
          have hcoe : (s : WithTop ℝ≥0) ≤ (stopTime (τ ω) H : ℝ≥0) ↔
              s ≤ stopTime (τ ω) H := WithTop.coe_le_coe
          rw [← hcoe]
          rw [coe_stopTime, le_min_iff]
          simp only [WithTop.coe_le_coe, hs.2, true_and]
        exact he.symm
      by_cases ht : s ≤ stopTime (τ ω) H
      · simp only [stoppedLoading, indicator_of_mem (hm.mpr ht),
          indicator_of_mem (show s ∈ Iic (stopTime (τ ω) H) from ht)]
      · simp only [stoppedLoading, indicator_of_notMem (hm.not.mpr ht), mul_zero,
          tsum_zero, indicator_of_notMem (show s ∉ Iic (stopTime (τ ω) H) from ht)]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iic]
      have hset : Ioc 0 H ∩ Iic (stopTime (τ ω) H) = Ioc 0 (stopTime (τ ω) H) := by
        ext s
        simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        constructor
        · rintro ⟨⟨hs, _⟩, ht⟩; exact ⟨hs, ht⟩
        · rintro ⟨hs, ht⟩; exact ⟨⟨hs, ht.trans (stopTime_le _ _)⟩, ht⟩
      rw [hset]

theorem native_covariance (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (c d : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hc : CompanionFoundations.Unreflected c) (hd : CompanionFoundations.Unreflected d)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (H : ℝ≥0)
    (hΓc : ∀ j, MemLp (fun z ↦ stoppedLoading E a c τ z j) 2 (predMeasure ℱ μ H))
    (hΓd : ∀ j, MemLp (fun z ↦ stoppedLoading E a d τ z j) 2 (predMeasure ℱ μ H))
    (hIc : MemLp (actualDrift E a c τ H) 2 μ)
    (hId : MemLp (actualDrift E a d τ H) 2 μ) :
    cov[actualIncrement E a c τ H, actualIncrement E a d τ H; μ] =
      cov[actualDrift E a c τ H, actualDrift E a d τ H; μ] +
      (∫ ω, (∫ s in Ioc 0 (stopTime (τ ω) H),
        ∑' j, actualLoading E a c (s, ω) j * actualLoading E a d (s, ω) j ∂timeMeasure) ∂μ) +
      cov[actualDrift E a c τ H, actualInnovation E a d τ H; μ] +
      cov[actualInnovation E a c τ H, actualDrift E a d τ H; μ] := by
  have hnc := native_innovation_identification E a c τ hτ H hΓc
  have hnd := native_innovation_identification E a d τ hτ H hΓd
  have hXc := native_increment_identification E floor a c hc τ H
  have hXd := native_increment_identification E floor a d hd τ H
  have hMc := MemLp.ae_eq hnc.symm (rowCont_memLp hB H H (fullRow hΓc))
  have hMd := MemLp.ae_eq hnd.symm (rowCont_memLp hB H H (fullRow hΓd))
  rw [CompanionFoundations.covariance_congr_ae hXc hXd,
    covariance_add_left hIc hMc (hId.add hMd),
    covariance_add_right hIc hId hMd, covariance_add_right hMc hId hMd]
  have hn : cov[actualInnovation E a c τ H, actualInnovation E a d τ H; μ] =
      ∫ ω, (∫ s in Ioc 0 (stopTime (τ ω) H),
        ∑' j, actualLoading E a c (s, ω) j * actualLoading E a d (s, ω) j ∂timeMeasure) ∂μ := by
    rw [CompanionFoundations.covariance_congr_ae hnc hnd, A699Shared.rowCont_covariance]
    exact integral_congr_ae (actual_bracket E a c d τ H hΓc hΓd)
  rw [hn]
  ring

end
end MindFormal.A876FoundationsRepair
