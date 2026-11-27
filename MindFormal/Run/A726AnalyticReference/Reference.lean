import MindFormal.Run.A726AnalyticReference.Native
import MindFormal.Run.PhysicalCoupledUniqueness
import MindFormal.Run.ReferenceEnclosure
import MindFormal.Run.StateRun
import MindFormal.Tools.A726AnalyticReference.Solution

set_option linter.style.header false
set_option linter.style.longLine false

/-!
G19, the complete analytic reference across its native release and event history (RC9.9,
RC10.4). A noise-free admitted mind (zero additive driver) is run on finitely many blocks. On
block ℓ the complete I–III/D4 field, at the native mode and received input of the listed record,
is analytic on its patch with RC9.9's convergence certificate; each patch's centre is the carried
endpoint of the previous one; every listed release fires at once with its eligible, largest-score,
fixed-priority winner, and after the listed events no content qualifies. Then the mind's own
coupled reference (`PhysicalCouplingData.coupledPath`, with its own two native records) is on each
block the evaluated series of its patch, and its records are the listed ones.
-/

namespace MindFormal.A726AnalyticReference
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The corner's data: the blocks, the listed native record of both clocks (false: action,
true: focus), and each patch's coefficient array, centre and certificate constants. -/
structure CornerData (N n : ℕ) (T Λ : Type*) where
  blocks : ℕ
  time : ℕ → ℝ
  count : Bool → ℕ
  winner : Bool → ℕ → Fin N
  coeff : ℕ → ℕ → (CoordinateIndex (Fin N) n T Λ → ℕ) → CoordinateIndex (Fin N) n T Λ → ℝ
  centre : ℕ → MindState (Fin N) n T Λ
  R : ℕ → ℝ
  Rs : ℕ → ℝ
  K : ℕ → ℝ
  L : ℕ → ℝ

namespace CornerData
variable (C : CornerData N n T Λ)

/-- The block holding time t: the last block start at or before t. -/
def block (t : ℝ) : ℕ := Nat.findGreatest (fun ℓ ↦ C.time ℓ ≤ t) (C.blocks - 1)

/-- The evaluated reference: at time t the series of t's patch at the local time. -/
def path (t : ℝ) : MindState (Fin N) n T Λ :=
  seriesPath (C.coeff (C.block t)) (C.centre (C.block t)) (t - C.time (C.block t))

/-- The listed records of both clocks. -/
def clocks (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c) : ClockHistories N :=
  fun c ↦ ⟨cornerHistory (pause c) (C.count c) (C.winner c), cornerHistory_chronological (hp c) _ _⟩

end CornerData

/-- The analytic native-release corner for a mind D (RC9.9, RC10.4), its named conditions:
blocks from 0 to H; on each, RC9.9's convergence certificate for its patch, a block shorter than
2R, the complete drift at the listed input and native mode equal to the patch's series on its
real polydisc, and the input and mode continuous; the first centre is the start and each next one
the carried endpoint; every listed release (the k-th at k pauses) fires with an eligible winner of
largest score and fixed priority, read on the evaluated state; after the listed events no content
qualifies through H. -/
structure AnalyticCorner (D : PhysicalCouplingData H N n T Λ) (C : CornerData N n T Λ) :
    Prop where
  time_zero : C.time 0 = 0
  time_last : C.time C.blocks = H
  time_lt : ∀ ℓ < C.blocks, C.time ℓ < C.time (ℓ + 1)
  certificate : ∀ ℓ < C.blocks,
    ConvergenceCertificate (C.coeff ℓ) (C.centre ℓ) (C.R ℓ) (C.Rs ℓ) (C.K ℓ) (C.L ℓ)
  length : ∀ ℓ < C.blocks, C.time (ℓ + 1) - C.time ℓ < 2 * C.R ℓ
  start : C.centre 0 = D.start.val
  carry : ∀ ℓ, ℓ + 1 < C.blocks →
    C.centre (ℓ + 1) = seriesPath (C.coeff ℓ) (C.centre ℓ) (C.time (ℓ + 1) - C.time ℓ)
  input_continuous : ∀ ℓ < C.blocks, ContinuousOn
    (D.world.input (C.clocks D.pause D.pause_pos false).val) (Ico (C.time ℓ) (C.time (ℓ + 1)))
  mode_continuous : ∀ ℓ < C.blocks, ContinuousOn
    (historyPulse (D.pause true) (C.clocks D.pause D.pause_pos true).val)
    (Ico (C.time ℓ) (C.time (ℓ + 1)))
  field : ∀ ℓ < C.blocks, ∀ t ∈ Ico (C.time ℓ) (C.time (ℓ + 1)), ∀ s : MindState (Fin N) n T Λ,
    ‖s - C.centre ℓ‖ ≤ 2 * C.Rs ℓ →
    assembledDrift D.data (D.world.input (C.clocks D.pause D.pause_pos false).val t)
      (historyPulse (D.pause true) (C.clocks D.pause D.pause_pos true).val t) s =
    realField (C.coeff ℓ) (C.centre ℓ) (t - C.time ℓ) s
  release_le : ∀ c, ∀ k < C.count c, (k : ℝ) * D.pause c ≤ H
  fire : ∀ c, ∀ k < C.count c,
    0 ≤ D.guard c (physicalRetract (C.path (k * D.pause c))) (C.winner c k) ∧
    ∀ j, 0 ≤ D.guard c (physicalRetract (C.path (k * D.pause c))) j →
      D.score c (physicalRetract (C.path (k * D.pause c))) j ≤
          D.score c (physicalRetract (C.path (k * D.pause c))) (C.winner c k) ∧
        (D.score c (physicalRetract (C.path (k * D.pause c))) j =
          D.score c (physicalRetract (C.path (k * D.pause c))) (C.winner c k) → C.winner c k ≤ j)
  stop : ∀ c, ∀ t ∈ Icc ((C.count c : ℝ) * D.pause c) H, ∀ j,
    D.guard c (physicalRetract (C.path t)) j < 0

/-- The noise-free response of D to prescribed records, as a verified deterministic reference. -/
def responseReference (D : PhysicalCouplingData H N n T Λ) (hD : D.driver = 0)
    (h : ClockHistories N) : LearningReference D.data ⟨H, D.horizon_nonneg⟩ where
  start := D.start
  input := D.world.input (h false).val
  mode := historyPulse (D.pause true) (h true).val
  input_measurable := D.world.measurable _ (h false).property
  mode_measurable := historyPulse_measurable _ _
  input_nonnegative := fun t ht ↦ by
    simpa only [PhysicalWorld.input, max_eq_left ht.1] using
      D.world.nonnegative _ (h false).property t ht
  mode_binary := fun t _ i ↦ historyPulse_binary _ _ t i
  path := D.response h
  physical := (physical_response_spec D h).2.1
  integrable := (physical_response_spec D h).2.2.choose
  equation := by
    have e := congrArg (fun w ↦ reflectedForcing D.horizon_nonneg mindFloor _
      (physical_response_spec D h).2.2.choose D.start.val w) hD
    exact e.symm.trans (physical_response_spec D h).2.2.choose_spec

/-- On one block, a verified reference starting at the patch's centre is the patch's series. -/
theorem block_series {d : MindDriftData (Fin N) n T Λ} (hd : PhysicalCoefficientRegularity d)
    {H' : ℝ≥0} (R : LearningReference d H') {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ H')
    {c : ℕ → (CoordinateIndex (Fin N) n T Λ → ℕ) → CoordinateIndex (Fin N) n T Λ → ℝ}
    {s₀ : MindState (Fin N) n T Λ} {ρ ρs K L : ℝ} (hc : ConvergenceCertificate c s₀ ρ ρs K L)
    (hlen : b - a < 2 * ρ) (input : ContinuousOn R.input (Ico a b))
    (focus : ContinuousOn R.mode (Ico a b))
    (field : ∀ t ∈ Ico a b, ∀ s : MindState (Fin N) n T Λ, ‖s - s₀‖ ≤ 2 * ρs →
      assembledDrift d (R.input t) (R.mode t) s = realField c s₀ (t - a) s)
    (hstart : R.path.IccExtend H'.coe_nonneg a = s₀) :
    ∀ t ∈ Icc a b, R.path.IccExtend H'.coe_nonneg t = seriesPath c s₀ (t - a) := by
  obtain ⟨_, _, hS0, hnear, _, hder⟩ := analytic_patch hc
  have hK := hc.bound_nonneg
  have hRs := hc.state_radius_pos
  have hin := hc.inside
  have hloc : ∀ t ∈ Icc a b, |t - a| < 2 * ρ := fun t ht ↦ by
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have hclose : ∀ t ∈ Icc a b, ‖seriesPath c s₀ (t - a) - s₀‖ ≤ 2 * ρ * K := fun t ht ↦
    (hnear _ (hloc t ht)).trans (mul_le_mul_of_nonneg_right (hloc t ht).le hK)
  set L' : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  have h := tube_enclosure (v := fun t ↦ assembledDrift d (R.input t) (R.mode t))
    (x := R.path.IccExtend H'.coe_nonneg) (y := fun t ↦ seriesPath c s₀ (t - a))
    (y' := fun t ↦ realField c s₀ (t - a) (seriesPath c s₀ (t - a))) (P := univ)
    (δ := 0) (ε := 0) (r := ρs) (K := L')
    (R.path.IccExtend H'.coe_nonneg).continuous.continuousOn
    (fun t ht ↦ learningReference_hasDerivWithinAt hd R ha hb ht input focus)
    (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ ((hder _ (hloc t ht)).comp_sub_const t a).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hder _ (hloc t ⟨ht.1, ht.2.le⟩)).comp_sub_const t a).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ by
      rw [field t ht _ ((hclose t ⟨ht.1, ht.2.le⟩).trans (by linarith)), sub_self, norm_zero])
    (fun t ht ↦ by
      refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_
      have hy := hclose t ⟨ht.1, ht.2.le⟩
      have hz1 : ‖z - s₀‖ ≤ 2 * ρs := by
        have := norm_sub_le_norm_sub_add_norm_sub z (seriesPath c s₀ (t - a)) s₀
        linarith [hz.1.out]
      have hz2 : ‖z' - s₀‖ ≤ 2 * ρs := by
        have := norm_sub_le_norm_sub_add_norm_sub z' (seriesPath c s₀ (t - a)) s₀
        linarith [hz'.1.out]
      rw [dist_eq_norm, dist_eq_norm, field t ht z hz1, field t ht z' hz2]
      calc _ ≤ L * ‖z - z'‖ := realField_lipschitz hc (hloc t ⟨ht.1, ht.2.le⟩).le hz1 hz2
        _ ≤ max L 0 * ‖z - z'‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    (by rw [hstart, sub_self, hS0, sub_self, norm_zero])
    (by rw [gronwallBound_ε0_δ0]; exact hRs)
  intro t ht
  have := h t ht
  rw [gronwallBound_ε0_δ0] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

namespace CornerData
variable {C : CornerData N n T Λ}

theorem time_strictMono {D : PhysicalCouplingData H N n T Λ} (hC : AnalyticCorner D C)
    {i j : ℕ} (hij : i < j) (hj : j ≤ C.blocks) : C.time i < C.time j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact (ih h (by omega)).trans (hC.time_lt j (by omega))
    · subst h; exact hC.time_lt i (by omega)

theorem time_mono {D : PhysicalCouplingData H N n T Λ} (hC : AnalyticCorner D C)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.blocks) : C.time i ≤ C.time j := by
  rcases hij.lt_or_eq with h | h
  · exact (time_strictMono hC h hj).le
  · rw [h]

theorem block_mem {D : PhysicalCouplingData H N n T Λ} (hC : AnalyticCorner D C)
    (hb : 0 < C.blocks) {t : ℝ} (ht : t ∈ Icc 0 H) :
    C.block t < C.blocks ∧ t ∈ Icc (C.time (C.block t)) (C.time (C.block t + 1)) := by
  have hle : C.block t ≤ C.blocks - 1 := Nat.findGreatest_le _
  refine ⟨by omega, Nat.findGreatest_spec (P := fun ℓ ↦ C.time ℓ ≤ t) (Nat.zero_le _)
    (by rw [hC.time_zero]; exact ht.1), ?_⟩
  by_cases hk : C.block t + 1 ≤ C.blocks - 1
  · exact (not_le.mp (Nat.findGreatest_is_greatest (P := fun ℓ ↦ C.time ℓ ≤ t)
      (n := C.blocks - 1) (Nat.lt_succ_self _) hk)).le
  · rw [show C.block t + 1 = C.blocks by omega, hC.time_last]; exact ht.2

end CornerData

/-- **G19 on the mind.** For a noise-free admitted mind D (zero additive driver) in the analytic
native-release corner C, the mind's own coupled reference, with its own two native records, is on
every block the evaluated series of that block's patch, and its records are the listed ones. -/
theorem corner_reference {D : PhysicalCouplingData H N n T Λ} (hD : D.driver = 0)
    {C : CornerData N n T Λ} (hC : AnalyticCorner D C) :
    D.coupledHistory = C.clocks D.pause D.pause_pos ∧
    (∀ ℓ < C.blocks, ∀ t ∈ Icc (C.time ℓ) (C.time (ℓ + 1)),
      (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t =
        seriesPath (C.coeff ℓ) (C.centre ℓ) (t - C.time ℓ)) ∧
    ∀ t ∈ Icc 0 H, (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t = C.path t := by
  set h := C.clocks D.pause D.pause_pos
  set Rf := responseReference D hD h
  have hH := D.horizon_nonneg
  set x : ℝ → MindState (Fin N) n T Λ := ⇑(Rf.path.IccExtend (NNReal.coe_nonneg ⟨H, hH⟩))
  have hpt : ∀ t (ht : t ∈ Icc 0 H), x t = D.response h ⟨t, ht⟩ := fun t ht ↦ by
    simp only [x, ContinuousMap.coe_IccExtend]
    exact IccExtend_of_mem hH _ ht
  have h0 : ∀ ℓ, ℓ ≤ C.blocks → 0 ≤ C.time ℓ := fun ℓ hℓ ↦
    hC.time_zero ▸ CornerData.time_mono hC (Nat.zero_le ℓ) hℓ
  have hHℓ : ∀ ℓ, ℓ ≤ C.blocks → C.time ℓ ≤ H := fun ℓ hℓ ↦
    hC.time_last ▸ CornerData.time_mono hC hℓ le_rfl
  -- the response to the listed records is each patch's series on its block
  have hblock : ∀ ℓ < C.blocks, ∀ t ∈ Icc (C.time ℓ) (C.time (ℓ + 1)),
      x t = seriesPath (C.coeff ℓ) (C.centre ℓ) (t - C.time ℓ) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro hℓ
      refine block_series D.regular Rf (h0 0 (Nat.zero_le _)) (hHℓ 1 hℓ) (hC.certificate 0 hℓ)
        (hC.length 0 hℓ) (hC.input_continuous 0 hℓ) (hC.mode_continuous 0 hℓ) (hC.field 0 hℓ) ?_
      change x (C.time 0) = C.centre 0
      rw [hC.time_zero, hpt 0 ⟨le_rfl, hH⟩, hC.start]
      exact learningReference_initial Rf
    | succ ℓ ih =>
      intro hℓ
      refine block_series D.regular Rf (h0 (ℓ + 1) hℓ.le) (hHℓ (ℓ + 2) hℓ)
        (hC.certificate (ℓ + 1) hℓ) (hC.length (ℓ + 1) hℓ) (hC.input_continuous (ℓ + 1) hℓ)
        (hC.mode_continuous (ℓ + 1) hℓ) (hC.field (ℓ + 1) hℓ) ?_
      change x (C.time (ℓ + 1)) = C.centre (ℓ + 1)
      rw [ih (by omega) (C.time (ℓ + 1)) ⟨(hC.time_lt ℓ (by omega)).le, le_rfl⟩,
        hC.carry ℓ hℓ]
  -- hence the evaluated reference
  have hpath : ∀ t ∈ Icc 0 H, x t = C.path t := by
    intro t ht
    rcases Nat.eq_zero_or_pos C.blocks with hb | hb
    · have hH0 : H = 0 := by rw [← hC.time_last, hb, hC.time_zero]
      have ht0 : t = 0 := le_antisymm (hH0 ▸ ht.2) ht.1
      subst ht0
      have hbl : C.block 0 = 0 := by simp [CornerData.block, hb]
      rw [CornerData.path, hbl, hC.time_zero, sub_zero, seriesPath_zero, hpt 0 ht, hC.start]
      exact learningReference_initial Rf
    · obtain ⟨hl, hm⟩ := CornerData.block_mem hC hb ht
      exact hblock _ hl t hm
  have hphys : ∀ t (ht : t ∈ Icc 0 H),
      (D.physicalPath h).IccExtend hH t = physicalRetract (C.path t) := by
    intro t ht
    apply Subtype.ext
    have hv : ((D.physicalPath h).IccExtend hH t).val = C.path t := by
      rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem hH _ ht, ← hpath t ht, hpt t ht]
      rfl
    rw [hv, physicalRetract_of_physical]
    rw [← hv]; exact ((D.physicalPath h).IccExtend hH t).property
  -- the response's native records are the listed ones
  have hnative : ∀ c, (h c).val = nativeActionHistory (D.observe (D.physicalPath h) c) := by
    intro c
    have hp := D.pause_pos c
    refine (nativeActionHistory_corner _ (schedule_corner _ (hC.release_le c) (fun k hk ↦ ?_)
      fun t ht j ↦ ?_)).symm
    · have hk0 : (k : ℝ) * D.pause c ∈ Icc 0 H := ⟨by positivity, hC.release_le c k hk⟩
      simp only [hphys _ hk0]
      exact hC.fire c k hk
    · have ht0 : t ∈ Icc 0 H := ⟨le_trans (by positivity) ht.1, ht.2⟩
      simp only [hphys _ ht0]
      exact hC.stop c t ht j
  have hsol : PhysicalCoupledSolution D (D.physicalPath h) h := by
    refine ⟨?_, hnative⟩
    have he : physicalPathValue (D.physicalPath h) = D.response h := ContinuousMap.ext fun _ ↦ rfl
    rw [he]
    exact physical_response_spec D h
  obtain ⟨hh, hx⟩ := physical_coupled_unique D (D.physicalPath h) h hsol
  have hval : ∀ t ∈ Icc 0 H, (physicalPathValue D.coupledPath).IccExtend D.horizon_nonneg t = x t := by
    intro t htH
    rw [← hx, hpt t htH, ContinuousMap.coe_IccExtend, IccExtend_of_mem hH _ htH]
    rfl
  refine ⟨hh.symm, fun ℓ hℓ t ht ↦ ?_, fun t ht ↦ (hval t ht).trans (hpath t ht)⟩
  have htH : t ∈ Icc 0 H := ⟨(h0 ℓ hℓ.le).trans ht.1, ht.2.trans (hHℓ (ℓ + 1) hℓ)⟩
  rw [hval t htH, hblock ℓ hℓ t ht]

end
end MindFormal.A726AnalyticReference
