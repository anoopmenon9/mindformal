import MindFormal.Example.CompanionExchange.Native
import MindFormal.Run.A678NativeEncounter.Group
import MindFormal.Run.A678NativeEncounter.Sharp
import MindFormal.Run.A678NativeEncounter.Events

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {ε : ℝ} {K : Fin 2 → ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1}
  {hK : ∀ j, K j ∈ Icc (0 : ℝ) 1}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB}
  (L : r.Regulator)

/-- Original equations and continuous original innovations, before any
enclosure or choice is inferred. -/
structure NativeSample (ω : Ω) (j : Fin 2) where
  sharp : SharpPath 4 2 Unit Unit
  data : sharp.data = (ReceiptTiming.mind ε).drift
  state : ∀ t, sharp.state t = (completeExchange L).observed.path j t.toNNReal ω
  input : ∀ t, sharp.input t = (completeExchange L).observed.input t.toNNReal ω j
  driver : ∀ t c, sharp.driver t c =
    CountableScopeRepair.CompleteProjection.coordinateInnovation (completeExchange L) j c t ω
  initial : sharp.state 0 = entering.val
  noise : C(ℝ, MindState ReceiptTiming.Content 2 Unit Unit)
  noise_id : ∀ t ∈ Icc 0 (11 : ℝ), noise t = sharp.driver t.toNNReal

theorem native_samples : ∀ᵐ ω ∂μ, ∀ j, Nonempty (NativeSample L ω j) := by
  have hs := ae_all_iff.mpr fun j : Fin 2 ↦
    A678NativeEncounter.sharp_path (completeExchange L) j (exchange_floor L)
  have hn := ae_all_iff.mpr fun j : Fin 2 ↦
    A678NativeEncounter.floor_representation (completeExchange L) (exchange_floor L) j 11
  filter_upwards [hs, hn, r.initial] with ω hs hn h0 j
  obtain ⟨G, hd, hz, hu, _, hξ⟩ := hs j
  obtain ⟨_, w, _, hw, _, _⟩ := hn j
  refine ⟨⟨G, hd, hz, hu, hξ, ?_, w.IccExtend (by norm_num), ?_⟩⟩
  · rw [hz, Real.toNNReal_zero]
    exact h0 j
  · intro t ht
    ext c
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht, hw, hξ]
    congr 1
    ext
    exact (Real.coe_toNNReal t ht.1).symm

variable {L} {ω : Ω} {j : Fin 2} (P : NativeSample L ω j)

theorem NativeSample.stream {t : ℝ} (ht : t ∈ Icc 0 (11 : ℝ)) :
    P.sharp.input t = exchangeWord ε K t.toNNReal
      (fun a ↦ actionPast t (r.records 11 ω a false).val) j := by
  rw [P.input]
  change r.rawInput t.toNNReal ω j = _
  rw [actual_stream t.toNNReal 11 (by exact_mod_cast
    (show (t.toNNReal : ℝ) ≤ 11 by rw [Real.coe_toNNReal t ht.1]; exact ht.2)) ω]
  rw [Real.coe_toNNReal t ht.1]

theorem NativeSample.guard {t : ℝ} (ht : t ∈ Icc 0 (11 : ℝ)) (c : Bool) :
    (completeExchange L).observed.nativeGuard 11 ω j c t =
      (pairMind j ε).reads.guards c (physicalRetract (P.sharp.state t)) := by
  rw [A678NativeEncounter.guard_at (completeExchange L) 11 ω j c ht, ← P.state]
  rfl

theorem NativeSample.score {t : ℝ} (ht : t ∈ Icc 0 (11 : ℝ)) (c : Bool) :
    (completeExchange L).observed.nativeScore 11 ω j c t =
      (pairMind j ε).reads.scores c (physicalRetract (P.sharp.state t)) := by
  rw [A678NativeEncounter.score_at (completeExchange L) 11 ω j c ht, ← P.state]
  rfl

end
end MindFormal.CompanionExchange
