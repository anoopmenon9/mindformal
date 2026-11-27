import MindFormal.Run.HomogeneousCompletion
import MindFormal.Run.BilateralLedger
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A] [DecidableEq A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "P" => W.program admission constant complete start
local notation "X" => W.currentState admission constant complete start

/-- The concrete bilateral bookkeeping read uses the entering offer and
ledger and the declared completed record's first V slots.
The outgoing ledger and paid-price mark are computed, not arbitrary flags.
This read alone neither selects the completion participant list from a
random offer nor constructs the world's subsequent return packets. -/
def bilateralRead (H : ℝ≥0) {Price : Type*} (price : Price → ℝ)
    (offer : (P H).State → Bilateral.Offer A Price)
    (ledger : (P H).State → Bilateral.Ledger A)
    (accept : (a : A) → Fin (N a) → Bool)
    (record : (P H).Record × ℝ≥0) : Bilateral.Ledger A × Option Price :=
  let enter := record.1.1.1
  let history := fun a ↦ (record.1.2 (a, false)).val
  (Bilateral.settle price (offer enter) (ledger enter) accept history,
    Bilateral.paidPrice price (offer enter) (ledger enter) accept history)

/-- The computed ownership/cash and paid-price read is the same read of
the original own-noise native first acts, including absence and deadlines.
No finite-time stationarity, acceptance independence or value-bank test is
used. Identifying this ledger with the next world's memory is still separate. -/
theorem bilateralRead_actual (τ : Ω → ℝ≥0) (H : ℝ≥0) (participants : List A)
    {Price : Type*} (price : Price → ℝ)
    (offer : (P H).State → Bilateral.Offer A Price)
    (ledger : (P H).State → Bilateral.Ledger A)
    (accept : (a : A) → Fin (N a) → Bool) :
    (fun ω ↦ W.bilateralRead admission constant complete start H price offer ledger accept
      (W.actualCompletedRecord admission constant complete start τ H participants ω)) =ᵐ[G.μ]
    fun ω ↦ W.bilateralRead admission constant complete start H price offer ledger accept
      (W.completedRecord admission constant complete start H participants
        (X τ ω, BrownianFiltration.continuousFuture
          (Sum.elim G.brownian W.world.privateSource) τ ω)) := by
  filter_upwards [W.completedRecord_actual admission constant complete start τ H participants]
    with ω he
  rw [he]

end HomogeneousGroupWorld
end
end MindFormal
