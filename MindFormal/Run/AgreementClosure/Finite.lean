import MindFormal.Run.GroupsWorld.FiniteTradeBound
import MindFormal.Tools.AgreementClosure.Failures
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! Actual native margins imply execution and retention. There is no
final-owner premise, fixed price, independent-test or exhaustive-offer premise. -/

namespace MindFormal.AgreementClosure
noncomputable section
open GroupsWorld MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N n : Bool → ℕ}
  {V Λ : Bool → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {r : ObservedContinuation μ ℱ Bool N n V Λ J}

/-- The source's finite route certificate contains actual guard/race
barriers for reverse offers and a funded bilateral race certificate in
the received branch when the lower trader owns initially. It supplies
neither assent, an executed owner nor retention as a field. -/
structure FiniteCertificate (P : NativeTradeProtocol r) (m : ℕ) (failed : Set Ω) where
  reverse : ∀ ω, ω ∉ failed → ∀ k < m, ∀ o ∈ P.book k ω, o.seller = true →
    ∃ a, (∀ t ∈ Icc 0 (P.cut (k + 1) ω : ℝ),
      r.nativeGuard (P.cut (k + 1) ω) ω a false t (o.label a) < 0) ∨
      ∃ w L U, w ≠ o.label a ∧
        r.RaceMargin (P.cut (k + 1) ω) ω a false (o.index a) w L U
  forward : ∀ ω, ω ∉ failed → (P.initial ω).owner = false →
    ∃ k < m, Nonempty (TradeTicket.Opportunity r (P.cut (k + 1) ω) ω
      (P.book k ω) (P.state k ω))

namespace FiniteCertificate
variable {P : NativeTradeProtocol r} {m : ℕ} {failed : Set Ω}
  (C : FiniteCertificate P m failed)
include C

omit [IsProbabilityMeasure μ] in
theorem protection (ω : Ω) (hf : ω ∉ failed) (k : ℕ) (hk : k < m) :
    TradeTicket.NoReverse r (P.cut (k + 1) ω) ω (P.book k ω) :=
  C.reverse ω hf k hk

omit [IsProbabilityMeasure μ] in
theorem retain (ω : Ω) (hf : ω ∉ failed) {i j : ℕ}
    (hij : i ≤ j) (hjm : j ≤ m) (hi : P.owner i ω = true) :
    P.owner j ω = true := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j hij ih =>
    exact TradeTicket.run_target r _ ω _ _ (C.protection ω hf j (by omega))
      (ih (by omega))

omit [IsProbabilityMeasure μ] in
theorem target (ω : Ω) (hf : ω ∉ failed) : P.owner m ω = true := by
  cases hi : (P.initial ω).owner
  · obtain ⟨k, hk, ⟨op⟩⟩ := C.forward ω hf hi
    exact C.retain ω hf (Nat.succ_le_of_lt hk) le_rfl
      (op.executes r _ ω (C.protection ω hf k hk))
  · exact C.retain ω hf (Nat.zero_le m) le_rfl hi

omit [IsProbabilityMeasure μ] in
/-- Every settlement prefix after attainment remains with the target,
including prefixes internal to the same block. -/
theorem prefix_retention (ω : Ω) (hf : ω ∉ failed) (k : ℕ) (hk : k < m)
    (before after : List (TradeTicket N)) (hb : P.book k ω = before ++ after)
    (ht : (TradeTicket.run r (P.cut (k + 1) ω) ω before (P.state k ω)).owner = true)
    (tail rest : List (TradeTicket N)) (ha : after = tail ++ rest) :
    (TradeTicket.run r (P.cut (k + 1) ω) ω tail
      (TradeTicket.run r (P.cut (k + 1) ω) ω before (P.state k ω))).owner = true := by
  apply TradeTicket.run_target r _ ω _ _ _ ht
  intro o ho
  apply C.protection ω hf k hk o
  rw [hb, ha]
  exact List.mem_append_right _ (List.mem_append_left _ ho)

omit C in
theorem failure_bound {q : ℕ} (T : FiniteTests μ q)
    (C : FiniteCertificate P m T.failed) :
    μ.real {ω | P.owner m ω ≠ true} ≤ min 1 T.bill := by
  apply le_min measureReal_le_one
  exact (measureReal_mono (fun ω hω ↦ by
    by_contra hn
    exact hω (C.target ω hn))).trans T.failed_bound

end FiniteCertificate
end
end MindFormal.AgreementClosure
