import MindFormal.Run.A699Shared.ReferenceBank
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter ReceiptTiming
open scoped NNReal Topology Nat

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ≥0}
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]

/-- Install literal IV/V physical reads before constructing the history.
The input contains the current full physical arrays, specified causal world,
inherited pulse durations and the two remaining release times. -/
def historyReferenceData (D : ResidualGroupData A (H : ℝ) N n V Λ)
    (reads : (a : A) → PhysicalNativeReads (N a) (n a) (V a)) :
    ResidualGroupData A (H : ℝ) N n V Λ :=
  { D with
    equations := { D.equations with
      member := fun a ↦ (D.equations.member a).withNativeReads (reads a) } }

def historyReference (D : ResidualGroupData A (H : ℝ) N n V Λ)
    (reads : (a : A) → PhysicalNativeReads (N a) (n a) (V a)) (a : A) :=
  nativeReference (historyReferenceData D reads) a

/-- G20, native history construction. For a specified realized causal
world with its printed fixed-history bounds, constructs the unique full
reference with I, both terms of II, III and D4. The IV/V reads are the
literal awareness/attention minimum and masked output guard. Both clocks,
inherited releases and unfinished pulses are retained. Ties, release-time
eligibility and grazing are handled by the exact native first-hit/priority
construction. The finite count needs only the positive native pauses.
Sol consumers instantiate `reads` from their instance, and use
`historyReference` and these same constructed records throughout. -/
theorem history_reference_solution (D : ResidualGroupData A (H : ℝ) N n V Λ)
    (reads : (a : A) → PhysicalNativeReads (N a) (n a) (V a)) :
    let E := referenceData (historyReferenceData D reads)
    ResidualGroupSolution E E.path E.history ∧
    (∀ x h, ResidualGroupSolution E x h → h = E.history ∧ x = E.path) ∧
    (∀ a, (historyReference D reads a).path = (historyReference D reads a).free) ∧
    ∀ c, Set.Finite {j | ((E.observe E.path c).search j).event ≠ none} ∧
      Set.ncard {j | ((E.observe E.path c).search j).event ≠ none} ≤
        1 + ⌊(H : ℝ) / (D.equations.member c.1).pause c.2⌋₊ :=
  native_reference_solution (historyReferenceData D reads)

/-- G20/H3: certified quadratures for that constructed full history.
Returns a bounded Lipschitz extension agreeing with the complete physical
drift on the reference, the printed factorial error (in fact a stronger
bound without the exponential factor), and uniform convergence. The
input may be merely measurable in time. Neither a presence schedule,
selected history, reference path nor successful event is supplied. -/
theorem history_reference_quadrature (D : ResidualGroupData A (H : ℝ) N n V Λ)
    (reads : (a : A) → PhysicalNativeReads (N a) (n a) (V a)) (a : A) :
    ∃ C : QuadratureCertificate H.coe_nonneg (D.equations.member a).start.val
        (historyReference D reads a).path,
      (∀ t ∈ Icc 0 (H : ℝ),
        C.drift t ((historyReference D reads a).path.IccExtend H.coe_nonneg t) =
          assembledDrift (D.equations.member a).data
            ((historyReference D reads a).input t) ((historyReference D reads a).mode t)
            ((historyReference D reads a).path.IccExtend H.coe_nonneg t)) ∧
      Tendsto C.iterate atTop (𝓝 (historyReference D reads a).path) ∧
      ∀ j : ℕ, ‖(historyReference D reads a).path - C.iterate j‖ ≤
        C.bound * (C.lip : ℝ) ^ j * (H : ℝ) ^ (j + 1) / (j + 1)! *
          Real.exp ((C.lip : ℝ) * H) := by
  obtain ⟨C, hC⟩ := native_reference_quadrature (historyReferenceData D reads) a
  have hb := C.bound_nonneg
  refine ⟨C, hC, C.converges, fun j ↦ (C.error j).trans ?_⟩
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (mul_nonneg C.lip.coe_nonneg H.coe_nonneg))

/-- G20/H4: the bank of the same history-generated reference is given by
its full chronological propagator and ordinary delivery integral on an
identity-response scalar axis. `chronological_segment`, `orderedSeries_converges`
and `chronological_tail` identify and certify that propagator on every
subinterval; matrices need not commute. Actual noisy innovations remain
in the adapted inverse-matrix identity of `actual_content_transport`,
never an Ito integral of a future-dependent chronological kernel. -/
theorem history_reference_bank (D : ResidualGroupData A (H : ℝ) N n V Λ)
    (reads : (a : A) → PhysicalNativeReads (N a) (n a) (V a)) (a : A)
    (kind : Fin (n a))
    (haxis : ∀ r, (D.equations.member a).data.response r kind = r kind) (horizon : V a) :
    let R := historyReference D reads a
    let d := (D.equations.member a).data
    ∃ F : FundamentalPair H (actualContentMatrix d (R.path.IccExtend H.coe_nonneg) kind horizon),
      contentValues (R.path.IccExtend H.coe_nonneg) kind horizon H =
        chronologicalPropagator F H 0
          (contentValues (R.path.IccExtend H.coe_nonneg) kind horizon 0) +
        fun i ↦ ∫ t in (0 : ℝ)..(H : ℝ), chronologicalPropagator F H t
          (actualContentForcing d R.input (R.path.IccExtend H.coe_nonneg) kind t) i :=
  reference_bank_transport (historyReference D reads a) (D.equations.member a).regular
    kind haxis horizon

end
end MindFormal.A699Shared
