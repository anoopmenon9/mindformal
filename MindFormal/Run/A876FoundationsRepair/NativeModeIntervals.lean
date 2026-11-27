import MindFormal.Run.A876FoundationsRepair.SourceTransport
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- The start and expiry of every full slot of an actual finite history.
Empty tail slots add no artificial switch. -/
def historyCuts {C : Type*} (h : FiniteActionHistory C) (pause : ℝ) : Finset ℝ := by
  classical
  exact (Finset.range (Classical.choose h.property)).biUnion fun j ↦
    if SlotFull (h.val j) then {(h.val j).1, (h.val j).1 + pause} else ∅

theorem historyCuts_contains {C : Type*} (h : FiniteActionHistory C) (pause : ℝ)
    (j : ℕ) (hj : SlotFull (h.val j)) :
    (h.val j).1 ∈ historyCuts h pause ∧ (h.val j).1 + pause ∈ historyCuts h pause := by
  classical
  have hi : j < Classical.choose h.property := by
    by_contra hneg
    have he := Classical.choose_spec h.property j (le_of_not_gt hneg)
    exact hj (by simp only [he, emptyActionSlot])
  constructor <;> apply Finset.mem_biUnion.mpr <;>
    refine ⟨j, Finset.mem_range.mpr hi, ?_⟩ <;> simp only [ite_eq_left hj] <;> simp

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- These are computed from the two native records, both entering releases
and all residual pulse expiries. Values beyond the horizon are discarded. -/
def nativeModeCuts
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (ω : Ω) : Finset ℝ := by
  classical
  exact ({0, (H : ℝ)} ∪ (Finset.univ.biUnion fun a ↦
    ((Finset.univ.biUnion fun c : Bool ↦
      insert (E.observed.release a ω c : ℝ)
        (historyCuts (E.observed.records H ω a c).val ((E.observed.member a).pause c))) ∪
      (Finset.univ.image fun i : Fin (N a) ↦ (E.observed.pulseRemaining a ω i : ℝ)))))
    |>.filter (fun t ↦ 0 ≤ t ∧ t ≤ H)

def jointModeCuts
    (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (ω : Ω) : Finset ℝ := nativeModeCuts E H ω ∪ nativeModeCuts E' H ω

theorem jointModeCuts_endpoints
    (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (ω : Ω) :
    0 ∈ jointModeCuts E E' H ω ∧ (H : ℝ) ∈ jointModeCuts E E' H ω := by
  classical
  constructor <;> apply Finset.mem_union_left <;> simp [nativeModeCuts, H.coe_nonneg]

/-- Every positive time belongs to one adjacent native block. This finite
ordered exhaustion includes events at ties and the finite endpoint. -/
theorem finite_blocks_cover (S : Finset ℝ) (H t : ℝ) (h0 : 0 ∈ S) (hH : H ∈ S)
    (ht : 0 < t) (htH : t ≤ H) :
    ∃ l ∈ S, ∃ r ∈ S, l < t ∧ t ≤ r ∧
      ∀ v ∈ S, l < v → r ≤ v := by
  classical
  let L := S.filter (· < t)
  let R := S.filter (t ≤ ·)
  have hL : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, ht⟩⟩
  have hR : R.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨hH, htH⟩⟩
  have hl := Finset.mem_filter.mp (L.max'_mem hL)
  have hr := Finset.mem_filter.mp (R.min'_mem hR)
  refine ⟨L.max' hL, hl.1, R.min' hR, hr.1, hl.2, hr.2, ?_⟩
  intro v hv hlv
  have htv : t ≤ v := by
    by_contra h
    have hvm : v ≤ L.max' hL := L.le_max' v (Finset.mem_filter.mpr ⟨hv, lt_of_not_ge h⟩)
    exact (not_le_of_gt hlv) hvm
  exact R.min'_le v (Finset.mem_filter.mpr ⟨hv, htv⟩)

/-- Finite native blocks cover every coefficient evaluation used by the
stopped integrals. The time-zero point is immaterial for these equations;
the underlying physical paths and event records keep it. -/
theorem native_blocks_coefficients
    (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (P : ℝ≥0 × Ω → Prop)
    (hP : ∀ ω l r, l ∈ jointModeCuts E E' H ω → r ∈ jointModeCuts E E' H ω →
      (∀ v ∈ jointModeCuts E E' H ω, l < v → r ≤ v) →
      ∀ t : ℝ≥0, l < (t : ℝ) → (t : ℝ) ≤ r → P (t, ω)) :
    ∀ ω (t : ℝ≥0), 0 < t → t ≤ H → P (t, ω) := by
  intro ω t ht htH
  obtain ⟨l, hl, r, hr, hlt, htr, hnext⟩ := finite_blocks_cover
    (jointModeCuts E E' H ω) H t (jointModeCuts_endpoints E E' H ω).1
      (jointModeCuts_endpoints E E' H ω).2 (by exact_mod_cast ht) (by exact_mod_cast htH)
  exact hP ω l r hl hr hnext t hlt htr

/-- The three S4 identities at a freely quantified physical state. The
mode arguments are the actual native pulse programs of the two protocols. -/
def SourceMatches
    (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ))
    (z : ℝ≥0 × Ω) : Prop := ∀ a x, x ∈ D a z →
    (∀ i, CompanionFoundations.drive (E.observed.member a).drift
      (E.observed.input z.1 z.2 a) (E.observed.rawMode z.1 z.2 a) x i =
      CompanionFoundations.drive (E.observed.member a).drift
      (E'.observed.input z.1 z.2 a) (E'.observed.rawMode z.1 z.2 a) x i) ∧
    (E.observed.member a).drift.reward (E.observed.input z.1 z.2 a) =
      (E.observed.member a).drift.reward (E'.observed.input z.1 z.2 a) ∧
    protocolLoading E a z x = protocolLoading E' a z x

/-- Exactly the supplied realizability, common stopped-domain pathwise
uniqueness, initial/floor data and S4 hypotheses of 04.10. The finite blocks
are computed from the native records, rather than supplied pulse calendars.
No physical equality, event equality or response identification is a field. -/
structure NativeSourceComparison
    (E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ)) : Prop where
  floor : A674GeneralNoise.FloorOnly E
  floor' : A674GeneralNoise.FloorOnly E'
  stopping : IsStoppingTime ℱ τ
  pathwise_unique : NativePathwiseUniqueOn (hB := hB) H τ D
    (protocolDrift E) (protocolLoading E)
  domain : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
    E.observed.path a t ω ∈ D a (t, ω)
  domain' : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
    E'.observed.path a t ω ∈ D a (t, ω)
  initial : ∀ᵐ ω ∂μ, ∀ a, E.observed.path a 0 ω = E'.observed.path a 0 ω
  member : E'.observed.member = E.observed.member
  coefficients : ∀ ω l r, l ∈ jointModeCuts E E' H ω → r ∈ jointModeCuts E E' H ω →
    (∀ v ∈ jointModeCuts E E' H ω, l < v → r ≤ v) →
    ∀ t : ℝ≥0, l < (t : ℝ) → (t : ℝ) ≤ r →
      (t : WithTop ℝ≥0) ≤ τ ω → SourceMatches E E' D (t, ω)

/-- Transport through every actual finite native block, with the same
random localizations and the same original rows. The printed uniqueness
of the finite-horizon protocol then glues these local equations. -/
theorem native_source_matched_modes
    {E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    {H : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {D : ProtocolDomain (Ω := Ω) (N := N) (n := n) (V := V) (Λ := Λ)}
    (c : NativeSourceComparison E E' H τ D) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ τ ω →
      E.observed.path a t ω = E'.observed.path a t ω := by
  have hm := native_blocks_coefficients E E' H
    (fun z ↦ (z.1 : WithTop ℝ≥0) ≤ τ z.2 → SourceMatches E E' D z) c.coefficients
  have hn := native_solves_on E H τ D c.domain
  have hn' := native_solves_on E' H τ D c.domain'
  have ht : SolvesOn E' H τ D (protocolDrift E) (protocolLoading E) := by
    refine ⟨hn'.localization, hn'.domain, ?_, ?_⟩
    · intro k
      filter_upwards [hn'.domain, hn'.drift k] with ω hD hω
      filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with t ht ht0
      intro a hH hτ hs
      obtain ⟨he, hk, _⟩ := hm ω t ht0.1 hH hτ a _ (hD a t hH hτ)
      have hb : protocolDrift E a (t, ω) (E'.observed.path a t ω) =
          protocolDrift E' a (t, ω) (E'.observed.path a t ω) := by
        dsimp only [protocolDrift]
        rw [c.member]
        exact CompanionFoundations.drift_of_source_matching _ _ _ _ _ _ he hk
      exact (ht a hH hτ hs).trans hb.symm
    · intro k
      filter_upwards [hn'.domain, hn'.loading k] with ω hD hω
      filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with t ht ht0
      intro a i j hH hτ hs
      have hΓ := (hm ω t ht0.1 hH hτ a _ (hD a t hH hτ)).2.2
      exact (ht a i j hH hτ hs).trans (congrFun (congrFun hΓ.symm i) j)
  exact c.pathwise_unique E E' c.floor c.floor' hn ht c.initial

end
end MindFormal.A876FoundationsRepair
