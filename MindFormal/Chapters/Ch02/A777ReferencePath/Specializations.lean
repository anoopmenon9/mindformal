import MindFormal.Chapters.Ch02.A777ReferencePath.Reads
import MindFormal.Chapters.Ch02.A630NativeMargins.LeadInterval
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A777ReferencePath
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld A630NativeMargins A678NativeEncounter
open CountableScopeRepair MathFin.QuadraticVariationL2
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 02.20, clause 5: (RP13)–(RP16) specialize the margin rule to counts, growth of
a lead, the first selected option and arrival times.

Hypotheses: `E` is the complete native experiment on EQUATIONS' mind (finitely many
original Brownian sources, activity reflected at zero only, both relation writers,
every value kind and horizon, D4 traces, gain, actual input and focus, native IV/V
clocks and releases); `C` is RP7–RP10's printed local corridor budget on `[0,H]`: the
checked deterministic reference, the input enclosure with its failure, the
full-writer drift Lipschitz/mismatch/initial/innovation-allowance bound, the box
clearance and the score sensitivities. Nothing about the actual path, an event,
a winner or a clock is supposed.

Conclusion, on ONE measurable event `good` inside the input enclosure, every set
containing which has probability at least `1 - ε_prob` (`C.failure`, billed once),
with `ε_x = C.error`, `ε_O = C.scoreError false`, `ε_Y = C.scoreError true`:
* RP13: for every item set and read interval `[t₀,t₁]` (a singleton is a read), the
  count with actual infimum at least `ϑ` lies between the reference counts at
  `ϑ + ε_x` and `ϑ - ε_x`, and equals them when they agree; a reference lead increase
  above `4ε_x` between two times is an actual net increase.
* RP14: the first IV/V search opening at zero, and a later search whose actual
  release lies in a declared window `[L,U]`, selects `j*` by `U ≤ H` when `j*`'s
  reference guard at `U` exceeds the error and every rival's (for V the other
  outputs, for IV every other content through `min(x - α, Y - ι)`, error
  `max(ε_x, ε_Y)`) stays below minus the error on the window; no rival is vacuous.
* RP15 on every native IV/V guard and every activity: the censored shifted-level
  bracket, infinity for an empty hitting set, and `|t_hit - t_ref| ≤ ε/m` under a
  slope `m > 0` on the whole radius-`ε/m` neighbourhood inside `[0,H]` with no
  earlier lower-shifted hit.
* RP16 on the actual activity whose reference is RP1's with a constant evaluated
  target `T` (`x₀ < ϑ - ε_x`, `ϑ + ε_x < T`, `t₊ ≤ H`): `t₋ ≤ t_hit ≤ t₊`.
Almost surely, a linear lead of one mind whose relative original innovation has
positive quadratic variation on a read interval is not monotone there. For any
read within `err` of its reference: RP15's conclusions, and the two envelope paths
`S̄ ± err` attain the bracket's ends; at a threshold plateau a read within any
positive error of a reference hitting at zero need never hit. RP16: at the
printed domains the three times are the printed logarithms with the printed
differences, and when `ε` reaches the remaining gap the upper shifted time is
infinite. Supplied proof steps: none. -/
@[clause "02.20" 5]
theorem result_02_20_5_L777
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (C : CorridorBudget E H) :
    (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.inputEnclosure ∧
      1 - C.failure ≤ μ.real good ∧
      (∀ S : Set Ω, good ⊆ S → 1 - C.failure ≤ μ.real S) ∧
      ∀ ω ∈ good,
        (∀ (items : Finset (Item (N := N))) (t₀ t₁ : HorizonTime H), t₀ ≤ t₁ → ∀ θ : ℝ,
          infCount items (Icc t₀ t₁) (stateView E (C.reference.path ω)).activity (θ + C.error) ≤
              infCount items (Icc t₀ t₁) (stateView E (groupPath E H ω)).activity θ ∧
            infCount items (Icc t₀ t₁) (stateView E (groupPath E H ω)).activity θ ≤
              infCount items (Icc t₀ t₁) (stateView E (C.reference.path ω)).activity (θ - C.error) ∧
            (infCount items (Icc t₀ t₁) (stateView E (C.reference.path ω)).activity (θ + C.error) =
                infCount items (Icc t₀ t₁) (stateView E (C.reference.path ω)).activity (θ - C.error) →
              infCount items (Icc t₀ t₁) (stateView E (groupPath E H ω)).activity θ =
                infCount items (Icc t₀ t₁) (stateView E (C.reference.path ω)).activity (θ + C.error))) ∧
        (∀ (i j : Item (N := N)) (s t : HorizonTime H),
          4 * C.error <
            ((stateView E (C.reference.path ω)).activity t i -
              (stateView E (C.reference.path ω)).activity t j) -
            ((stateView E (C.reference.path ω)).activity s i -
              (stateView E (C.reference.path ω)).activity s j) →
          (stateView E (groupPath E H ω)).activity s i - (stateView E (groupPath E H ω)).activity s j <
            (stateView E (groupPath E H ω)).activity t i - (stateView E (groupPath E H ω)).activity t j) ∧
        (∀ (a : A) (c : Bool) (winner : Fin (N a)) (U : ℝ), 0 ≤ U → U ≤ H →
          E.observed.release a ω c = 0 →
          C.guardError c < C.referenceGuard ω a c U winner →
          (∀ t ∈ Icc 0 U, ∀ j, j ≠ winner →
            (c = true ∨ (E.observed.member a).reads.outputs j = true) →
            C.referenceGuard ω a c t j < -C.guardError c) →
          ∃ t ∈ Icc 0 U, (E.observed.records H ω a c).val.val 0 = (t, Sum.inl winner)) ∧
        (∀ (a : A) (c : Bool) (k : ℕ) (winner : Fin (N a)) (L U : ℝ), 0 ≤ L → L ≤ U → U ≤ H →
          E.observed.nativeRelease H ω a c k ∈ Icc L U →
          C.guardError c < C.referenceGuard ω a c U winner →
          (∀ t ∈ Icc L U, ∀ j, j ≠ winner →
            (c = true ∨ (E.observed.member a).reads.outputs j = true) →
            C.referenceGuard ω a c t j < -C.guardError c) →
          ∃ t ∈ Icc (E.observed.nativeRelease H ω a c k) U,
            (E.observed.records H ω a c).val.val k = (t, Sum.inl winner)) ∧
        (∀ (a : A) (c : Bool) (i : Fin (N a)),
          ArrivalBracket H (C.guardError c) (fun t ↦ E.observed.nativeGuard H ω a c t i)
            (fun t ↦ C.referenceGuard ω a c t i)) ∧
        (∀ i : Item (N := N),
          ArrivalBracket H C.error (actualActivity E H ω i) (referenceActivityRead C ω i)) ∧
        (∀ (i : Item (N := N)) (ν target x₀ θ : ℝ), 0 < ν →
          x₀ < θ - C.error → θ + C.error < target →
          passageTime ν target x₀ (θ + C.error) ≤ H →
          (∀ t ∈ Icc (0 : ℝ) H, referenceActivityRead C ω i t = expConv ν x₀ (fun _ ↦ target) t) →
          (passageTime ν target x₀ (θ - C.error) : WithTop ℝ) ≤
              firstHit H (fun t ↦ θ ≤ actualActivity E H ω i t) ∧
            firstHit H (fun t ↦ θ ≤ actualActivity E H ω i t) ≤
              (passageTime ν target x₀ (θ + C.error) : WithTop ℝ))) ∧
    (∀ (a : A) (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (L T : ℝ≥0),
      ∀ᵐ ω ∂μ, ∀ q : ℝ, 0 < q →
        Tendsto (fun m ↦ ∑ k ∈ Finset.range m,
          (CompleteProjection.innovation E a b (L + unifPart T m (k+1)) ω -
            CompleteProjection.innovation E a b (L + unifPart T m k) ω)^2) atTop (𝓝 q) →
        ¬ (MonotoneOn (fun t ↦ CompleteProjection.read E a b t ω) (Icc L (L+T)) ∨
          AntitoneOn (fun t ↦ CompleteProjection.read E a b t ω) (Icc L (L+T)))) ∧
    (∀ (T err : ℝ) (actual reference : ℝ → ℝ), 0 ≤ err →
      (∀ t ∈ Icc 0 T, |actual t - reference t| ≤ err) →
      ArrivalBracket T err actual reference ∧
      ∀ θ : ℝ,
        firstHit T (fun t ↦ θ ≤ reference t + err) = firstHit T (fun t ↦ θ - err ≤ reference t) ∧
        firstHit T (fun t ↦ θ ≤ reference t - err) = firstHit T (fun t ↦ θ + err ≤ reference t)) ∧
    (∀ (T θ err : ℝ), 0 ≤ T → 0 < err →
      ∃ actual reference : ℝ → ℝ, Continuous actual ∧ Continuous reference ∧
        (∀ t ∈ Icc 0 T, |actual t - reference t| ≤ err) ∧
        firstHit T (fun t ↦ θ ≤ reference t) = ((0 : ℝ) : WithTop ℝ) ∧
        firstHit T (fun t ↦ θ ≤ actual t) = ⊤) ∧
    (∀ (T ν target x₀ θ err : ℝ), 0 < ν → 0 ≤ err → x₀ < θ - err → θ + err < target →
      passageTime ν target x₀ (θ + err) ≤ T →
      firstHit T (fun t ↦ θ - err ≤ referenceActivity ν target x₀ t) =
          (passageTime ν target x₀ (θ - err) : WithTop ℝ) ∧
        firstHit T (fun t ↦ θ ≤ referenceActivity ν target x₀ t) =
          (passageTime ν target x₀ θ : WithTop ℝ) ∧
        firstHit T (fun t ↦ θ + err ≤ referenceActivity ν target x₀ t) =
          (passageTime ν target x₀ (θ + err) : WithTop ℝ) ∧
        passageTime ν target x₀ (θ - err) =
          Real.log ((target - x₀) / (target - θ + err)) / ν ∧
        passageTime ν target x₀ θ = Real.log ((target - x₀) / (target - θ)) / ν ∧
        passageTime ν target x₀ (θ + err) =
          Real.log ((target - x₀) / (target - θ - err)) / ν ∧
        passageTime ν target x₀ θ - passageTime ν target x₀ (θ - err) =
          Real.log (1 + err / (target - θ)) / ν ∧
        passageTime ν target x₀ (θ + err) - passageTime ν target x₀ θ =
          -Real.log (1 - err / (target - θ)) / ν ∧
        0 < 1 - err / (target - θ) ∧ 0 < 1 + err / (target - θ)) ∧
    (∀ (T ν target x₀ θ err : ℝ), x₀ < target → target ≤ θ + err →
      firstHit T (fun t ↦ θ + err ≤ referenceActivity ν target x₀ t) = ⊤) := by
  have hlogs : ∀ (T ν target x₀ θ err : ℝ), 0 < ν → 0 ≤ err → x₀ < θ - err →
      θ + err < target → passageTime ν target x₀ (θ + err) ≤ T →
      firstHit T (fun t ↦ θ - err ≤ referenceActivity ν target x₀ t) =
          (passageTime ν target x₀ (θ - err) : WithTop ℝ) ∧
        firstHit T (fun t ↦ θ ≤ referenceActivity ν target x₀ t) =
          (passageTime ν target x₀ θ : WithTop ℝ) ∧
        firstHit T (fun t ↦ θ + err ≤ referenceActivity ν target x₀ t) =
          (passageTime ν target x₀ (θ + err) : WithTop ℝ) ∧
        passageTime ν target x₀ (θ - err) =
          Real.log ((target - x₀) / (target - θ + err)) / ν ∧
        passageTime ν target x₀ θ = Real.log ((target - x₀) / (target - θ)) / ν ∧
        passageTime ν target x₀ (θ + err) =
          Real.log ((target - x₀) / (target - θ - err)) / ν ∧
        passageTime ν target x₀ θ - passageTime ν target x₀ (θ - err) =
          Real.log (1 + err / (target - θ)) / ν ∧
        passageTime ν target x₀ (θ + err) - passageTime ν target x₀ θ =
          -Real.log (1 - err / (target - θ)) / ν ∧
        0 < 1 - err / (target - θ) ∧ 0 < 1 + err / (target - θ) := by
    intro T ν target x₀ θ err hν he hl hu hT
    obtain ⟨hlo, hhi, hm, hp, hpos, hneg⟩ := result_02_20_5_logs_L636 hν he hl hu hT
    have hθ : passageTime ν target x₀ θ ≤ T :=
      (passageTime_need_mono hν (by linarith) (by linarith) hu).trans hT
    exact ⟨hlo, constant_reference_firstHit hν (by linarith) (by linarith) hθ, hhi,
      passage_logs ν target x₀ θ err |>.1, passage_logs ν target x₀ θ err |>.2.1,
      passage_logs ν target x₀ θ err |>.2.2, hm, hp, hpos, hneg⟩
  refine ⟨⟨C.good, C.good_measurable, C.good_subset, C.good_mass,
    fun S hS ↦ C.good_mass.trans (measureReal_mono hS (measure_ne_top _ _)), ?_⟩,
    fun a b L T ↦ result_02_20_5_interval_nonmonotone_L636 E a b L T,
    fun T err actual reference herr distance ↦ ⟨arrivalBracket herr distance, fun θ ↦
      ⟨(result_02_20_5_censored_L636 (θ := θ) herr distance).2.1,
        (result_02_20_5_censored_L636 (θ := θ) herr distance).2.2.1⟩⟩,
    fun T θ err hT herr ↦ plateau_witness hT θ herr, hlogs,
    fun T ν target x₀ θ err hs hgap ↦ upper_unreachable hs hgap⟩
  intro ω hω
  have hge : ∀ c, 0 ≤ C.guardError c := by
    intro c
    cases c
    · exact C.scoreError_nonneg false
    · exact le_max_of_le_left C.error_nonneg
  have hact : ∀ i : Item (N := N),
      ArrivalBracket H C.error (actualActivity E H ω i) (referenceActivityRead C ω i) :=
    fun i ↦ arrivalBracket C.error_nonneg fun t ht ↦ activity_distance C hω i t ht
  refine ⟨?_, ?_, ?_, ?_, fun a c i ↦ arrivalBracket (hge c)
    (fun t ht ↦ C.guard_distance hω a c t ht i), hact, ?_⟩
  · intro items t₀ t₁ h θ
    have hne : (Icc t₀ t₁).Nonempty := nonempty_Icc.mpr h
    have hx : ∀ (p : C(HorizonTime H, GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ))
        (θ' : ℝ), infCount items (Icc t₀ t₁) (stateView E p).activity θ' =
          intervalCount items (Icc t₀ t₁) (stateView E p).activity θ' :=
      fun p θ' ↦ infCount_eq _ _ _ _ hne fun i ↦ path_bddBelow p _ _
    simp only [hx]
    obtain ⟨hl, hu⟩ := interval_count_sandwich items (Icc t₀ t₁) _
      (stateView E (C.reference.path ω)).activity
      (fun t _ i _ ↦ (C.good_close hω).1 t i) (level := θ)
    exact ⟨hl, hu, fun he ↦ le_antisymm (hu.trans_eq he.symm) hl⟩
  · intro i j s t growth
    have hc := (C.good_close hω).1
    have hsi := (abs_le.mp (hc s i)).2
    have hsj := (abs_le.mp (hc s j)).1
    have hti := (abs_le.mp (hc t i)).1
    have htj := (abs_le.mp (hc t j)).2
    linarith
  · intro a c winner U hU hUH hr qualifies rivals
    have h0 : E.observed.nativeRelease H ω a c 0 = 0 := by
      unfold ObservedContinuation.nativeRelease
      rw [(E.observed.nativeSchedule H ω a c).initial_release, hr]
      simp
    have hmark := first_label_outputs E.observed H ω a c 0 winner (L := 0)
      (fun t i ↦ C.referenceGuard ω a c t i) hU hUH (by rw [h0]; exact ⟨le_rfl, hU⟩)
      (fun t ht i ↦ C.guard_distance hω a c t ⟨ht.1, ht.2.trans hUH⟩ i) qualifies rivals
    rwa [h0] at hmark
  · intro a c k winner L U hL hLU hUH release qualifies rivals
    exact first_label_outputs E.observed H ω a c k winner
      (fun t i ↦ C.referenceGuard ω a c t i) hLU hUH release
      (fun t ht i ↦ C.guard_distance hω a c t ⟨hL.trans ht.1, ht.2.trans hUH⟩ i)
      qualifies rivals
  · intro i ν target x₀ θ hν hl hu hT hshape
    have hshape' : ∀ t ∈ Icc (0 : ℝ) H,
        referenceActivityRead C ω i t = referenceActivity ν target x₀ t := fun t ht ↦ by
      rw [hshape t ht, expConv_constant_target hν]
    obtain ⟨hlo, -, hhi, -⟩ := hlogs H ν target x₀ θ C.error hν C.error_nonneg hl hu hT
    have hb := (hact i).bracket θ
    have e₁ : firstHit H (fun t ↦ θ - C.error ≤ referenceActivityRead C ω i t) =
        firstHit H (fun t ↦ θ - C.error ≤ referenceActivity ν target x₀ t) :=
      firstHit_congr fun t ht ↦ by rw [hshape' t ht]
    have e₂ : firstHit H (fun t ↦ θ + C.error ≤ referenceActivityRead C ω i t) =
        firstHit H (fun t ↦ θ + C.error ≤ referenceActivity ν target x₀ t) :=
      firstHit_congr fun t ht ↦ by rw [hshape' t ht]
    rw [e₁, hlo, e₂, hhi] at hb
    exact hb

end
end MindFormal.A777ReferencePath
