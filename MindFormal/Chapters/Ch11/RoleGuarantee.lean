import MindFormal.Chapters.Ch11.RoleReadCopy
import MindFormal.Example.PageRoleWorld
import MindFormal.Example.PageRoleNoise
set_option linter.style.header false

/-! PG1.13: the explicit eleven-content mind, with its own priced innovations. -/
namespace MindFormal.PageRole
noncomputable section
open Set MeasureTheory Page PageFamily Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (π : Equiv.Perm (Fin 11))
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B)
  (W : ConstructedWorld (mind (parameters π)) B) (r : Bool)

local notation "P" => parameters π
local notation "E" => experimentWorld P B hB allEnd W
local notation "Δ" => roleLinkError P 1 1 relationCap
  (jumpVariation cut (targetJump π (some r)) acquisitionEnd) noiseLevel noiseLevel acquisitionEnd

theorem acquisition_error_le (taught : Option Bool) :
    roleLinkError P 1 1 relationCap (jumpVariation cut (targetJump π taught) acquisitionEnd)
      noiseLevel noiseLevel acquisitionEnd ≤ acquisitionError π :=
  (role_budgets_mono P (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num [relationCap]) (by norm_num [noiseLevel])
    (variation_bound π taught acquisitionEnd) le_rfl).2.1

/-- The taught role and all eleven names are parameters. The world holds
are precisely acquisition return, ready blank, cue until the first request,
and the interface's copy. Admission, run, all numerical margins, native
request, awareness and the 132-row probability are conclusions. -/
theorem role_guarantee (I : Set Ω) {ε : ℝ} (hI : B.μ.real Iᶜ ≤ ε)
    (htrain : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) acquisitionEnd →
      ∀ hist, ChronologicalHistory hist → ∀ i,
      0 ≤ strictPastInput W.world s hist ω i - display π (some r) s i ∧
      strictPastInput W.world s hist ω i - display π (some r) s i ≤ (P).a)
    (hblank : ∀ᵐ ω ∂B.μ, ∀ s ∈ Ioc (blankStart : ℝ) acquisitionEnd,
      ∀ hist, ChronologicalHistory hist → ∀ i, strictPastInput W.world s hist ω i ≤ (P).a)
    (hquery : ∀ᵐ ω ∂B.μ, ∀ s ∈ Ioc (acquisitionEnd : ℝ) (acquisitionEnd + queryLength : ℝ≥0),
      ∀ hist, ChronologicalHistory hist →
      (∀ i, strictPastInput W.world s hist ω i ≤ (P).activity.σ + (P).a) ∧
      ((∀ n τ i, hist.val n = (τ, Sum.inl i) → (acquisitionEnd : ℝ) ≤ τ → s ≤ τ) →
        ∀ i, |strictPastInput W.world s hist ω i - roleCueInput P (π 2) i| ≤ (P).a))
    (hpost : ∀ᵐ ω ∂B.μ, ∀ s ∈ Ioc (acquisitionEnd : ℝ) allEnd,
      ∀ hist, ChronologicalHistory hist → ∀ i,
      strictPastInput W.world s hist ω i ≤ (P).activity.σ + (P).a)
    (hcopy : ∀ ω ∈ I, ∀ hist, ChronologicalHistory hist → ∀ n τ,
      hist.val n = (τ, Sum.inl (π (roleName r))) →
      τ ∈ Icc (acquisitionEnd : ℝ) (acquisitionEnd + queryLength : ℝ≥0) →
      (∀ m s i, hist.val m = (s, Sum.inl i) → (acquisitionEnd : ℝ) ≤ s → τ ≤ s) →
      ∀ s ∈ Ioc τ (τ + queryLength), ∀ i,
        |strictPastInput W.world s hist ω i - roleCueInput P (π (novelName r)) i| ≤ (P).a) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 264 * Real.exp (-125000) - ε ≤ B.μ.real good ∧
      ∀ ω ∈ good, ∃ n τ,
        τ ∈ Icc (acquisitionEnd : ℝ) (acquisitionEnd + queryLength : ℝ≥0) ∧
        (E).supportRecord allEnd false n ω = (τ, Sum.inl (π (roleName r))) ∧
        (∀ m s i, (E).supportRecord allEnd false m ω = (s, Sum.inl i) →
          (acquisitionEnd : ℝ) ≤ s → τ ≤ s) ∧
        π (novelName r) ∈ (E).aware ω (τ + queryLength) (P).awareness ∧
        (∀ s > τ, firstQueryRole acquisitionEnd (actionPast s
          ((((E).supportHistory ω).toFinite allEnd).coupledHistory false).val) =
            some (π (roleName r))) ∧
        ∀ i j, |mindRelation (((E).supportHistory ω).state (τ + queryLength)) i j -
          mindRelation (((E).supportHistory ω).state τ) i j| ≤ queryChange π := by
  have hd : Δ ≤ acquisitionError π := acquisition_error_le π (some r)
  have hδ : Δ + queryChange π ≤ queryError π := add_le_add hd le_rfl
  have hm := read_numbers_of_error π hδ
  have hclose : roleDoseBound P 1 1 acquisitionEnd + Δ < relationCap :=
    (add_le_add le_rfl hd).trans_lt
      ((acquisition_numbers π).2.2.1.trans (acquisition_numbers π).2.2.2.1)
  have hready : ∀ s ∈ Icc ((acquisitionEnd : ℝ) - (P).pause false) acquisitionEnd,
      roleBlankBound P 1 relationCap (2 * noiseLevel) (s - blankStart) +
        2 * (P).a < (P).action := by
    intro s hs
    have ht : 9 / 100 ≤ s - blankStart := by
      norm_num [acquisitionEnd, blankStart, parameters] at hs ⊢
      linarith [hs.1]
    have hb := (blank_number π ht).2
    norm_num [parameters] at hb ⊢
    linarith
  have hread := role_read_copy_certificate P B hB allEnd W
    acquisitionEnd queryLength blankStart cut (inputJump π (some r)) (targetJump π (some r))
    demoStart (π (roleName r)) (π 2) (U := 1) (X := 1) (Kw := relationCap) (Q := queryCap)
    (bx := noiseLevel) (bw := noiseLevel) (bq := 2 * noiseLevel) (bWq := 2 * noiseLevel)
    (bb := 2 * noiseLevel) (Te := demoTarget) (d := 1)
    cut_nonneg rfl (by norm_num) (by norm_num [noiseLevel]) (by norm_num [noiseLevel])
    (by norm_num [relationCap]) (by norm_num [queryCap]) (by norm_num [noiseLevel])
    (by norm_num [noiseLevel]) (by norm_num [noiseLevel]) (acquisition_numbers π).2.2.2.2
    (fun s _ i ↦ display_bounds π (some r) s i)
    (fun s _ i ↦ congrFun (display_model π (some r) s) i) htrain hclose
    (by norm_num [demoTarget]) (by norm_num) demo_intervals.1 demo_intervals.2.1
    demo_intervals.2.2 (fun k s hs ↦ teaching_plateau π r k hs)
    (by cases r <;> simp [parameters, roleName])
    (fun i hi hn ↦ ⟨(wrong_absent π r i hi hn).1, fun s _ ↦ (wrong_absent π r i hi hn).2 s⟩)
    (by norm_num [blankStart, acquisitionEnd, parameters]) hblank hquery
    (by norm_num [parameters, relationCap]) hready
    (lt_trans (by norm_num) (query_numbers π).2.2.1)
    (read_exponential π).1 hm.1 hm.2.1 hm.2.2 queryLength (π (novelName r)) I
    (bc := 2 * noiseLevel) (by norm_num [noiseLevel]) le_rfl (query_numbers π).2.1 hpost hcopy
    (copy_number π)
  have := B.probability
  apply certified_event B.μ ((E).ownExcursion billedRow (fun _ ↦ noiseLevel) (fun _ ↦ 0) allEnd)
    I _ (noise_price π B hB W) hI
  filter_upwards [hread, noise_driver π B hB W] with ω hr hd hn hi
  have hh := hd hn
  have hx (s : ℝ) (hs : s ∈ Icc (0 : ℝ) allEnd) (i : Fin 11) := hh s hs (.inr i)
  have hw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) allEnd) (i j : Fin 11) := hh s hs (.inl (i,j))
  have htime : (acquisitionEnd : ℝ) + queryLength ≤ allEnd := by
    norm_num [acquisitionEnd, allEnd, queryLength]
  have hT : (acquisitionEnd : ℝ) ≤ allEnd := by norm_num [acquisitionEnd, allEnd, queryLength]
  have ha : (blankStart : ℝ) ∈ Icc (0 : ℝ) allEnd := by
    norm_num [blankStart, acquisitionEnd, allEnd, queryLength]
  apply hr hi (fun s hs i ↦ hx s hs i)
    (fun s hs i j ↦ hw s ⟨hs.1, hs.2.trans hT⟩ i j)
  · intro s hs i
    have h := restart_bound (f := fun t ↦ ((E).supportHistory ω).driver t.toNNReal
      (.inr (.inl i))) (fun t ht ↦ hx t ht i)
      ⟨acquisitionEnd.coe_nonneg, hT⟩ ⟨acquisitionEnd.coe_nonneg.trans hs.1, hs.2.trans htime⟩
    simpa only [Real.toNNReal_coe] using h
  · intro s hs i j
    have h := restart_bound (f := fun t ↦ ((E).supportHistory ω).driver t.toNNReal (.inl (i,j)))
      (fun t ht ↦ hw t ht i j) ⟨acquisitionEnd.coe_nonneg, hT⟩
      ⟨acquisitionEnd.coe_nonneg.trans hs.1, hs.2⟩
    simpa only [Real.toNNReal_coe] using h
  · intro s hs i
    have h := restart_bound (f := fun t ↦ ((E).supportHistory ω).driver t.toNNReal
      (.inr (.inl i))) (fun t ht ↦ hx t ht i) ha
      ⟨blankStart.coe_nonneg.trans hs.1, hs.2.trans hT⟩
    simpa only [Real.toNNReal_coe] using h
  · intro τ hτ s hs i j
    apply restart_bound (fun t ht ↦ hw t ht i j)
      ⟨acquisitionEnd.coe_nonneg.trans hτ.1, hτ.2.trans htime⟩
    refine ⟨(acquisitionEnd.coe_nonneg.trans hτ.1).trans hs.1, ?_⟩
    have hh : (allEnd : ℝ) = acquisitionEnd + (queryLength + queryLength) := rfl
    rw [hh]
    have ht : τ ≤ (acquisitionEnd : ℝ) + queryLength := hτ.2
    linarith [hs.2]
  · intro τ hτ s hs i
    apply restart_bound (fun t ht ↦ hx t ht i)
      ⟨acquisitionEnd.coe_nonneg.trans hτ.1, hτ.2.trans htime⟩
    refine ⟨(acquisitionEnd.coe_nonneg.trans hτ.1).trans hs.1, ?_⟩
    have hh : (allEnd : ℝ) = acquisitionEnd + (queryLength + queryLength) := rfl
    rw [hh]
    have ht : τ ≤ (acquisitionEnd : ℝ) + queryLength := hτ.2
    linarith [hs.2]

/-- The explicitly constructed page discharges every presentation and
return hold. Its exact interface satisfies every nonnegative reliability
allowance ε, which remains visible in the stated guarantee. -/
theorem concrete_role_guarantee {ε : ℝ} (hε : 0 ≤ ε) :
    let run := experimentWorld (parameters π) B hB allEnd (world π (some r) B)
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 264 * Real.exp (-125000) - ε ≤ B.μ.real good ∧
      ∀ ω ∈ good, ∃ n τ,
        τ ∈ Icc (acquisitionEnd : ℝ) (acquisitionEnd + queryLength : ℝ≥0) ∧
        run.supportRecord allEnd false n ω = (τ, Sum.inl (π (roleName r))) ∧
        (∀ m s i, run.supportRecord allEnd false m ω = (s, Sum.inl i) →
          (acquisitionEnd : ℝ) ≤ s → τ ≤ s) ∧
        π (novelName r) ∈ run.aware ω (τ + queryLength) (parameters π).awareness ∧
        (∀ s > τ, firstQueryRole acquisitionEnd (actionPast s
          (((run.supportHistory ω).toFinite allEnd).coupledHistory false).val) =
            some (π (roleName r))) ∧
        ∀ i j, |mindRelation ((run.supportHistory ω).state (τ + queryLength)) i j -
          mindRelation ((run.supportHistory ω).state τ) i j| ≤ queryChange π := by
  apply role_guarantee π B hB (world π (some r) B) r Set.univ (by simpa using hε)
  · exact Eventually.of_forall fun ω ↦ Eventually.of_forall fun s hs hist _ i ↦
      world_acquisition π (some r) B s hs.2 hist ω i
  · exact Eventually.of_forall fun ω s hs hist _ i ↦ world_blank π (some r) B hs hist ω i
  · exact Eventually.of_forall fun ω s hs hist _ ↦
      ⟨world_post_bound π (some r) B hs.1 hist ω,
        fun hn ↦ world_query π (some r) B hs.1 hist ω hn⟩
  · exact Eventually.of_forall fun ω s hs hist _ i ↦
      world_post_bound π (some r) B hs.1 hist ω i
  · intro ω _ hist hc n τ hn hτ hf s hs i
    exact world_copy π (some r) B r hist hc hn hτ.1 hs.1 hf ω i

/-- The single excursion event covers acquisition, the query and the
complete copy, within the printed four-unit probability horizon. -/
theorem allEnd_lt_four : (allEnd : ℝ) < 4 := by
  norm_num [allEnd, acquisitionEnd, queryLength]

end
end MindFormal.PageRole
