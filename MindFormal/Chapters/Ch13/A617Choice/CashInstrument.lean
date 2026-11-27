import MindFormal.Run.A617Choice.Binary
import MindFormal.Chapters.Ch13.DescribedGrid
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

def nativeBit {P : A595Finite.Parameters E a H} {C : A595Finite.Read P}
    (D : BinaryQuery C) (ω : Ω) : Bool :=
  decide (((E.observed.records H ω a D.clock).val.val D.slot).2 = Sum.inl (D.port 0))

/-- DW5.10's shared native query event. D may depend on the realized past
and instrument values, but every field is still a primitive box/read/clock
bound. All inner questions share their preparation's F1 failure charge. -/
theorem query_battery {I K : Type*} [Fintype I]
    (T : I → A595Finite.Template E a H) (preparation : K → I)
    (D : (k : K) → Ω → BinaryQuery (T (preparation k)).comparison) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ i, (T i).noise.failure) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k,
        (∃ t ∈ Icc (D k ω).lower (D k ω).upper, ∃ b : Fin 2,
          (E.observed.records H ω a (D k ω).clock).val.val (D k ω).slot =
            (t, Sum.inl ((D k ω).port b))) ∧
        ((D k ω).band < (D k ω).contrast → nativeBit (D k ω) ω = true) ∧
        ((D k ω).contrast < -(D k ω).band → nativeBit (D k ω) ω = false) := by
  obtain ⟨good, hm, hp, hg⟩ := A595Finite.Template.finite_event T
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω k
  obtain ⟨t, ht, b, he, hpos, hneg⟩ := (D k ω).native (hg ω hω (preparation k))
  refine ⟨⟨t, ht, b, he⟩, ?_, ?_⟩
  · intro hh
    simp [nativeBit, he, hpos hh]
  · intro hh
    have h10 : (D k ω).port 1 ≠ (D k ω).port 0 :=
      (D k ω).injective.ne (by decide)
    simp [nativeBit, he, hneg hh, h10]

/-- 16.25.11; ORDER L621, full finite native cash instrument at DW5.10's
printed conditional calibration. E retains all writers/kinds, full pool,
D4, original finite noise, physical activity floor, focus, returned acts
and unfinished pulses. Each D uses the actual carried release, either
clock, all unoffered outputs and independently evaluated primitive bounds.
No binary answer, reset or desired successful event is a premise. Every
query is binary even in the unresolved band; outside it the full amount
comparator, including its residual, fixes the sign. One F1 event per
preparation and the separate instrument event give the summed bill.
Decoder soundness/totality are instrument semantics on arbitrary words.
The general interval applies without an inverse or derivative lower bound;
monotone inverse endpoints may instantiate its outer tests. A positive
derivative bound on the COMPLETE comparator gives e/slope+grid by the mean
value theorem. Otherwise only the certified interval is asserted. Missing
brackets remain Option censoring. A direction needs the entire certified
interval beyond the mean. The amounts/comparator/query data may depend on
the realized past under their primitive uniform holds. No acquisition,
population inference or mean-zero innovation premise is added. No steps. -/
@[clause "16.25" 11]
theorem result_16_25_11_L621 {I K Cells : Type*} [Fintype I]
    (T : I → A595Finite.Template E a H) (preparation : K → I)
    (D : (k : K) → Ω → BinaryQuery (T (preparation k)).comparison)
    (cell : K → Cells) (amount : K → Ω → ℝ)
    (F : Cells → Ω → ℝ → ℝ) (Q : Cells → Ω → ℝ) (e : Cells → ℝ)
    (calibration : ∀ k ω, (D k ω).contrast = Q (cell k) ω - F (cell k) ω (amount k ω))
    (bands : ∀ k ω, (D k ω).band = e (cell k))
    (instrument : Set Ω) (hmeas : MeasurableSet instrument) (ε : ℝ)
    (hmass : 1 - ε ≤ μ.real instrument)
    (decode : Cells → Ω → (K → Bool) → Option ℝ)
    (lo hi : Cells → Ω → ℝ) (grid tolerance : Cells → ℝ)
    (represented : Cells → Ω → Set ℝ)
    (hleft : ∀ k ω, amount k ω < lo (cell k) ω →
      F (cell k) ω (amount k ω) < Q (cell k) ω - e (cell k))
    (hright : ∀ k ω, hi (cell k) ω < amount k ω →
      Q (cell k) ω + e (cell k) < F (cell k) ω (amount k ω))
    (sound : ∀ ω ∈ instrument, ∀ word : K → Bool, ∀ c r,
      decode c ω word = some r → ∃ j k,
        cell j = c ∧ cell k = c ∧ amount j ω ≤ amount k ω ∧ word j ≠ word k ∧
        amount k ω - amount j ω + tolerance c ≤ grid c ∧
        r ∈ Icc (amount j ω - tolerance c) (amount k ω + tolerance c) ∧ r ∈ represented c ω)
    (total : ∀ ω ∈ instrument, ∀ word : K → Bool, ∀ c,
      (∃ j k, cell j = c ∧ cell k = c ∧ amount j ω ≤ amount k ω ∧
        word j = true ∧ word k = false) → ∃ r, decode c ω word = some r)
    (sign : Cells → ℝ) (hsign : ∀ c, |sign c| = 1) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ instrument ∧
      1 - min 1 (∑ i, (T i).noise.failure) - ε ≤ μ.real good ∧
      ∀ ω ∈ good,
        (∀ k, ∃ t ∈ Icc (D k ω).lower (D k ω).upper, ∃ b : Fin 2,
          (E.observed.records H ω a (D k ω).clock).val.val (D k ω).slot =
            (t, Sum.inl ((D k ω).port b))) ∧
        (∀ c r, decode c ω (fun k ↦ nativeBit (D k ω) ω) = some r →
          r ∈ Icc (lo c ω - grid c) (hi c ω + grid c) ∩ represented c ω ∧
          (∀ root slope left right : ℝ,
            root ∈ Icc left right → F c ω root = Q c ω → 0 < slope → 0 ≤ e c →
            ContinuousOn (F c ω) (Icc left right) →
            DifferentiableOn ℝ (F c ω) (Ioo left right) →
            (∀ x ∈ Ioo left right, slope ≤ deriv (F c ω) x) →
            (∀ k, cell k = c → amount k ω ∈ Icc left right) →
            |sign c * r - sign c * root| ≤ e c / slope + grid c) ∧
          (∀ mean : ℝ, (mean < lo c ω - grid c → mean < r) ∧
            (hi c ω + grid c < mean → r < mean))) ∧
        (∀ c, (∃ j k, cell j = c ∧ cell k = c ∧ amount j ω ≤ amount k ω ∧
          F c ω (amount j ω) < Q c ω - e c ∧ Q c ω + e c < F c ω (amount k ω)) →
            ∃ r, decode c ω (fun k ↦ nativeBit (D k ω) ω) = some r) := by
  obtain ⟨good, hm, hp, hg⟩ := query_battery T preparation D
  have hp' : 1 - min 1 (∑ i, (T i).noise.failure) - ε ≤ μ.real (good ∩ instrument) := by
    have hs := measureReal_inter_add_sdiff (μ := μ) (s := good) hmeas
    have ht := probReal_add_probReal_compl (μ := μ) hmeas
    have hsub : μ.real (good \ instrument) ≤ μ.real instrumentᶜ :=
      measureReal_mono (s₂ := instrumentᶜ) (by intro ω hω; exact hω.2)
    linarith
  refine ⟨good ∩ instrument, hm.inter hmeas, (fun _ hω ↦ hω.2), hp', ?_⟩
  intro ω hω
  let word := fun k ↦ nativeBit (D k ω) ω
  have hn := hg ω hω.1
  have htrue (k : K) (hh : F (cell k) ω (amount k ω) < Q (cell k) ω - e (cell k)) :
      word k = true := by
    apply (hn k).2.1
    rw [calibration k ω, bands k ω]
    linarith
  have hfalse (k : K) (hh : Q (cell k) ω + e (cell k) < F (cell k) ω (amount k ω)) :
      word k = false := by
    apply (hn k).2.2
    rw [calibration k ω, bands k ω]
    linarith
  refine ⟨fun k ↦ (hn k).1, ?_, ?_⟩
  · intro c r hd
    obtain ⟨j, k, hj, hk, horder, hswitch, hspace, hr, hrrep⟩ := sound ω hω.2 word c r hd
    have he := DescribedChoice.switch_interval
      (fun l : {l : K // cell l = c} ↦ amount l ω) (fun l ↦ word l)
      (F c ω) (Q c ω) (e c) (lo c ω) (hi c ω) (grid c) (tolerance c) r
      (by intro l hl; simpa only [l.property] using hleft l ω (by simpa only [l.property] using hl))
      (by
        intro l hl
        simpa only [l.property] using hright l ω (by simpa only [l.property] using hl))
      (by intro l hl; exact htrue l (by simpa only [l.property] using hl))
      (by intro l hl; exact hfalse l (by simpa only [l.property] using hl))
      ⟨j, hj⟩ ⟨k, hk⟩ horder hswitch hspace hr
    refine ⟨⟨he, hrrep⟩, ?_, ?_⟩
    · intro root slope left right hroot hvalue hslope he0 hcont hdiff hderiv hamount
      obtain ⟨hl, hh⟩ := DescribedChoice.slope_outer (F c ω) hroot hvalue hslope he0
        hcont hdiff hderiv
      exact DescribedChoice.signed_switch_error
        (fun l : {l : K // cell l = c} ↦ amount l ω) (fun l ↦ word l)
        (F c ω) (Q c ω) (e c) root slope (grid c) (tolerance c) r (sign c)
        (fun l h ↦ hl _ (hamount l l.property) h)
        (fun l h ↦ hh _ (hamount l l.property) h)
        (fun l h ↦ htrue l (by simpa only [l.property] using h))
        (fun l h ↦ hfalse l (by simpa only [l.property] using h))
        ⟨j, hj⟩ ⟨k, hk⟩ horder hswitch hspace hr (hsign c)
    · intro mean
      exact ⟨fun hh ↦ hh.trans_le he.1, fun hh ↦ he.2.trans_lt hh⟩
  · intro c hc
    obtain ⟨j, k, hj, hk, horder, hl, hr⟩ := hc
    apply total ω hω.2 word c
    exact ⟨j, k, hj, hk, horder, htrue j (by simpa only [hj] using hl),
      hfalse k (by simpa only [hk] using hr)⟩

end
end MindFormal.A617Choice
