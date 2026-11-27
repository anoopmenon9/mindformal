import MindFormal.Chapters.Ch16.A695LogicPaper.DrawIterationStep
import MindFormal.Tools.A695LogicPaper.DrawCount

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

local notation "E" => drawExperiment P σs hs ground complete H v initial draw bit start table
local notation "bits" => idealBit P σs (E)
local notation "mode" => drawInvocation P σs (E) initial draw bit start table
local notation "cert" => programCertificate P σs (E) initial draw bit start table
local notation "ready" => programReady P σs hs ground complete H v initial draw bit start table
local notation "records" =>
  programStepRecord P σs hs ground complete H v initial draw bit start table

/-- All successful prefixes of the mixed program are derived on one native
run. No state, clock, paper, value or relation bank is reinitialized. -/
theorem program_native_ready (count : ℕ) (hH : (count : ℝ≥0) ≤ H) :
    ∀ k ≤ count,∀ᵐ ω ∂ground.μ,ω ∈ prefixEvent cert k → ready k ω := by
  intro k
  induction k with
  | zero =>
    intro _
    apply Filter.Eventually.of_forall
    intro ω _
    refine ⟨?_,?_,?_⟩
    · simpa only [Nat.cast_zero] using
        draw_initial_entry P σs hs ground complete H v initial draw bit start table ω
    · simpa only [Nat.cast_zero,idealLabel] using
        draw_prepared_first_act P σs hs ground complete H v initial draw bit start table ω
    · simpa only [receivedPaper,drawExperiment,idealTape] using
        draw_prepared_first_paper P σs hs ground complete H v initial draw bit start table ω
  | succ k ih =>
    intro hk
    have hh : (k : ℝ≥0)+1 ≤ H :=
      (show (k : ℝ≥0)+1 ≤ count by exact_mod_cast hk).trans hH
    have hn := (program_native_step P σs hs ground complete H v initial draw bit start table
      k hh univ MeasurableSet.univ (ih (by omega))).2
    simpa only [univ_inter] using hn.mono (fun _ h hpre ↦ (h hpre).1)

theorem program_native_records (count : ℕ) (hH : (count : ℝ≥0) ≤ H) :
    ∀ k<count,∀ᵐ ω ∂ground.μ,ω ∈ prefixEvent cert (k+1) → records k ω := by
  intro k hk
  have hh : (k : ℝ≥0)+1 ≤ H :=
    (show (k : ℝ≥0)+1 ≤ count by exact_mod_cast Nat.succ_le_of_lt hk).trans hH
  have hr := program_native_ready P σs hs ground complete H v initial draw bit start table
    count hH k hk.le
  have hn := (program_native_step P σs hs ground complete H v initial draw bit start table
    k hh univ MeasurableSet.univ hr).2
  simpa only [univ_inter] using hn.mono (fun _ h hpre ↦ (h hpre).2)

/-- The complete native discrepancy, including a failed exit or native act,
is bounded conditionally on every event in the complete pre-battery past.
Pure program visit bounds count adaptive branches; actual bits need not be
independent, and no continuation after a failed certificate is asserted. -/
theorem program_native_coupling (count ordinary draws : ℕ)
    (hH : (count : ℝ≥0) ≤ H)
    (hordinary : ∀ u : ℕ → Bool,((Finset.range count).filter
      (fun k ↦ (idealTape initial draw bit start table u k).view≠draw)).card ≤ ordinary)
    (hdraws : ∀ u : ℕ → Bool,((Finset.range count).filter
      (fun k ↦ (idealTape initial draw bit start table u k).view=draw)).card ≤ draws)
    {B : Set Ω} (hB : MeasurableSet[ground.filtration 0] B) :
    ground.μ.real (B ∩ {ω | (∃ k ≤ count,¬ ready k ω) ∨ ∃ k<count,¬ records k ω}) ≤
      min 1 ((ordinary : ℝ)*ordinaryPrice (viewCount Γ) P.K P.parameters.σ+
        (draws : ℝ)*couplingPrice (viewCount Γ) P σs)*ground.μ.real B := by
  let := ground.probability
  have hr := program_native_ready P σs hs ground complete H v initial draw bit start table count hH
  have hrec := program_native_records P σs hs ground complete H v initial
    draw bit start table count hH
  have hpo : 0 ≤ ordinaryPrice (viewCount Γ) P.K P.parameters.σ := by
    unfold ordinaryPrice
    positivity
  have hps : 0 ≤ couplingPrice (viewCount Γ) P σs := by
    have hb := bias_nonneg (viewCount Γ) P
    have hcount : 0 ≤ (viewCount Γ : ℝ)+4-2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (viewCount Γ)]
    unfold couplingPrice
    refine le_min zero_le_one (add_nonneg ?_ (div_nonneg (by linarith) (Real.sqrt_nonneg _)))
    unfold drawPrice
    exact le_min zero_le_one (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hcount) (Real.exp_pos _).le)
      (by positivity)) (by positivity))
  have hBm : MeasurableSet B := ground.filtration.le 0 _ hB
  have hm (k : ℕ) (_hk : k<count) : MeasurableSet (mode k) :=
    (E).ground.filtration.le k _ (draw_invocation_known P σs (E) initial draw bit start table k)
  have hOrd (ω : Ω) : ((Finset.range count).filter (fun k ↦ ω ∉ mode k)).card ≤ ordinary := by
    simpa only [drawInvocation,mem_ofPred_eq] using hordinary (fun j ↦ bits j ω)
  have hDraw (ω : Ω) : ((Finset.range count).filter (fun k ↦ ω ∈ mode k)).card ≤ draws := by
    simpa only [drawInvocation,mem_ofPred_eq] using hdraws (fun j ↦ bits j ω)
  have hp := adaptive_prefix_bill_on (μ := ground.μ) B hBm cert mode count ordinary draws
    hpo hps hm hOrd hDraw (fun k hk ↦ ?_)
  · have hall : ∀ᵐ ω ∂ground.μ,∀ k,k ≤ count → ω ∈ prefixEvent cert k → ready k ω := by
      apply ae_all_iff.mpr
      intro k
      by_cases hk : k ≤ count
      · exact (hr k hk).mono fun _ h _ ↦ h
      · exact Filter.Eventually.of_forall fun _ h ↦ (hk h).elim
    have hrecord : ∀ᵐ ω ∂ground.μ,∀ k,k<count → ω ∈ prefixEvent cert (k+1) → records k ω := by
      apply ae_all_iff.mpr
      intro k
      by_cases hk : k<count
      · exact (hrec k hk).mono fun _ h _ ↦ h
      · exact Filter.Eventually.of_forall fun _ h ↦ (hk h).elim
    have hbad := measureReal_mono_almostSure (μ := ground.μ)
      (S := B ∩ {ω | (∃ k ≤ count,¬ ready k ω) ∨ ∃ k<count,¬ records k ω})
      (T := B ∩ (prefixEvent cert count)ᶜ) (by
        filter_upwards [hall,hrecord] with ω hω hrecords ha
        refine ⟨ha.1,?_⟩
        intro hpre
        rcases ha.2 with hb | hb
        · obtain ⟨k,hk,hkbad⟩ := hb
          exact hkbad (hω k hk (prefixEvent_subset hk hpre))
        · obtain ⟨k,hk,hkbad⟩ := hb
          exact hkbad (hrecords k hk (prefixEvent_subset (Nat.succ_le_of_lt hk) hpre)))
    by_cases hcap : (ordinary : ℝ)*ordinaryPrice (viewCount Γ) P.K P.parameters.σ+
        (draws : ℝ)*couplingPrice (viewCount Γ) P σs ≤ 1
    · rw [min_eq_right hcap]
      exact hbad.trans hp
    · rw [min_eq_left (le_of_not_ge hcap),one_mul]
      exact measureReal_mono inter_subset_left
  · have hh : (k : ℝ≥0)+1 ≤ H :=
      (show (k : ℝ≥0)+1 ≤ count by exact_mod_cast Nat.succ_le_of_lt hk).trans hH
    exact (program_native_step P σs hs ground complete H v initial draw bit start table k hh
      B ((ground.filtration.mono (show (0 : ℝ≥0) ≤ k from bot_le)) _ hB)
      (hr k hk.le)).1

end
end MindFormal.A695LogicPaper.PrivatePaper
