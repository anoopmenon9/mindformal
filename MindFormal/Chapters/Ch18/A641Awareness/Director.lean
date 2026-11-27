import MindTag
import MindFormal.Tools.A641Awareness.Director
import MindFormal.Run.A641Awareness.GazeHorizon
import MindFormal.Run.GivenHistoryRecords.Windows
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- IC1.1--3, conditional on the acquired word/object and gaze routes.
The director's instruction and the listener's gaze are actual V searches,
proved from all-output score/calendar tests. The strict-past receipt uses
the actual records and preserves hidden competitors in the listener's own
pool. The gaze motor is not identified with an external eye-tracker. -/
@[clause "21.13" 1]
theorem result_21_13_1_L645 (H : ℝ≥0) (ω : Ω) (director listener : A)
    (word : Fin (N director)) (hiddenMotor : Fin (N listener))
    (wc wr wp gc gr gp : Fin 1 → ℝ)
    (wordRoute : GivenHistoryRecords.WindowTests E.observed H director ω
      (fun _ : Fin 1 ↦ word) wc wr wp)
    (gazeRoute : GivenHistoryRecords.WindowTests E.observed H listener ω
      (fun _ : Fin 1 ↦ hiddenMotor) gc gr gp) :
    (∃ t, (GivenHistoryRecords.search E.observed H director ω 0).event = some (t,word) ∧
      (E.observed.records H ω director false).val.val 0 = (t,Sum.inl word) ∧
      |t-wc 0| ≤ wr 0) ∧
    (∃ t, (GivenHistoryRecords.search E.observed H listener ω 0).event = some (t,hiddenMotor) ∧
      (E.observed.records H ω listener false).val.val 0 = (t,Sum.inl hiddenMotor) ∧
      |t-gc 0| ≤ gr 0) ∧
    ∀ t, E.observed.input t ω = E.receipts.emit t
      (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω := by
  exact ⟨GivenHistoryRecords.windows_of_tests E.observed H director ω _ wc wr wp wordRoute 0,
    GivenHistoryRecords.windows_of_tests E.observed H listener ω _ gc gr gp gazeRoute 0,
    fun t ↦ E.receipts.actual t ω⟩

/-- IC1.4--5's complete target and value-compensation inequality.
The target functions include every transformed pool entry; the opposing
term uses the full native vector-value bank, not a selected value kind. -/
theorem result_21_13_2_deficit_L645 {Bank : Type*} [NormedAddCommGroup Bank]
    {ν x₀ t ℓ L : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (hℓ : 0 < ℓ)
    (control hidden deficit : ℝ → ℝ)
    (hc : IntervalIntegrable control volume 0 t)
    (hh : IntervalIntegrable hidden volume 0 t)
    (hd : IntervalIntegrable deficit volume 0 t)
    (hle : ∀ s ∈ Icc 0 t, deficit s ≤ control s-hidden s)
    (read : ℝ → Bank → ℝ) (vc vh : Bank)
    (activity : ℓ*(expConv ν x₀ control t-expConv ν x₀ hidden t) ≤
      read (expConv ν x₀ control t) vc-read (expConv ν x₀ hidden t) vc)
    (value : |read (expConv ν x₀ hidden t) vc-read (expConv ν x₀ hidden t) vh| ≤ L*‖vc-vh‖) :
    ν*(∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*deficit s) ≤
      expConv ν x₀ control t-expConv ν x₀ hidden t ∧
    ℓ*(ν*(∫ s in (0 : ℝ)..t, Real.exp (-ν*(t-s))*deficit s))-L*‖vc-vh‖ ≤
      read (expConv ν x₀ control t) vc-read (expConv ν x₀ hidden t) vh := by
  have h := director_activity_deficit (x₀ := x₀) hν ht control hidden deficit hc hh hd hle
  exact ⟨h,director_score_deficit read vc vh hℓ.le h activity value⟩

/-- IC1.6: the full native two-condition, all-rivals and retained-release
certificate. A preceding hidden-competitor gaze is an actual event; its
refractory interval is included in the next-window calendar. Exclusion of
the correct response before its lower endpoint includes that interval.
The full finite-enclosure failures are charged without independence.
Population mean claims require the separately tagged count/tail controls. -/
theorem result_21_13_2_L645
    (control : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (listener : A) (correct motor : Fin (N listener))
    (hc hr hp : Fin 1 → ℝ) (ic ir ip : Fin 2 → ℝ)
    (controlCap hiddenCap : Set Ω) (hcm : MeasurableSet controlCap) (him : MeasurableSet hiddenCap)
    (εc εi : ℝ) (hpc : 1-εc ≤ μ.real controlCap) (hpi : 1-εi ≤ μ.real hiddenCap)
    (tc : ∀ ω ∈ controlCap, GivenHistoryRecords.WindowTests control.observed H listener ω
      (fun _ : Fin 1 ↦ correct) hc hr hp)
    (ti : ∀ ω ∈ hiddenCap, GivenHistoryRecords.WindowTests E.observed H listener ω
      (fun q : Fin 2 ↦ if q=0 then motor else correct) ic ir ip)
    (ctlower : 0 ≤ hc 0-hr 0) (hilower : 0 ≤ ic 1-ir 1)
    (cprior : ∀ ω ∈ controlCap, ∀ t ∈ Ico (0 : ℝ) (hc 0-hr 0),
      GivenHistoryRecords.score control.observed H listener ω t correct <
        (control.observed.member listener).reads.actionBar)
    (iprior : ∀ ω ∈ hiddenCap, ∀ t ∈ Ico (0 : ℝ) (ic 1-ir 1),
      GivenHistoryRecords.score E.observed H listener ω t correct <
        (E.observed.member listener).reads.actionBar)
    (separation : hc 0+hr 0 < ic 1-ir 1) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (εc+εi) ≤ μ.real good ∧
      ∀ ω ∈ good,
        (∃ t, (GivenHistoryRecords.search E.observed H listener ω 0).event = some (t,motor) ∧
          |t-ic 0| ≤ ir 0) ∧
        (hc 0-hr 0 ≤ identification control listener correct ω ∧
          identification control listener correct ω ≤ hc 0+hr 0) ∧
        (ic 1-ir 1 ≤ identification E listener correct ω ∧
          identification E listener correct ω ≤ ic 1+ir 1) ∧
        identification control listener correct ω < identification E listener correct ω := by
  have cb : μ.real controlCapᶜ ≤ εc := by
    have h := probReal_add_probReal_compl (μ := μ) hcm
    linarith
  have ib : μ.real hiddenCapᶜ ≤ εi := by
    have h := probReal_add_probReal_compl (μ := μ) him
    linarith
  obtain ⟨good,hgm,_,hg,hprob⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε := 0) (by simp) (fun b : Bool ↦ if b then hiddenCapᶜ else controlCapᶜ)
    (fun b : Bool ↦ if b then εi else εc)
    (fun b ↦ by
      cases b
      · exact cb
      · exact ib)
    (Q := fun _ ↦ True) (.of_forall fun _ ↦ trivial)
  refine ⟨good,hgm,?_,?_⟩
  · simpa [Fintype.sum_bool,add_comm] using hprob
  · intro ω hω
    have hωc : ω ∈ controlCap := not_not.mp (by simpa using (hg ω hω).2 false)
    have hωi : ω ∈ hiddenCap := not_not.mp (by simpa using (hg ω hω).2 true)
    obtain ⟨ct,hce,hcr,hct⟩ := GivenHistoryRecords.windows_of_tests control.observed H listener ω
      (fun _ : Fin 1 ↦ correct) hc hr hp (tc ω hωc) 0
    obtain ⟨it,hie,hir,hit⟩ := GivenHistoryRecords.windows_of_tests E.observed H listener ω
      (fun q : Fin 2 ↦ if q=0 then motor else correct) ic ir ip (ti ω hωi) 1
    have hic : (GivenHistoryRecords.search E.observed H listener ω 1).event = some (it,correct) := by
      simpa using hie
    have hctb := abs_le.mp hct
    have hitb := abs_le.mp hit
    have cbr := identification_bracket control H listener ω correct ctlower ((tc ω hωc).hH 0)
      ⟨ct,⟨by linarith,by linarith⟩,0,hce⟩ (cprior ω hωc)
    have ibr := identification_bracket E H listener ω correct hilower ((ti ω hωi).hH 1)
      ⟨it,⟨by linarith,by linarith⟩,1,hic⟩ (iprior ω hωi)
    obtain ⟨gt,hge,hgr,hgt⟩ := GivenHistoryRecords.windows_of_tests E.observed H listener ω
      (fun q : Fin 2 ↦ if q=0 then motor else correct) ic ir ip (ti ω hωi) 0
    refine ⟨⟨gt,by simpa using hge,hgt⟩,cbr,ibr,?_⟩
    linarith [cbr.2,ibr.1]

end
end MindFormal.A641Awareness
