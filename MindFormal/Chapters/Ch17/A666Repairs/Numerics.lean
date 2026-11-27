import MindFormal.Run.A654StandardsWhole.FullRace
import MindFormal.Run.A654StandardsWhole.Read
import MindFormal.Chapters.Ch17.A640Standards.WorkedNumerics
import MindFormal.Chapters.Ch17.A640Standards.NativeExits

set_option linter.style.header false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.HeldPool A654StandardsWhole
open scoped NNReal BigOperators

def workedPool (q : Fin 2) : ℝ := if q=0 then 3 else 9/2
def workedNeed {M : ℕ} (ports : Fin 2 ↪ Fin M) (j : Fin M) : ℝ :=
  if j=ports 0 then 1/5 else if j=ports 1 then 1/10 else 1
def workedTarget {M : ℕ} (ports : Fin 2 ↪ Fin M) (q : Fin 2) (j : Fin M) : ℝ :=
  if j=ports 0 then max ((8/5)/workedPool q-1/10) 0
  else if j=ports 1 then max (1/workedPool q-1/10) 0 else 0
def workedWinner {M : ℕ} (ports : Fin 2 ↪ Fin M) (q : Fin 2) : Fin M :=
  if q=0 then ports 1 else ports 0
def workedUnit : ℝ := 2*rise 1 3/3

private theorem worked_deadline {M : ℕ} (ports : Fin 2 ↪ Fin M) (q : Fin 2) :
    workedNeed ports (workedWinner ports q)+1/1000 ≤
      referenceActivity 1 (workedTarget ports q (workedWinner ports q)) 0 2 := by
  have hne : ports 1≠ports 0 := by exact ports.injective.ne (by decide)
  have hd : Real.exp (-2)<(1/7 : ℝ) := by
    have h := Real.exp_neg_one_lt_d9
    have he : Real.exp (-2)=Real.exp (-1)^2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have hh : Real.exp (-1)^2<(0.3678794412 : ℝ)^2 := by gcongr
    norm_num at hh ⊢; linarith
  fin_cases q <;>
    norm_num [workedWinner,workedNeed,workedTarget,workedPool,hne,referenceActivity] <;>
    linarith

private theorem worked_pairs {M : ℕ} (ports : Fin 2 ↪ Fin M) (q : Fin 2)
    (j : Fin M) (hne : j ≠ workedWinner ports q) (ht : 0 < workedTarget ports q j) :
    (workedNeed ports (workedWinner ports q)+1/1000)*workedTarget ports q j <
      (workedNeed ports j-1/1000)*workedTarget ports q (workedWinner ports q) := by
  have hp : ports 1≠ports 0 := ports.injective.ne (by decide)
  by_cases h0 : j=ports 0
  · subst j
    fin_cases q <;>
      norm_num [workedWinner,workedNeed,workedTarget,workedPool,hp] at *
  · by_cases h1 : j=ports 1
    · subst j
      fin_cases q <;>
        norm_num [workedWinner,workedNeed,workedTarget,workedPool,hp,h0] at *
    · simp [workedTarget,h0,h1] at ht

/-- All constants in UO1.17 are bound together, including the entire
native output family and its actual inherited/released clocks below. -/
def WorkedNumbers : Prop :=
  (Worked.exampleSupport 0=8/5 ∧ Worked.exampleSupport 1=1 ∧
    workedPool 0-(8/5+1)=2/5 ∧ workedPool 1-(8/5+1)=19/10) ∧
  (∀ q : Fin 2, ∀ j : Fin 2,
    activity (1/10) (workedPool q) (rise 1 3) (Worked.exampleSupport j)=
      rise 1 3*(if q=0 then if j=0 then 13/30 else 7/30
        else if j=0 then 23/90 else 11/90)) ∧
  (passageTime 1 (max ((8/5 : ℝ)/3-1/10) 0) 0 (1/5)=Real.log (13/7) ∧
    passageTime 1 (max ((1 : ℝ)/3-1/10) 0) 0 (1/10)=Real.log (7/4) ∧
    passageTime 1 (max ((8/5 : ℝ)/(9/2)-1/10) 0) 0 (1/5)=Real.log (23/5) ∧
    passageTime 1 (max ((1 : ℝ)/(9/2)-1/10) 0) 0 (1/10)=Real.log (11/2)) ∧
  (∀ e : ℝ,
    (((1/10 : ℝ)+e)*(13/30)<((1/5 : ℝ)-e)*(7/30) ↔ e<1/200) ∧
    (((1/5 : ℝ)+e)*(11/90)<((1/10 : ℝ)-e)*(23/90) ↔ e<1/340)) ∧
  (∀ q j : Fin 2, (1/50 : ℝ)<
    |activity (1/10) (workedPool q) (rise 1 3) (Worked.exampleSupport j)-1/5|) ∧
  (0<workedUnit ∧
    activity (1/10) 3 (rise 1 3) (8/5)/workedUnit=13/20 ∧
    activity (1/10) 3 (rise 1 3) 1/workedUnit=7/20 ∧
    activity (1/10) (9/2) (rise 1 3) (8/5)/workedUnit=23/60 ∧
    activity (1/10) (9/2) (rise 1 3) 1/workedUnit=11/60 ∧
    (23/60 : ℝ)+11/60=17/30) ∧
  (1/1000 : ℝ)<1/200 ∧ (1/1000 : ℝ)<1/340

private theorem worked_numbers : WorkedNumbers := by
  obtain ⟨a,b,c,d⟩ := Worked.example_activities
  obtain ⟨ha,hb,hc,hd⟩ := Worked.result_awareness_clearance_19_22_46_L641
  refine ⟨by norm_num [Worked.exampleSupport,workedPool],?_,
    Worked.example_hits,fun e ↦ ⟨(Worked.result_race_prices_19_22_46_L641 e).1,
      (Worked.result_race_prices_19_22_46_L641 e).2.1⟩,?_,
    Worked.result_normalized_reads_19_22_46_L641,by norm_num,by norm_num⟩
  · intro q j
    fin_cases q <;> fin_cases j <;> norm_num [workedPool,Worked.exampleSupport]
    all_goals first | exact a | exact b | exact c | exact d
  · intro q j
    fin_cases q <;> fin_cases j <;> norm_num [workedPool,Worked.exampleSupport]
    · exact ha.trans_le (le_abs_self _)
    · exact hb.trans_le (le_abs_self _)
    · exact hc.trans_le (le_abs_self _)
    · linarith [neg_le_abs (activity (1/10) (9/2) (rise 1 3) 1-1/5)]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

set_option maxHeartbeats 2000000 in
-- The full two-run native comparison has many dependent certificate fields.
/-- P: UO1.17's full worked native two-run comparison.
H: Two complete experiments with the declared full
coefficient/stream enclosure, retaining original
coordinates, learning, focus pulses and returns.
The score enclosure tests every output and off-menu
rival; masks, releases and earlier slots are checked
on the same stream. The comparison profile has the
printed numerical calibration and primitive transfer
bill. Each run's own failure epsilon is below one half.
C: The exact worked numbers, activity/read enclosures,
native eligible first winners and four majority bits
hold on constructed separate native events. The fixed
unit sum-error bill holds on run one's event. The sum
of exhaustive port reads then differs from one;
equivalent presentations with the displayed bit
change cannot preserve that bit, and one fixed
deterministic selector cannot match both distinct
winning labels. Semantic and utility consequences
retain their stated conditions. No joint-majority
or independence hold is imposed. -/
@[clause "19.22" 46]
theorem result_19_22_46_L667 [Finite J]
    (E : Fin 2 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (ports : Fin 2 ↪ Fin (N a))
    (C : ∀ q, OrdinaryCertificateData (E := E q) a 3)
    (P : ∀ q, OrdinaryProfileData (C q)) (index : Fin 2 → ℕ)
    (reference_profile : ∀ q j, (P q).comparison (ports j) 3 =
      activity (1 / 10) (workedPool q) (rise 1 3) (Worked.exampleSupport j))
    (read_price : ∀ q j, (P q).error (ports j) 3 ≤ 1 / 1000)
    (enabled : ∀ q j, ((E q).observed.member a).reads.outputs (ports j) = true)
    (clocks : ∀ q ω, ω ∈ (C q).stream →
      (E q).observed.nativeRelease 3 ω a false (index q) = 0 ∧
      ∀ k, k < index q → (((E q).observed.records 3 ω a false).val.val k).2 ≠ Sum.inr () →
        (((E q).observed.records 3 ω a false).val.val k).1 < 0)
    (enclosure : ∀ q ω, ω ∈ (C q).stream →
      (∀ t ≤ 3, InCertificateBox (C q).X (C q).W (C q).v (C q).R
        ((E q).observed.path a t ω)) →
      (∀ t ∈ Icc (0 : ℝ) 3, ∀ j,
        |(E q).observed.nativeScore 3 ω a false t j -
          (referenceActivity 1 (workedTarget ports q j) 0 t +
            ((E q).observed.member a).reads.actionBar - workedNeed ports j)| ≤ 1 / 1000))
    (failure : ∀ q, (C q).toCertificate.errorProbability < 1 / 2) :
    WorkedNumbers ∧
    ∃ good : Fin 2 → Set Ω, (∀ q, MeasurableSet (good q)) ∧
      (∀ q, 1-(C q).toCertificate.errorProbability ≤ μ.real (good q)) ∧
      (∀ q, ∀ ω ∈ good q,
        FirstEligible (E := E q) (a := a) (H := 3) ω (index q) (workedWinner ports q) 0 3 ∧
        (∃ t ∈ Icc (0 : ℝ) 3, t<3 ∧
          ((E q).observed.records 3 ω a false).val.val (index q)=
            (t,Sum.inl (workedWinner ports q))) ∧
        ∀ j : Fin 2, |activity (E q).observed a 3 ω (ports j)-
          activity (1/10) (workedPool q) (rise 1 3) (Worked.exampleSupport j)| ≤ 1/1000) ∧
      (∀ q j : Fin 2,
        (1/2<μ.real {ω | (1/5 : ℝ)≤activity (E q).observed a 3 ω (ports j)}) ↔
          (q=0 ∨ j=0)) ∧
      (∀ q, 1/2<μ.real {ω |
        FirstEligible (E := E q) (a := a) (H := 3) ω (index q) (workedWinner ports q) 0 3}) ∧
      (∀ ω ∈ good 1,
        |likelihood (E 1).observed a workedUnit 3 ω (ports 0)+
          likelihood (E 1).observed a workedUnit 3 ω (ports 1)-17/30| ≤
            2*(1/1000)/workedUnit) ∧
      (∀ ω ∈ good 1,
        likelihood (E 1).observed a workedUnit 3 ω (ports 0)+
          likelihood (E 1).observed a workedUnit 3 ω (ports 1)<1) ∧
      ((1/2<μ.real {ω | (1/5 : ℝ)≤activity (E 0).observed a 3 ω (ports 1)}) ∧
        ¬(1/2<μ.real {ω | (1/5 : ℝ)≤activity (E 1).observed a 3 ω (ports 1)})) ∧
      (∀ {Meaning : Type*} (meaning : Fin 2 → Meaning), meaning 0=meaning 1 →
        ¬(∀ q r, meaning q=meaning r →
          ((1/2<μ.real {ω | (1/5 : ℝ)≤activity (E q).observed a 3 ω (ports 1)}) ↔
            (1/2<μ.real {ω | (1/5 : ℝ)≤activity (E r).observed a 3 ω (ports 1)})))) ∧
      (∀ (utility : Fin 2 → ℝ) (tieRule : (Fin 2 → ℝ) → Fin 2),
        ¬(workedWinner ports 0=ports (tieRule utility) ∧
          workedWinner ports 1=ports (tieRule utility))) ∧
      workedWinner ports 0≠workedWinner ports 1 := by
  choose good hm hs hprob hgeometry using (fun q ↦ result_19_22_37_L641 (C q))
  have hg q ω (hω : ω ∈ good q) := And.intro (hs q hω) (hgeometry q ω hω)
  have reads (q) (ω) (hω : ω ∈ good q) :
      (∀ t ∈ Icc (0 : ℝ) 3, ∀ j,
        |(E q).observed.nativeScore 3 ω a false t j -
          (referenceActivity 1 (workedTarget ports q j) 0 t +
            ((E q).observed.member a).reads.actionBar - workedNeed ports j)| ≤ 1 / 1000) ∧
      ∀ j : Fin 2, |activity (E q).observed a 3 ω (ports j)-
        activity (1/10) (workedPool q) (rise 1 3) (Worked.exampleSupport j)| ≤ 1/1000 := by
    refine ⟨enclosure q ω (hg q ω hω).1
      (fun t ht ↦ ((hg q ω hω).2.2.2 t ht).1),fun j ↦ ?_⟩
    have he := profile_on_geometry (C q) (P q) (Classical.choice (hg q ω hω).2.1)
      (hg q ω hω).1 (fun t ht ↦ ((hg q ω hω).2.2.2 t ht).1)
      (fun t ht c ↦ ((hg q ω hω).2.2.2 t ht).2 c) (ports j) ⟨3,by norm_num⟩
    norm_num only at he
    rw [reference_profile q j] at he
    simpa only [show (3 : ℝ).toNNReal = (3 : ℝ≥0) by ext; norm_num] using
      he.trans (read_price q j)
  have event (q) (ω) (hω : ω ∈ good q) :
      ∃ t ∈ Icc (0 : ℝ) 3, t<3 ∧
        ((E q).observed.records 3 ω a false).val.val (index q)=
          (t,Sum.inl (workedWinner ports q)) := by
    have hn : ∀ j, (1/1000 : ℝ)<workedNeed ports j := by
      intro j; unfold workedNeed; split_ifs <;> norm_num
    obtain ⟨t,ht,ht2,hit⟩ := full_inner_record_before (E := E q) (a := a) (H := 3)
      (index q) (workedWinner ports q) 1 2 (fun _ ↦ 1/1000) (workedTarget ports q)
      (workedNeed ports) (clocks q ω (hg q ω hω).1).1 (by norm_num)
      (by norm_num)
      (fun _ ↦ by norm_num) hn (reads q ω hω).1
      (by unfold workedWinner; split_ifs <;> apply enabled)
      (worked_deadline ports q) (fun j hj _ ht ↦ worked_pairs ports q j hj ht)
    exact ⟨t,ht,lt_of_le_of_lt ht2 (by norm_num),hit⟩
  have first (q) (ω) (hω : ω ∈ good q) :
      FirstEligible (E := E q) (a := a) (H := 3) ω (index q) (workedWinner ports q) 0 3 := by
    obtain ⟨t,ht,_,hit⟩ := event q ω hω
    exact ⟨t,ht,hit,(clocks q ω (hg q ω hω).1).2⟩
  have bits (q j : Fin 2) :
      (1/2<μ.real {ω | (1/5 : ℝ)≤activity (E q).observed a 3 ω (ports j)}) ↔
        (q=0 ∨ j=0) := by
    have margin : (1/1000 : ℝ)<
        |activity (1/10) (workedPool q) (rise 1 3) (Worked.exampleSupport j)-1/5| :=
      lt_trans (by norm_num) (worked_numbers.2.2.2.2.1 q j)
    have hh := majority_from_enclosure (hm q) (hprob q)
      (fun ω hω ↦ (reads q ω hω).2 j) (failure q) margin
    apply hh.trans
    fin_cases q <;> fin_cases j <;> norm_num [workedPool,Worked.exampleSupport] at *
    all_goals first | exact Worked.example_bits.1 | exact Worked.example_bits.2.1 |
      exact Worked.example_bits.2.2.1 | exact Worked.example_bits.2.2.2
  have normBill (ω) (hω : ω ∈ good 1) :
      |likelihood (E 1).observed a workedUnit 3 ω (ports 0)+
        likelihood (E 1).observed a workedUnit 3 ω (ports 1)-17/30| ≤
          2*(1/1000)/workedUnit := by
    apply Worked.result_actual_normalization_error_19_22_46_L641
      worked_numbers.2.2.2.2.2.1.1
    · have hh := (reads 1 ω hω).2 0
      have hr := worked_numbers.2.2.2.2.2.1.2.2.2.1
      have he := (div_eq_iff (ne_of_gt worked_numbers.2.2.2.2.2.1.1)).mp hr
      change |GivenCompleteHistory.activity (E 1).observed a 3 ω (ports 0)-
        activity (1/10) (9/2) (rise 1 3) (8/5)| ≤ 1/1000 at hh
      rw [he,mul_comm] at hh
      exact hh
    · have hh := (reads 1 ω hω).2 1
      have hr := worked_numbers.2.2.2.2.2.1.2.2.2.2.1
      have he := (div_eq_iff (ne_of_gt worked_numbers.2.2.2.2.2.1.1)).mp hr
      change |GivenCompleteHistory.activity (E 1).observed a 3 ω (ports 1)-
        activity (1/10) (9/2) (rise 1 3) 1| ≤ 1/1000 at hh
      rw [he,mul_comm] at hh
      exact hh
  have reversed : (1/2<μ.real {ω | (1/5 : ℝ)≤activity (E 0).observed a 3 ω (ports 1)}) ∧
      ¬(1/2<μ.real {ω | (1/5 : ℝ)≤activity (E 1).observed a 3 ω (ports 1)}) := by
    constructor
    · exact (bits 0 1).mpr (Or.inl rfl)
    · intro h
      have hh := (bits 1 1).mp h
      norm_num at hh
  have distinct : workedWinner ports 0≠workedWinner ports 1 :=
    ports.injective.ne (by decide : (1 : Fin 2) ≠ 0)
  refine ⟨worked_numbers,good,hm,hprob,fun q ω hω ↦
    ⟨first q ω hω,event q ω hω,(reads q ω hω).2⟩,bits,?_,normBill,?_,reversed,?_,?_,distinct⟩
  · intro q
    exact (show 1/2<1-(C q).toCertificate.errorProbability by linarith [failure q]).trans_le
      ((hprob q).trans (measureReal_mono (fun ω hω ↦ first q ω hω)))
  · intro ω hω
    have hχ : 1/2<workedUnit := by
      have hd := Worked.example_decay
      norm_num [workedUnit,rise] at *
      linarith
    have price : 2*(1/1000)/workedUnit<(13/30 : ℝ) := by
      rw [div_lt_iff₀ worked_numbers.2.2.2.2.2.1.1]
      linarith
    linarith [(abs_le.mp (normBill ω hω)).2]
  · intro Meaning meaning he hinv
    exact reversed.2 ((hinv 0 1 he).mp reversed.1)
  · intro utility tieRule hfit
    exact distinct (hfit.1.trans hfit.2.symm)

end
end MindFormal.A666Repairs
