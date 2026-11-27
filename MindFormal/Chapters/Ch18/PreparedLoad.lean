import MindFormal.Chapters.Ch18.PreparedLoadRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.PreparedLoad
noncomputable section
open Set MeasureTheory ReadWitness
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

/-- RM1.18/RM1.22 on the original moving run: every read at a given load
uses one coefficient event. Its computed bill is at most one millionth.
The fixed unit, frequency annotation and native act convention are declared
before the runs; no path enclosure or event law is a hypothesis. -/
theorem read_event (a : Fin 5) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (ownBox G hG a).errorProbability ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ i : Fin 2, (1/5 : ℝ) ≤
          ((trial G hG a).supportHistory ω).x 3 (Fin.castLE (by omega) i) ↔
          if i = 0 then a.val < 4 else a.val < 2) ∧
        (∃ s ∈ Icc (0 : ℝ) 3, ∃ j,
          (trial G hG a).supportRecord 10 true 0 ω = (s,Sum.inl j)) ∧
        (∀ t ∈ Icc (0 : ℝ) 3, ∀ c,
          0 < ((trial G hG a).supportHistory ω).reward t c) ∧
        (a.val < 4 → ∃ t ∈ Icc (0 : ℝ) 3,
          (trial G hG a).supportRecord 3 false 0 ω = (t,Sum.inl (winner a))) ∧
        (a = 4 → (trial G hG a).supportRecord 3 false 0 ω = emptyActionSlot (Fin 4)) ∧
        (a = 0 →
          (∀ i : Fin 2, |((trial G hG a).supportHistory ω).x 3 (Fin.castLE (by omega) i) /
            unit - (frequency i : ℝ)| ≤ tolerance) ∧
          |(((trial G hG a).supportHistory ω).x 3 0 +
            ((trial G hG a).supportHistory ω).x 3 1)/unit - 1| ≤ tolerance) ∧
        (a = 1 →
          tolerance < |((trial G hG a).supportHistory ω).x 3 0 / unit - (frequency 0 : ℝ)| ∧
          tolerance < |(((trial G hG a).supportHistory ω).x 3 0 +
            ((trial G hG a).supportHistory ω).x 3 1)/unit - 1|) := by
  obtain ⟨good,hm,hp,he⟩ := coefficient_event G hG a
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  have hx := fun t ht i ↦ ((he ω hω).2 t ht i).1
  have hs := fun t ht i ↦ ((he ω hω).2 t ht i).2
  have hmoving := moving_reads G hG a (he ω hω).1 hx
  refine ⟨fun i ↦ awareness_of_enclosure G hG a i (hx 3 (by norm_num) _),
    hmoving.1,hmoving.2,fun ha ↦ first_act_of_enclosure G hG a ha hs,?_,?_,?_⟩
  · intro ha
    subst a
    exact no_act_of_enclosure G hG hs
  · intro ha
    subst a
    exact calibrated_of_enclosure G hG _ (hx 3 (by norm_num))
  · intro ha
    subst a
    exact uncalibrated_of_enclosure G hG _ (hx 3 (by norm_num))

/-- Exact majority awareness bits at all five pools; their signs follow
from the common event, whose actual failure is strictly below one half. -/
theorem majority_awareness (a : Fin 5) (i : Fin 2) :
    (1/2 < G.μ.real {ω | (1/5 : ℝ) ≤
      ((trial G hG a).supportHistory ω).x 3 (Fin.castLE (by omega) i)}) ↔
      if i = 0 then a.val < 4 else a.val < 2 := by
  obtain ⟨good,hm,hp,he⟩ := read_event G hG a
  exact FourReads.majority_of_agreement (E := trial G hG a) _ hm hp
    (fun ω hω ↦ (he ω hω).1 i) (by linarith [failure G hG a])

/-- The first-act label is a majority read of the native record,
including all competitors and retaining missing acts in its distribution. -/
theorem first_majority (a : Fin 5) (ha : a.val < 4) :
    1/2 < G.μ.real {ω | FourReads.firstMark
      (fun k ↦ (trial G hG a).supportRecord 3 false k ω) = some (winner a)} := by
  obtain ⟨good,_,hp,he⟩ := read_event G hG a
  apply FourReads.event_majority (E := trial G hG a) hp _ (by linarith [failure G hG a])
  intro ω hω
  obtain ⟨t,_,ht⟩ := (he ω hω).2.2.2.1 ha
  simp only [FourReads.firstMark,ht,Sum.elim_inl]

/-- The same fixed frequency read passes at pool three and fails at the
next pool, both with probability strictly above one half. Failure includes
both the first frequency and the total; no exact equality is inferred. -/
theorem calibration_change :
    (1/2 < G.μ.real {ω |
      (∀ i : Fin 2, |((trial G hG 0).supportHistory ω).x 3 (Fin.castLE (by omega) i) /
        unit - (frequency i : ℝ)| ≤ tolerance) ∧
      |(((trial G hG 0).supportHistory ω).x 3 0 +
        ((trial G hG 0).supportHistory ω).x 3 1)/unit - 1| ≤ tolerance}) ∧
    (1/2 < G.μ.real {ω |
      tolerance < |((trial G hG 1).supportHistory ω).x 3 0 / unit - (frequency 0 : ℝ)| ∧
      tolerance < |(((trial G hG 1).supportHistory ω).x 3 0 +
        ((trial G hG 1).supportHistory ω).x 3 1)/unit - 1|}) := by
  constructor
  · obtain ⟨good,_,hp,he⟩ := read_event G hG 0
    exact FourReads.event_majority (E := trial G hG 0) hp
      (fun ω hω ↦ (he ω hω).2.2.2.2.2.1 rfl) (by linarith [failure G hG 0])
  · obtain ⟨good,_,hp,he⟩ := read_event G hG 1
    exact FourReads.event_majority (E := trial G hG 1) hp
      (fun ω hω ↦ (he ω hω).2.2.2.2.2.2 rfl) (by linarith [failure G hG 1])

/-- The two semantic changes and the act reversal occur in the three
successive intervals after calibration's interval. The valid/false annotation
is fixed: port 2 is valid and port 1 is false. -/
theorem remaining_changes :
    annotation 1 = true ∧ annotation 0 = false ∧
    (1/2 < G.μ.real {ω | (1/5 : ℝ) ≤ ((trial G hG 1).supportHistory ω).x 3 1}) ∧
    (¬ 1/2 < G.μ.real {ω | (1/5 : ℝ) ≤ ((trial G hG 2).supportHistory ω).x 3 1}) ∧
    (1/2 < G.μ.real {ω | FourReads.firstMark
      (fun k ↦ (trial G hG 2).supportRecord 3 false k ω) = some 1}) ∧
    (1/2 < G.μ.real {ω | FourReads.firstMark
      (fun k ↦ (trial G hG 3).supportRecord 3 false k ω) = some 0}) ∧
    (1/2 < G.μ.real {ω | (1/5 : ℝ) ≤ ((trial G hG 3).supportHistory ω).x 3 0}) ∧
    (¬ 1/2 < G.μ.real {ω | (1/5 : ℝ) ≤ ((trial G hG 4).supportHistory ω).x 3 0}) := by
  refine ⟨by decide,by decide,?_,?_,?_,?_,?_,?_⟩
  · simpa using (majority_awareness G hG 1 1).mpr (by decide)
  · simpa using (majority_awareness G hG 2 1).not.mpr (by decide)
  · simpa only [winner,show (2 : Fin 5).val < 3 by decide,ite_true] using
      first_majority G hG 2 (by decide)
  · simpa only [winner,show ¬ (3 : Fin 5).val < 3 by decide,ite_false] using
      first_majority G hG 3 (by decide)
  · simpa using (majority_awareness G hG 3 0).mpr (by decide)
  · simpa using (majority_awareness G hG 4 0).not.mpr (by decide)

/-- Four different consecutive intervals, in order: calibration,
valid-conclusion loss, act reversal, false-conclusion removal. -/
theorem distinct_intervals :
    StrictMono pools ∧
    Function.Injective (fun k : Fin 4 ↦ (pools k.castSucc,pools k.succ)) := by
  exact ⟨pools_ordered,by decide +kernel⟩

end
end MindFormal.PreparedLoad
