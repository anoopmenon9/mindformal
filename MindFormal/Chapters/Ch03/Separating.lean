import MindFormal.Example.SeparatingCertificate
import MindFormal.Run.RationalRun
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
03.7 paragraph 5: the separating family, built from data and carried to the actual run. Two
contents, 0 and 1; ψ = [z]₊, σ = ν = 1, g = 1/20, R = 0, c(r) = r, β = 1/2, writing gain 10⁻³,
value rate 1/10, no primary delivery, O = x for both outputs with bar ω = 1/10, attention
unreachable (Y = x, ι = 1), eight independent innovations; both start at activity and trace 1/20,
every relation and value at zero. The schedule: input (1, 1/3) on [0,1/4), (0, 1/7) on [1/4,5/8)
and (0, 1/3) on [5/8,9/8]. Content 0 crosses the bar and acts first; by 5/8 both reads are below
the bar; at 9/8 content 1's read is above it and above content 0's. The certificate
(`Example/SeparatingCertificate`) encloses the data's own reference over [0,9/8]; the held corridor
carries it to the actual run at error 10⁻⁵ at every noise size, with failure tending to zero as
the noise size does.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory RationalMind
open scoped NNReal

/-- 03.7: the family's corridor error, 10⁻⁵. -/
def separatingError : ℚ := 1/100000

/-- 03.7: the family's decided facts: the held corridor's checks; content 1 below the bar on the
first five pieces (to 5/8); content 0 above it at 1/4; both below it at 5/8; content 1 above the
bar and above content 0 at 9/8; the breaks. -/
theorem separating_facts :
    separatingRational.sensed = Finset.univ ∧ 0 < separatingRational.loadMax ∧
    (∀ p ∈ separatingRational.schedule, ∀ i,
      p.focus i = if (none : Option (Fin 2)) = some i then 1 else 0) ∧
    separatingRational.heldCheck separatingCertificate separatingError none = true ∧
    (∀ k < 5, separatingRational.upperAt separatingCertificate k (.inr (.inl 1)) +
      separatingError < separatingRational.actionBar) ∧
    separatingRational.actionBar <
      separatingRational.endValue separatingCertificate 1 (.inr (.inl 0)) -
        (separatingCertificate.at 1).ρ - separatingError ∧
    (∀ j, separatingRational.endValue separatingCertificate 4 (.inr (.inl j)) +
      (separatingCertificate.at 4).ρ + separatingError < separatingRational.actionBar) ∧
    separatingRational.actionBar <
      separatingRational.endValue separatingCertificate 6 (.inr (.inl 1)) -
        (separatingCertificate.at 6).ρ - separatingError ∧
    separatingRational.endValue separatingCertificate 6 (.inr (.inl 0)) +
        (separatingCertificate.at 6).ρ + separatingError <
      separatingRational.endValue separatingCertificate 6 (.inr (.inl 1)) -
        (separatingCertificate.at 6).ρ - separatingError ∧
    separatingRational.schedule.length = 7 ∧ separatingRational.breaks 2 = 1/4 ∧
    separatingRational.breaks 5 = 5/8 ∧ separatingRational.breaks 7 = 9/8 ∧
    (∀ k < 7, separatingRational.breaks k ≤ 1/4 → k < 5) := by
  decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.7: the family's run as an admitted experiment, from its data at noise size e. -/
def separatingRun {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) : AdmittedExperiment Ω 2 1 (Fin 1) (Fin 1) (Fin 8) :=
  separatingRational.experiment separatingRational_admissible separatingRational_wellPosed
    separating_facts.1 he G hG

/-- 03.7: the size of noise that makes the family's corridor error 10⁻⁵. -/
def separatingNoise : ℝ :=
  separatingRational.heldNoise separatingRational_admissible separatingRational_wellPosed
    separatingCertificate separatingError

theorem separatingNoise_pos : 0 < separatingNoise :=
  separatingRational.heldNoise_pos _ _ _ (by norm_num [separatingError]) separating_facts.2.1

/-- 03.7: with O = x, each output's action score is its activity and its guard the activity minus
the bar. -/
theorem separating_reads {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) (s : PhysicalState 2 1 (Fin 1) (Fin 1)) (j : Fin 2) :
    (separatingRun he G hG).data.toPhysicalBrownianData.reads.guards false s j =
      s.val (.inr (.inl j)) - (separatingRational.actionBar : ℝ) ∧
    (separatingRun he G hG).data.toPhysicalBrownianData.reads.scores false s j =
      s.val (.inr (.inl j)) := by
  constructor
  · change (if separatingRational.outputs j then readMap separatingRational.outputActivity
      separatingRational.outputValue (physicalReadState j s) -
        (separatingRational.actionBar : ℝ) else -1) = _
    simp [separatingRational, readMap, linearRead_apply, physicalReadState, mindActivity]
  · change readMap separatingRational.outputActivity separatingRational.outputValue
      (physicalReadState j s) = _
    simp [separatingRational, readMap, linearRead_apply, physicalReadState, mindActivity]

/-- 03.7 paragraph 5: THE FAMILY'S EVENT AT NOISE SIZE e. On an event of mass at least
1 − min(1, Σ_j 2exp(−(8·separatingNoise/e)²/(2H))), H = 9/8, of the run at noise size e > 0: at
every horizon from 1/4 to 9/8 the first native action search records content 0, at a time by 1/4;
at 5/8 every output's read is below the bar; at 9/8 content 1's read is at or above the bar and
above content 0's. -/
theorem separating_event {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Fin 8))
    (hG : CompletedEquationGround G) :
    let S := (separatingRun he G hG).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (sourceExcursionFailure
        (separatingRational.horizon separatingRational_wellPosed)
        (fun _ : Fin 8 ↦ 8 * separatingNoise / e)) ≤ G.μ.real good ∧
      ∀ z ∈ good,
        (∀ Hn ∈ Icc (1/4 : ℝ) (9/8), ∃ t ≤ (1/4 : ℝ),
          (((S.globalData z).native Hn false).search 0).event = some (t, 0)) ∧
        (∀ j, S.reads.guards false ((S.globalData z).realPath (5/8)) j < 0) ∧
        0 ≤ S.reads.guards false ((S.globalData z).realPath (9/8)) 1 ∧
        S.reads.scores false ((S.globalData z).realPath (9/8)) 0 <
          S.reads.scores false ((S.globalData z).realPath (9/8)) 1 := by
  intro S
  have hD := separatingRational_admissible
  have hW := separatingRational_wellPosed
  have hF := separating_facts
  obtain ⟨hs, hL, hfoc, hh, hB, hA, hH1, hH2, hH2', hlen, hb2, hb5, hb7, hk⟩ := hF
  have hHe : (separatingRational.horizon hW : ℝ) = 9/8 := by
    change ((separatingRational.breaks separatingRational.schedule.length : ℚ) : ℝ) = _
    rw [hlen, hb7]; norm_num
  obtain ⟨good, hmeas, hmass, hgood⟩ := separatingRational.noise_event hD hW hs
    separatingCertificate_check (E := separatingError) (by norm_num [separatingError])
    (by norm_num [separatingError]) hL none hfoc hh he G hG
  refine ⟨good, hmeas, hmass, fun z hz ↦ ?_⟩
  obtain ⟨-, ht⟩ := hgood z hz
  have hIcc {t : ℝ} (h : t ∈ Icc (0 : ℝ) (9/8)) :
      t ∈ Icc 0 (separatingRational.horizon hW : ℝ) := by rw [hHe]; exact h
  have hm : 0 < separatingRational.schedule.length := by rw [hlen]; norm_num
  have hread (t : ℝ) (j : Fin 2) := separating_reads he G hG ((S.globalData z).realPath t) j
  have hend (k : ℕ) (hk7 : k < 7) (tk : ℝ)
      (htk : ((separatingRational.breaks (k + 1) : ℚ) : ℝ) = tk)
      (htk' : tk ∈ Icc (0 : ℝ) (9/8)) (j : Fin 2) :
      |(S.globalData z).state tk (.inr (.inl j)) -
        separatingRational.endValue separatingCertificate k (.inr (.inl j))| ≤
        (separatingCertificate.at k).ρ + separatingError := by
    have h := (separatingRational.near_reference_coordinates hD hW separatingCertificate_check
      (by rw [hlen]; exact hk7) ((S.globalData z).state tk) (ht tk (hIcc htk')).1).2 htk.symm
      (.inr (.inl j))
    exact h
  have hfollow : ∀ t ∈ Icc (0 : ℝ) (1/4),
      S.reads.guards false ((S.globalData z).realPath t) 1 < 0 := by
    intro t htt
    have htt' : t ∈ Icc (0 : ℝ) (9/8) := ⟨htt.1, htt.2.trans (by norm_num)⟩
    obtain ⟨k, hk7, hkt⟩ := separatingRational.exists_piece (t := t) (hIcc htt') hm
    have hk5 : k < 5 := by
      refine hk k (by rw [← hlen]; exact hk7) ?_
      have : ((separatingRational.breaks k : ℚ) : ℝ) ≤ ((1/4 : ℚ) : ℝ) := by
        push_cast; exact hkt.1.trans htt.2
      exact Rat.cast_le.mp this
    have hc := ((separatingRational.near_reference_coordinates hD hW separatingCertificate_check
      hk7 ((S.globalData z).state t) (ht t (hIcc htt')).1).1 hkt (.inr (.inl 1))).2
    have hu : ((separatingRational.upperAt separatingCertificate k (.inr (.inl 1)) +
        separatingError : ℚ) : ℝ) < separatingRational.actionBar := by exact_mod_cast hB k hk5
    push_cast at hu
    rw [(hread t 1).1]
    change (S.globalData z).state t (.inr (.inl 1)) - _ < 0
    linarith
  refine ⟨fun Hn hHn ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · have h0 := hend 1 (by norm_num) (1/4) (by rw [hb2]; norm_num) ⟨by norm_num, by norm_num⟩ 0
    have ha : ((separatingRational.actionBar : ℚ) : ℝ) < ((separatingRational.endValue
        separatingCertificate 1 (.inr (.inl 0)) - (separatingCertificate.at 1).ρ -
        separatingError : ℚ) : ℝ) := by exact_mod_cast hA
    push_cast at ha
    have hhead : 0 ≤ S.reads.guards false ((S.globalData z).realPath (1/4)) 0 := by
      rw [(hread _ 0).1]
      change 0 ≤ (S.globalData z).state (1/4) (.inr (.inl 0)) - _
      linarith [(abs_le.mp h0).1]
    let Y := (S.globalData z).native Hn false
    have hrel : Y.release 0 = 0 := Y.initial_release
    obtain ⟨t, j, he', hts⟩ := native_qualified_by (Y.search 0)
      (by rw [hrel]; exact ⟨by norm_num, hHn.1⟩) 0 hhead
    have ha' := (Y.search 0).attained t j he'
    rw [hrel] at ha'
    have hj : j = 0 := by
      by_contra hne
      have h1 : j = 1 := by omega
      subst h1
      exact (not_lt_of_ge ha'.2.2) (hfollow t ⟨ha'.1, hts⟩)
    subst hj
    exact ⟨t, hts, he'⟩
  · have h0 := hend 4 (by norm_num) (5/8) (by rw [hb5]; norm_num) ⟨by norm_num, by norm_num⟩ j
    have hb : ((separatingRational.endValue separatingCertificate 4 (.inr (.inl j)) +
        (separatingCertificate.at 4).ρ + separatingError : ℚ) : ℝ) <
        separatingRational.actionBar := by exact_mod_cast hH1 j
    push_cast at hb
    rw [(hread _ j).1]
    change (S.globalData z).state (5/8) (.inr (.inl j)) - _ < 0
    linarith [(abs_le.mp h0).2]
  · have h1 := hend 6 (by norm_num) (9/8) (by rw [hb7]; norm_num) ⟨by norm_num, le_rfl⟩ 1
    have hb : ((separatingRational.actionBar : ℚ) : ℝ) < ((separatingRational.endValue
        separatingCertificate 6 (.inr (.inl 1)) - (separatingCertificate.at 6).ρ -
        separatingError : ℚ) : ℝ) := by exact_mod_cast hH2
    push_cast at hb
    rw [(hread _ 1).1]
    change 0 ≤ (S.globalData z).state (9/8) (.inr (.inl 1)) - _
    linarith [(abs_le.mp h1).1]
  · have h0 := hend 6 (by norm_num) (9/8) (by rw [hb7]; norm_num) ⟨by norm_num, le_rfl⟩ 0
    have h1 := hend 6 (by norm_num) (9/8) (by rw [hb7]; norm_num) ⟨by norm_num, le_rfl⟩ 1
    have hb : ((separatingRational.endValue separatingCertificate 6 (.inr (.inl 0)) +
        (separatingCertificate.at 6).ρ + separatingError : ℚ) : ℝ) <
        ((separatingRational.endValue separatingCertificate 6 (.inr (.inl 1)) -
        (separatingCertificate.at 6).ρ - separatingError : ℚ) : ℝ) := by exact_mod_cast hH2'
    push_cast at hb
    rw [(hread _ 0).2, (hread _ 1).2]
    change (S.globalData z).state (9/8) (.inr (.inl 0)) <
      (S.globalData z).state (9/8) (.inr (.inl 1))
    linarith [(abs_le.mp h0).2, (abs_le.mp h1).1]

end
end MindFormal
