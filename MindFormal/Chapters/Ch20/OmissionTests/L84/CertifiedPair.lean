import MindFormal.Chapters.Ch20.OmissionTests.L84.ExaminationWeakening

set_option linter.style.header false

/-! Joint coefficient, weakening, retention and first-record facts for
the particular admitted pair. This is a chapter support certificate;
the full source-to-public-scope audit is separate from this assembly. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

theorem paired_source_coefficients_event (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15) :
    let S := fun b ↦ (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) b).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ 1-pairedFailure ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0 : ℝ) 3,
          ((S true).globalData ω).e t 0 = 0 ∧
          7/10 ≤ actualLoss ((S true).globalData ω) 0 2 t ∧
          actualForcing ((S true).globalData ω) 0 2 t ≤ 90) ∧
        (∀ t ∈ Icc (0 : ℝ) 3,
          (849/1000 ≤ ((S true).globalData ω).x t 2 ∧
            ((S true).globalData ω).x t 2 ≤ 851/1000) ∧
          (849/1000 ≤ mindTrace (((S true).globalData ω).state t) 2 () ∧
            mindTrace (((S true).globalData ω).state t) 2 () ≤ 851/1000)) ∧
        (∀ t ∈ Icc (0 : ℝ) 3,
          ((S true).globalData ω).pulse t = heldMode (some 2) ∧
          |((S true).globalData ω).W t 2 2| < 5) ∧
        ((S true).globalData ω).W 3 0 2 ≤ continuedEnvelope (20*pairedNoise hν hlam) ∧
        |((S false).globalData ω).W 4 0 2-10000| ≤ 1/50 ∧
        |((S true).globalData ω).W 4 0 2-((S true).globalData ω).W 3 0 2| ≤ 3/100 ∧
        ((S true).globalData ω).W 4 0 2 ≤ continuedEnvelope (20*pairedNoise hν hlam)+3/100 ∧
        continuedEnvelope (20*pairedNoise hν hlam)+3/100 < 1400 ∧
        (∀ b, |((S b).globalData ω).W 4 1 3-4000| ≤ 1/50) ∧
        (∀ b, (∀ i, ((S b).globalData ω).x 4 i ≤ 1/10^10) ∧
          (∀ i, mindTrace (((S b).globalData ω).state 4) i () ≤ 1/100000) ∧
          (∀ t ∈ Icc (0 : ℝ) 5, ∀ i,
            |mindValue (((S b).globalData ω).state t) i 0 ()| ≤ 1/500)) ∧
        (∀ b,
          (∀ t ∈ Icc (4 : ℝ) (4 + queryDuration ν),
            ((S b).globalData ω).target (if b then 0 else 1) t < 19/200) ∧
          (∀ t ∈ Icc (4+10/(ν : ℝ)) (4 + queryDuration ν),
            21/200 < ((S b).globalData ω).target (if b then 1 else 0) t)) ∧
        (∀ b, ∀ t ∈ Icc (0 : ℝ) 5, ∀ i,
          |((S b).globalData ω).reads.scores false (((S b).globalData ω).realPath t) i-
            ((S b).globalData ω).x t i|+4*(20*pairedNoise hν hlam) < 1/200) ∧
        (∀ b, ∃ t ∈ Icc (4 : ℝ) (4 + queryDuration ν),
          ((((S b).globalData ω).native 5 false).search 0).event =
            some (t,if b then 1 else 0)) ∧
        7998 < ((S false).globalData ω).W 4 0 2-((S true).globalData ω).W 4 0 2 := by
  intro S
  obtain ⟨good,hgm,hm,hp⟩ := paired_first_native_event hν hlam G hG hνlarge hLam
  refine ⟨good,hgm,hm,?_⟩
  intro ω hω
  rcases hp ω hω with ⟨hg,hn,hprefix,hprep,hfirst,hs,hc,hgap⟩
  let Z := fun b ↦ (S b).globalData ω
  have hdata (b : Bool) : (Z b).data =
      (exposureInstance hν hlam (pairedNoise hν hlam)).drift := rfl
  have hcoeff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 3) :
      (Z true).e t 0 = 0 ∧
      7/10 ≤ actualLoss (Z true) 0 2 t ∧ actualForcing (Z true) 0 2 t ≤ 90 := by
    have hi := paired_actual_input hν hlam G hG _ _ true ω (hg true) ht.1
    have hz : (Z true).input t 0 = 0 := by rw [hi]; exact (paired_input_labels true t).1
    have hh := examination_D1 hν hlam (pairedNoise hν hlam) ((Z true).input t)
      ((Z true).pulse t) ((Z true).state t) hz (hprefix t ht).2
      ((Z true).realPath t).property (hprefix t ht).1
    have heD : (exposureInstance hν hlam (pairedNoise hν hlam)).drift.drive
        ((Z true).input t 0) ((Z true).pulse t 0) (mindValue ((Z true).state t) 0) = 0 := hh.1
    exact ⟨by simpa only [PhysicalGlobalData.e,PhysicalGlobalData.v,hdata] using heD,
      by simpa only [actualLoss,actualGain,actualPresence,hdata] using hh.2.1,
      by simpa only [actualForcing,actualGain,actualPresence,hdata,heD] using hh.2.2⟩
  have hD2 := continued_D2_bound hν hlam G hG ω (hg true) hprefix
    (fun t ht ↦ hn true t ⟨ht.1,ht.2.trans (by norm_num)⟩ _)
  have hstop := (hprep false).1 0 2
  change |(Z false).W 4 0 2-10000| ≤ 1/50 at hstop
  have hcont4 := (hprep true).1 0 2
  change |(Z true).W 4 0 2-examLink 3| ≤ 1/50 at hcont4
  have hcont3 : |(Z true).W 3 0 2-examLink 3| ≤ 1/1000 := by
    have hd := (norm_le_pi_norm ((Z true).state 3-maskedExamState 3)
      (.inl (0,2))).trans (hprefix 3 (by norm_num)).1
    simpa [PhysicalGlobalData.W,mindRelation,maskedExamState,maskedState] using hd
  have hcont : |(Z true).W 4 0 2-(Z true).W 3 0 2| ≤ 3/100 := by
    have ha := abs_sub ((Z true).W 4 0 2-examLink 3) ((Z true).W 3 0 2-examLink 3)
    rw [sub_sub_sub_cancel_right] at ha
    linarith
  have halt (b : Bool) : |(Z b).W 4 1 3-4000| ≤ 1/50 := by
    have hh := (hprep b).1 1 3
    have hB : pairedBank b 1 3 = 4000 := by
      cases b <;> norm_num [pairedBank,omissionStart,exposureState,
        maskedExamState,maskedState,mindRelation]
    simpa only [hB] using hh
  have hstart (b : Bool) : (Z b).state 0 = omissionStart := by
    rw [physicalGlobal_state_zero]
    rfl
  have hreads (b : Bool) : (Z b).reads =
      (exposureInstance hν hlam (pairedNoise hν hlam)).reads := rfl
  have hinput (b : Bool) (u : ℝ) (hu : 0 ≤ u) : (Z b).input u = pairedInput b u :=
    paired_actual_input hν hlam G hG _ _ b ω (hg b) hu
  have hU5 : 4 + queryDuration ν ≤ 5 := by
    have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν
    have hD : queryDuration ν ≤ 1 := by
      rw [queryDuration,div_le_iff₀ hνR]
      linarith
    linarith
  have hphys (b : Bool) := omission_activity_trace_box hν hlam (pairedNoise hν hlam)
    (Z b) (hdata b) (hstart b) (fun u hu i ↦ (hn b u hu _).trans
      ((paired_noise_small hν hlam).trans (by norm_num)))
  have hquery (b : Bool) (u : ℝ) (hu : u ∈ Icc (4 : ℝ) (4 + queryDuration ν)) :
      (Z b).input u = omissionQuery := by
    rw [hinput b u (by linarith [hu.1])]
    simp [pairedInput,not_lt.mpr hu.1,not_lt.mpr (show (3 : ℝ) ≤ u by linarith [hu.1])]
  have hW (b : Bool) := query_writer_closed hν hlam (pairedNoise hν hlam) (Z b)
    (hdata b) (pairedBank b) (paired_bank_bound b) (hprep b).1 hνlarge
    (paired_noise_small hν hlam)
    (fun u hu ↦ hphys b u ⟨by linarith [hu.1],hu.2.trans hU5⟩)
    (hquery b) (fun u hu j ↦ hn b u ⟨hu.1,hu.2.trans hU5⟩ j)
  have hloads (b : Bool) (u : ℝ) (hu : u ∈ Icc (4 : ℝ) (4 + queryDuration ν)) :=
    actual_query_load_bounds hν hlam (pairedNoise hν hlam) ((Z b).state u) b (hW b u hu)
      (hphys b u ⟨by linarith [hu.1],hu.2.trans hU5⟩).1
      (hphys b u ⟨by linarith [hu.1],hu.2.trans hU5⟩).2 _ ((Z b).pulse_mem u)
  have htarget (b : Bool) := query_target_corridor hν hlam (pairedNoise hν hlam) (Z b)
    (hdata b) b (paired_noise_small hν hlam) (hprep b).2.1 (hquery b) (hloads b)
    (fun u hu k ↦ hn b u ⟨by linarith [hu.1],hu.2.trans hU5⟩ _)
  have htargets (b : Bool) := htarget b
  refine ⟨hcoeff,?_,?_,hD2,hstop,hcont,by linarith [(abs_le.mp hcont).2],
    continued_envelope_small (paired_noise_small hν hlam),halt,
    fun b ↦ (hprep b).2,?_,?_,hfirst,hgap⟩
  · intro t ht
    have hh := examination_box_fields (hprefix t ht).1
    exact ⟨hh.1,hh.2.1⟩
  · intro t ht
    refine ⟨(hprefix t ht).2,?_⟩
    have hd := (norm_le_pi_norm ((Z true).state t-maskedExamState t)
      (.inl (2,2))).trans (hprefix t ht).1
    have hd' : |(Z true).W t 2 2-maskedSelf t| ≤ 1/1000 := by
      simpa [PhysicalGlobalData.W,mindRelation,maskedExamState,maskedState] using hd
    have hm := masked_self_bounds ht.1
    have ha := abs_add_le ((Z true).W t 2 2-maskedSelf t) (maskedSelf t)
    rw [sub_add_cancel,abs_of_nonneg hm.1] at ha
    linarith [hm.2]
  · intro b
    constructor
    · intro t ht
      have hh := (htargets b).1 t ht
      cases b <;> norm_num at hh ⊢ <;> linarith
    · intro t ht
      have hh := (htargets b).2 t ht
      cases b <;> norm_num at hh ⊢ <;> linarith
  · intro b t ht i
    have hh := query_value_read_bill hν hlam (pairedNoise hν hlam) (Z b) (hreads b)
      ((hprep b).2.2.2 t ht) i
    linarith [paired_noise_small hν hlam]

end
end MindFormal.OmissionTests.L84
