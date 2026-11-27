import MindFormal.Chapters.Ch20.OmissionTests.L84.NativeQuery

set_option linter.style.header false

/-! The two first native outputs on one paid preparation event. Both
original Brownian programs, full writers, native focus and value reads
are retained. The event is taken once; no independence is assumed. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

theorem paired_first_native_event (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15) :
    let S := fun b ↦ (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) b).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ 1-pairedFailure ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ b, (S b).Good ω) ∧
        (∀ b, ∀ t ∈ Icc (0 : ℝ) 5, ∀ j,
          |((S b).globalData ω).driver t.toNNReal j| ≤ 20*pairedNoise hν hlam) ∧
        (∀ t ∈ Icc (0 : ℝ) 3,
          ‖((S true).globalData ω).state t-maskedExamState t‖ ≤ 1/1000 ∧
          ((S true).globalData ω).pulse t = heldMode (some 2)) ∧
        (∀ b, (∀ i j, |((S b).globalData ω).W 4 i j-pairedBank b i j| ≤ 1 / 50) ∧
          (∀ i, ((S b).globalData ω).x 4 i ≤ 1 / 10 ^ 10) ∧
          (∀ i, mindTrace (((S b).globalData ω).state 4) i () ≤ 1 / 100000) ∧
          (∀ t ∈ Icc (0 : ℝ) 5, ∀ i,
            |mindValue (((S b).globalData ω).state t) i 0 ()| ≤ 1 / 500)) ∧
        (∀ b, ∃ t ∈ Icc (4 : ℝ) (4 + queryDuration ν),
          ((((S b).globalData ω).native 5 false).search 0).event =
            some (t,if b then 1 else 0)) ∧
        9999 < ((S false).globalData ω).W 4 0 2 ∧
        ((S true).globalData ω).W 4 0 2 < 2001 ∧
        7998 < ((S false).globalData ω).W 4 0 2-((S true).globalData ω).W 4 0 2 := by
  intro S
  obtain ⟨good,hgm,hm,hp⟩ := paired_preparation_event hν hlam G hG hνlarge hLam
  refine ⟨good,hgm,hm,?_⟩
  intro ω hω
  rcases hp ω hω with ⟨hg,hn,hprefix,hprep,hs,hc,hgap⟩
  let Z := fun b ↦ (S b).globalData ω
  have hdata (b : Bool) : (Z b).data =
      (exposureInstance hν hlam (pairedNoise hν hlam)).drift := rfl
  have hreads (b : Bool) : (Z b).reads =
      (exposureInstance hν hlam (pairedNoise hν hlam)).reads := rfl
  have hstart (b : Bool) : (Z b).state 0 = omissionStart := by
    rw [physicalGlobal_state_zero]
    rfl
  have hinput (b : Bool) (u : ℝ) (hu : 0 ≤ u) : (Z b).input u = pairedInput b u :=
    paired_actual_input hν hlam G hG _ _ b ω (hg b) hu
  have hB3 (b : Bool) (i j : Fin 6) :
      |mindRelation ((Z b).state 3) i j-pairedBank b i j| ≤ 1 / 100 := by
    cases b
    · exact (stopped_paired_prefix hν hlam (pairedNoise hν hlam) (Z false)
        (hdata false) (hstart false) hνlarge hLam (paired_noise_small hν hlam)
        (fun u hu ↦ hinput false u hu.1)
        (fun u hu j ↦ hn false u ⟨hu.1,hu.2.trans (by norm_num)⟩ j)).1 i j
    · have hc := (hprefix 3 (by norm_num)).1
      have hd := (norm_le_pi_norm ((Z true).state 3-maskedExamState 3) (.inl (i,j))).trans hc
      change |mindRelation ((Z true).state 3) i j-pairedBank true i j| ≤ 1/1000 at hd
      exact hd.trans (by norm_num)
  have hpre (b : Bool) : ∀ t ∈ Icc (0 : ℝ) 3, ∀ i : Fin 6,
      i.val < 2 → (Z b).x t i ≤ 1 / 1000 := by
    cases b
    · exact stopped_early_outputs hν hlam (pairedNoise hν hlam) (Z false)
        (hdata false) (hstart false) hνlarge hLam (paired_noise_small hν hlam)
        (fun u hu ↦ hinput false u hu.1)
        (fun u hu j ↦ hn false u ⟨hu.1,hu.2.trans (by norm_num)⟩ j)
    · intro t ht i hi
      have hi2 : i ≠ 2 := by intro he; subst i; norm_num at hi
      have hd := (norm_le_pi_norm ((Z true).state t-maskedExamState t)
        (.inr (.inl i))).trans (hprefix t ht).1
      change |(Z true).x t i-mindActivity (maskedExamState t) i| ≤ 1/1000 at hd
      have hz : mindActivity (maskedExamState t) i = 0 := by
        simp [maskedExamState,maskedState,mindActivity,hi2]
      rw [hz,sub_zero] at hd
      exact (le_abs_self _).trans hd
  have hearly (b : Bool) := common_early_outputs hν hlam (pairedNoise hν hlam) (Z b)
    (hdata b) (hstart b) (pairedBank b) (paired_bank_bound b)
    (paired_bank_instruction_column b) (hB3 b) b (paired_noise_small hν hlam) hνlarge hLam
    (fun u hu ↦ hinput b u hu.1)
    (fun u hu j ↦ hn b u ⟨hu.1,hu.2.trans (by norm_num)⟩ j) (hpre b)
  have hphys (b : Bool) := omission_activity_trace_box hν hlam (pairedNoise hν hlam)
    (Z b) (hdata b) (hstart b) (fun u hu i ↦ (hn b u hu _).trans
      ((paired_noise_small hν hlam).trans (by norm_num)))
  have hU5 : 4 + queryDuration ν ≤ 5 := by
    have hνR : 0 < (ν : ℝ) := by exact_mod_cast hν
    have hD : queryDuration ν ≤ 1 := by
      rw [queryDuration,div_le_iff₀ hνR]
      linarith
    linarith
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
  refine ⟨hg,hn,hprefix,hprep,fun b ↦ ?_,hs,hc,hgap⟩
  exact query_first_native hν hlam (pairedNoise hν hlam) (Z b) (hdata b) (hreads b)
    b hνlarge (paired_noise_small hν hlam) (hprep b).2.1 (hquery b) (hloads b)
    (fun u hu k ↦ hn b u ⟨hu.1,hu.2.trans hU5⟩ _) (hearly b) (hprep b).2.2.2

end
end MindFormal.OmissionTests.L84
