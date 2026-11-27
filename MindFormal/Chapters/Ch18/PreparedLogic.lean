import MindFormal.Chapters.Ch18.PreparedLogicData
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.PreparedLogic
noncomputable section
open Set MeasureTheory ReadWitness
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

/-- The six protocols use the same admitted mind. -/
theorem same_mind (w v : List (Fin 4)) : (trial G hG w).mind = (trial G hG v).mind := rfl

/-- Within the declared horizon the computed comparison is the zero-start exponential
response to the declared loads. -/
theorem reference (b : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 10) (i : Fin 4) :
    (comparison G hG b).reference i t =
      (1 - Real.exp (-t)) * (targetQ 1 (1/1000000) (load (word b)) i : ℝ) := by
  rw [target_cast]
  exact ReadWitness.reference_eq admitted G hG _ _ _ _ _ _ _ _ ht i

/-- The early-cell error has decayed by the read. Every pool contributor
remains in both rational target-error terms. -/
theorem read_error (b : Fin 6) (i : Fin 4) :
    (comparison G hG b).refinedError (fun k j ↦ (refined (word b) k j : ℝ)) i 10 ≤
      (errorQ 1 (load (word b)) (refined (word b) 0) i : ℝ)/20 +
      (errorQ 1 (load (word b)) (refined (word b) 1) i : ℝ) + 2/1000000000 := by
  rw [comparison,ReadWitness.refinedError_eq,← error_cast,← error_cast]
  have hc := margins_checked b i
  have he₀ : (0 : ℝ) ≤ (errorQ 1 (load (word b)) (refined (word b) 0) i : ℝ) :=
    by exact_mod_cast hc.2.1
  have he₁ : (0 : ℝ) ≤ (errorQ 1 (load (word b)) (refined (word b) 1) i : ℝ) :=
    by exact_mod_cast hc.2.2.1
  have hdec := LoadRegions.example_decay.2
  have h9 := Real.exp_le_exp.mpr (show (-9 : ℝ) ≤ -3 by norm_num)
  have h10 := Real.exp_pos (-10)
  have hw := weights (t := 10) (by norm_num)
  have h0 : comparisonWeight 1 10 0 1 ≤ 1/20 := by
    norm_num [comparisonWeight]
    linarith
  have h1 : comparisonWeight 1 10 1 10 ≤ 1 := by linarith [hw.1,hw.2.2]
  nlinarith [mul_le_mul_of_nonneg_right h0 he₀,mul_le_mul_of_nonneg_right h1 he₁]

/-- A numerical enclosure at the read resolves exactly group closure.
The activity argument is arbitrary; the native event supplies its enclosure. -/
theorem verdict_of_enclosure (b : Fin 6) (i : Fin 4) {x : ℝ}
    (hx : |x - (comparison G hG b).reference i 10| ≤
      (comparison G hG b).refinedError (fun k j ↦ (refined (word b) k j : ℝ)) i 10) :
    ((1/100000 : ℝ) ≤ x ↔ Logic.groupRelation partition (word b) i) := by
  rw [← covered_iff]
  have ha := abs_le.mp hx
  have he := read_error G hG b i
  rw [reference G hG b (by norm_num)] at ha
  have hc := margins_checked b i
  have hT : (0 : ℝ) ≤ (targetQ 1 (1/1000000) (load (word b)) i : ℝ) :=
    by exact_mod_cast hc.1
  have hp := Real.exp_pos (-10)
  have hdec : Real.exp (-10) ≤ 1/20 :=
    (Real.exp_le_exp.mpr (show (-10 : ℝ) ≤ -3 by norm_num)).trans
      (by linarith [LoadRegions.example_decay.2])
  cases hh : covered (word b) i
  · have hq := hc.2.2.2
    simp only [hh,Bool.false_eq_true,ite_false] at hq
    have hq' : ((targetQ 1 (1/1000000) (load (word b)) i +
        (errorQ 1 (load (word b)) (refined (word b) 0) i/20 +
          errorQ 1 (load (word b)) (refined (word b) 1) i + 2/1000000000) : ℚ) : ℝ) <
        ((1/100000 : ℚ) : ℝ) := Rat.cast_lt.mpr hq
    push_cast at hq'
    simp only [Bool.false_eq_true,iff_false,not_le]
    nlinarith [ha.2]
  · have hq := hc.2.2.2
    simp only [hh,ite_true] at hq
    have hq' : ((1/100000 : ℚ) : ℝ) <
        (((19/20)*targetQ 1 (1/1000000) (load (word b)) i -
        (errorQ 1 (load (word b)) (refined (word b) 0) i/20 +
          errorQ 1 (load (word b)) (refined (word b) 1) i + 2/1000000000) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hq
    push_cast at hq'
    simp only [iff_true]
    nlinarith [ha.1]

/-- Both reads on one event, with the explicitly summed failure bill.
On every nonempty presentation attention fires, the initial native act
fires, and both primary reward coordinates are positive throughout the read.
The unit and atoms are fixed before any draw. -/
theorem read_event (b : Fin 6) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 2*(ownBox G hG b).errorProbability ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ i, (1/100000 : ℝ) ≤ ((trial G hG (word b)).supportHistory ω).x 10 i ↔
          Logic.groupRelation partition (word b) i) ∧
        (∑ i ∈ atoms, ((trial G hG (word b)).supportHistory ω).x 10 i) <
          1 - (1/1000000 : ℝ)/2 ∧
        ((word b ≠ []) →
          (∃ s ∈ Icc (0 : ℝ) 10, ∃ j,
            (trial G hG (word b)).supportRecord 10 true 0 ω = (s,Sum.inl j)) ∧
          (trial G hG (word b)).supportRecord 10 false 0 ω = (0,Sum.inl 0) ∧
          ∀ t ∈ Icc (0 : ℝ) 10, ∀ c,
            0 < ((trial G hG (word b)).supportHistory ω).reward t c) := by
  have : IsProbabilityMeasure G.μ := G.probability
  obtain ⟨A,hmA,hpA,heA⟩ := ReadWitness.refined_event admitted G hG _ _ _
    (writers_checked b) _ _ (load_nonneg (word b)) (coarse_checked b)
    (lo (word b)) (hi (word b)) (refined (word b)) (ranges_checked b) (refinement_checked b)
  obtain ⟨D,hmD,hpD,heD,_⟩ := FourReads.normalization_deficit (trial G hG (word b))
    (ownBox G hG b) (by norm_num [trial,experiment])
    (zero_start admitted G hG _ _) (by norm_num [ownBox,box,trial,experiment,mind,
      RationalMind.toInstance,data,EquationInstance.drift,Fin.sum_univ_succ])
  have hm : MeasurableSet (A ∩ D) := hmA.inter hmD
  have hp : 1 - 2*(ownBox G hG b).errorProbability ≤ G.μ.real (A ∩ D) := by
    have hA := probReal_add_probReal_compl (μ := G.μ) hmA
    have hD := probReal_add_probReal_compl (μ := G.μ) hmD
    have hAD := probReal_add_probReal_compl (μ := G.μ) hm
    rw [compl_inter] at hAD
    have hu := measureReal_union_le (μ := G.μ) Aᶜ Dᶜ
    change 1 - (ownBox G hG b).errorProbability ≤ G.μ.real A at hpA
    change 1 - (ownBox G hG b).errorProbability ≤ G.μ.real D at hpD
    linarith
  refine ⟨A ∩ D,hm,hp,fun ω hω ↦ ?_⟩
  have hv (i : Fin 4) := verdict_of_enclosure G hG b i
    ((heA ω hω.1).2 10 (by norm_num) i).1
  refine ⟨hv,?_,fun hw ↦ ?_⟩
  · have hd := heD ω hω.2 atoms
    convert hd using 1 <;> norm_num [trial,experiment,mind,RationalMind.toInstance,data,
      EquationInstance.drift]
  · obtain ⟨j,hj⟩ : ∃ j, j ∈ word b := List.exists_mem_of_ne_nil (word b) hw
    have haware := (hv j).mpr ⟨j,hj,rfl⟩
    refine ⟨attention_by admitted G hG _ _ (by norm_num) j (by norm_num; exact haware),
      initial_act G hG _ _ admitted ω,?_⟩
    intro t ht c
    have hu := (ownBox G hG b).input_mem (heA ω hω.1).1 (mem_univ ω) ht
    exact primary_positive admitted _ (input_nonneg (word b)) _ (fun i ↦ (hu i).1) j
      (by simp [input,hj]) c

/-- UO1.7, exact on the declared six-word battery and every description,
for the one admitted mind on its own noise. The bill is strictly below half. -/
theorem majority_exact (w : List (Fin 4)) (hw : w ∈ battery) (i : Fin 4) :
    Logic.Majority (Logic.verdictProbability (trial G hG) (deadline G hG) (1/100000)) w i ↔
      Logic.groupRelation partition w i := by
  have : IsProbabilityMeasure G.μ := G.probability
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨good,hm,hp,he⟩ := read_event G hG b
  have hf : 2*(ownBox G hG b).errorProbability < 1/2 := by
    have h := failure_le admitted G hG _ (input_nonneg (word b)) (by norm_num) (writers_checked b)
    change (ownBox G hG b).errorProbability ≤ 1/1000000 at h
    linarith
  change 1/2 < G.μ.real {ω | (1/100000 : ℝ) ≤
    ((trial G hG (word b)).supportHistory ω).x 10 i} ↔ _
  exact FourReads.majority_of_agreement (E := trial G hG (word b)) i hm hp
    (fun ω hω ↦ (he ω hω).1 i) hf

/-- Unit-one normalization fails by more than g/2 on each common event;
the chance of exact normalization is at most its bill, strictly below half. -/
theorem normalization_fails (b : Fin 6) :
    G.μ.real {ω | (∑ i ∈ atoms, ((trial G hG (word b)).supportHistory ω).x 10 i) = unit} ≤
      (ownBox G hG b).errorProbability ∧
    (ownBox G hG b).errorProbability < 1/2 := by
  obtain ⟨_,_,_,_,hp⟩ := FourReads.normalization_deficit (trial G hG (word b))
    (ownBox G hG b) (by norm_num [trial,experiment])
    (zero_start admitted G hG _ _) (by norm_num [ownBox,box,trial,experiment,mind,
      RationalMind.toInstance,data,EquationInstance.drift,Fin.sum_univ_succ])
  have hf := failure_le admitted G hG _ (input_nonneg (word b)) (by norm_num) (writers_checked b)
  change (ownBox G hG b).errorProbability ≤ 1/1000000 at hf
  exact ⟨hp atoms,by linarith⟩

end
end MindFormal.PreparedLogic
