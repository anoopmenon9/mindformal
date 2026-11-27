import MindFormal.Example.A617Settling.LearningSamples
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! The measurable component event implies actual native gain and IV/V recurrence. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem physicalRead_evolution (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) (p : NativeSample A) :
    physicalRead ε hε G complete a t p =
      (residualEvolution ε hε G complete p.1 p.2 a).path t :=
  (residual_path_eq ε hε G complete p.1 p.2 a t t le_rfl).symm

theorem physicalRead_evolution_val (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) (p : NativeSample A) :
    (physicalRead ε hε G complete a t p).val =
      (residualEvolution ε hε G complete p.1 p.2 a).state t := by
  rw [physicalRead_evolution]
  simp only [Evolution.state, Evolution.realPath, ContinuousMap.coe_mk, Real.toNNReal_coe]

theorem physicalRead_zero (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (p : NativeSample A) : physicalRead ε hε G complete a 0 p = (p.1.1 a).1 := by
  apply Subtype.ext
  rw [physicalRead_evolution_val]
  exact (residualEvolution ε hε G complete p.1 p.2 a).state_zero

def sampleGain (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) (p : NativeSample A) : ℝ :=
  gainAt ε (residualInput ε hε G complete p.1 p.2 a t)
    (physicalRead ε hε G complete a t p).val

theorem sampleInput_bits (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (a : A) (t : ℝ≥0) (p : NativeSample A) :
    ∃ bits : A → Bool, residualInput ε hε G complete p.1 p.2 a t =
      fun _ ↦ A595Continuing.received bits a := by
  suffices hh : ∃ bits : A → Bool, residualInput ε hε G complete p.1 p.2 a t 0 =
      A595Continuing.received bits a by
    obtain ⟨bits,hbits⟩ := hh
    refine ⟨bits, funext fun i ↦ ?_⟩
    simpa only [show i = 0 from Subsingleton.elim _ _] using hbits
  unfold residualInput
  rw [ResidualGroupData.input, physical_group_input, max_eq_left t.coe_nonneg]
  exact ⟨_, rfl⟩

theorem LearningSample.gain_varies (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    {p : NativeSample A} (hp : LearningSample ε hε G complete p) (a : A)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
      sampleGain ε hε G complete a t p ≠ sampleGain ε hε G complete a 0 p := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
  obtain ⟨q, hq0, hqn, hqf⟩ := hp.2.1 a n
  obtain ⟨u, hu⟩ := sampleInput_bits ε hε G complete a (q : ℝ).toNNReal p
  obtain ⟨v, hv⟩ := sampleInput_bits ε hε G complete a 0 p
  refine ⟨(q : ℝ).toNNReal, Real.toNNReal_pos.mpr hq0,
    (Real.toNNReal_lt_iff_lt_coe hq0.le).mpr (hqn.trans hn), ?_⟩
  have hh := hp.1 a q u v hq0 hqf
  unfold sampleGain
  rw [hu, hv, physicalRead_zero]
  exact hh

theorem sample_high_activity_qualified (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (p : NativeSample A) (a : A) (c : Bool) (t : ℝ)
    (hx : 4 < activity ((residualEvolution ε hε G complete p.1 p.2 a).state t)) :
    0 ≤ (A595Continuing.groupProgram .settling ε hε G complete 0).guard (a,c)
      ((residualEvolution ε hε G complete p.1 p.2 a).realPath t) 0 := by
  let R := residualEvolution ε hε G complete p.1 p.2 a
  have h1 := Real.neg_one_lt_tanh (value (R.state t) 0)
  have h2 := Real.neg_one_lt_tanh (value (R.state t) 1)
  have h3 := Real.tanh_lt_one (value (R.state t) 1)
  cases c
  · change 0 ≤ activity (R.state t)+(Real.tanh (value (R.state t) 0)-
      Real.tanh (value (R.state t) 1))/10-3
    linarith only [hx,h1,h3]
  · change 0 ≤ min (activity (R.state t)-0) (activity (R.state t)+
      (Real.tanh (value (R.state t) 0)+Real.tanh (value (R.state t) 1))/10-1)
    exact le_min (by linarith only [hx]) (by linarith only [hx,h1,h2])

theorem LearningSample.recurrence (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    {p : NativeSample A} (hp : LearningSample ε hε G complete p)
    (a : A) (c : Bool) (deadline : ℝ) :
    ∃ (H : ℝ≥0) (j : ℕ) (t : ℝ) (i : Fin 1), deadline ≤ t ∧
      (((residualSegment ε hε G complete H p.1 p.2).observe
        (residualSegment ε hε G complete H p.1 p.2).path (a,c)).search j).event = some (t,i) := by
  let d : ℝ := max (max deadline 0) ((p.1.1 a).2.2 c : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_ge (d+2)
  obtain ⟨n, hn, hx⟩ := hp.2.2 a N
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  let H : ℝ≥0 := blockStart n+4
  let D := residualSegment ε hε G complete H p.1 p.2
  let S := D.observe D.path (a,c)
  have hpause : (A595Continuing.groupProgram .settling ε hε G complete H).pause (a,c) ≤ 2 := by
    cases c
    · change (2 : ℝ) ≤ 2
      norm_num
    · change (1 : ℝ) ≤ 2
      norm_num
  have ht : d+(A595Continuing.groupProgram .settling ε hε G complete H).pause (a,c) ≤ H := by
    have hnum : d+2 ≤ (H : ℝ) := by
      change d+2 ≤ 4*(n : ℝ)+4
      linarith only [hN,hn',(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith only [hpause,hnum]
  have hd0 : 0 ≤ d := (le_max_right deadline 0).trans (le_max_left _ _)
  have henter : ((p.1.1 a).2.2 c : ℝ) ≤ H := by
    have hd := le_max_right (max deadline 0) ((p.1.1 a).2.2 c : ℝ)
    have hp0 := S.positive_pause
    change 0 < (A595Continuing.groupProgram .settling ε hε G complete H).pause (a,c) at hp0
    linarith only [hd,ht,hp0]
  have hq : 0 ≤ residualGuard (D.releaseRemaining (a,c))
      (fun t ↦ (D.equations.member a).guard c
        ((D.path a).IccExtend D.equations.horizon_nonneg t)) H 0 := by
    apply (residualGuard_qualifies _ _ _ _).mpr
    refine ⟨henter, ?_⟩
    have he := residual_path_eq ε hε G complete p.1 p.2 a H H le_rfl
    have hv : (D.path a).IccExtend D.equations.horizon_nonneg (H : ℝ) =
        (residualEvolution ε hε G complete p.1 p.2 a).realPath H := by
      change Set.IccExtend D.equations.horizon_nonneg (D.path a) (H : ℝ) = _
      rw [Set.IccExtend_of_mem D.equations.horizon_nonneg (D.path a)
        (show (H : ℝ) ∈ Icc 0 (H : ℝ) from ⟨H.coe_nonneg, le_rfl⟩)]
      simpa only [residualEvolution, Evolution.realPath, ContinuousMap.coe_mk,
        Real.toNNReal_coe] using he.symm
    rw [hv]
    apply sample_high_activity_qualified ε hε G complete p a c H
    simpa only [physicalRead_evolution_val] using hx
  obtain ⟨j,t,i,hdt,he⟩ := schedule_qualified_after S d H hd0 ht le_rfl 0 hq
  exact ⟨H,j,t,i,((le_max_left deadline 0).trans (le_max_left _ _)).trans hdt,he⟩

end
end MindFormal.A617Settling
