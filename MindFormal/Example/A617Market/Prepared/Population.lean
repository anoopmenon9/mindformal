import MindFormal.Example.A617Market.Prepared.Enclosure

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Control := Fin 6

def controlReward (c : Control) : ℝ := ![4/5,2/5,1/2,1/25,19/25,1/5] c

theorem controlReward_bounds (c : Control) : 0 ≤ controlReward c ∧ controlReward c ≤ 4/5 := by
  fin_cases c <;> norm_num [controlReward]

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

def controlExperiment {ε : ℝ} (hε : 0 < ε) (c : Control)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) :=
  experiment hε (controlReward_bounds c).1
    ((controlReward_bounds c).2.trans (by norm_num : (4/5:ℝ) ≤ 1)) G hG

theorem recordedPath_state {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hK1 : K ≤ 1)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (experiment hε hK hK1 G hG).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t ∈ Icc 0 (11:ℝ)) :
    (recordedPath hε hK hK1 G hG ω hg).state t=
      ((experiment hε hK hK1 G hG).supportHistory ω).state t := by
  exact (Set.IccExtend_val (actualFinite hε hK hK1 G hG ω).horizon_nonneg
    ((actualFinite hε hK hK1 G hG ω).response
      (actualFinite hε hK hK1 G hG ω).coupledHistory) ⟨t,ht⟩).trans
        (actualFinite_state hε hK hK1 G hG ω ⟨t,ht⟩).symm

structure ControlTube {ε : ℝ} (hε : 0 < ε) (c : Control)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  good : (controlExperiment hε c G hG).own.data.toPhysicalNoiseData.Good ω
  tube : SharpTube (recordedPath hε (controlReward_bounds c).1
    ((controlReward_bounds c).2.trans (by norm_num : (4/5:ℝ) ≤ 1)) G hG ω good)

/-- Q0.5 pays for 28 original innovation paths per person once. Every one
of the six reward controls uses that SAME source event. The physical process
is constructed through 11, but this comparison event stops at 10, so its
exponential denominator is exactly 20 epsilon squared. -/
theorem population_controls {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/1000000000000)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-56*N*Real.exp (-(noiseRadius^2/(20*ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,∀ p : Fin N,∀ c : Control,
        ControlTube hε c (personGround G p) hG ω := by
  let E := fun (p : Fin N) (c : Control) ↦ controlExperiment hε c (personGround G p) hG
  let full : Set Ω := {ω | ∀ p : Fin N,∀ c : Control,
    (E p c).own.data.toPhysicalNoiseData.Good ω ∧
    ∀ t : ℝ≥0,t ≤ 10 → ∀ k,
      ((E p c).supportHistory ω).driver t k=
        loadedSum ((constantNoise ε).matrix k) (personGround G p).brownian t ω}
  have ha : ∀ᵐ ω ∂G.μ,ω ∈ full := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro c
    have hg := physicalBrownian_good_ae (E p c).own.data.toPhysicalNoiseData
    have hc := (E p c).ownPath_constant (constantNoise ε)
    filter_upwards [hg,hc] with ω hgood hconst
    refine ⟨hgood,fun t ht k ↦ ?_⟩
    rw [(E p c).own_driver_eq hgood]
    exact hconst t (ht.trans (by norm_num : (10:ℝ≥0) ≤ 11)) k
  have hn : G.μ fullᶜ=0 := ae_iff.mp ha
  have hmfull : MeasurableSet full := by
    simpa only [compl_compl] using (G.filtration.le 0 _ (hG fullᶜ hn)).compl
  obtain ⟨raw,hm,hp,hraw⟩ := population_original_tube N G hG
    (10:ℝ≥0) (by norm_num) ε noiseRadius hε (by norm_num [noiseRadius])
  have heq : raw ∩ full =ᵐ[G.μ] raw := by
    filter_upwards [ha] with ω hω
    simp [hω]
  have hmass : G.μ.real (raw ∩ full)=G.μ.real raw := by
    rw [measureReal_def,measureReal_def,measure_congr heq]
  refine ⟨raw ∩ full,hm.inter hmfull,?_,?_⟩
  · rw [hmass]
    norm_num only [NNReal.coe_ofNat,show (2:ℝ)*10=20 by norm_num] at hp
    exact hp
  · intro ω hω p c
    let hg := (hω.2 p c).1
    refine ⟨hg,?_⟩
    apply RecordedPath.sharp_tube _ hε hε1 (controlReward_bounds c).1 (controlReward_bounds c).2
    intro t ht k
    rw [show (recordedPath hε (controlReward_bounds c).1
      ((controlReward_bounds c).2.trans (by norm_num : (4/5:ℝ) ≤ 1))
      (personGround G p) hG ω hg).noise t=
      (actualFinite hε (controlReward_bounds c).1
        ((controlReward_bounds c).2.trans (by norm_num : (4/5:ℝ) ≤ 1))
        (personGround G p) hG ω).driver ⟨t,ht.1,by change t ≤ 11; linarith [ht.2]⟩ from
      Set.IccExtend_val
        (actualFinite hε (controlReward_bounds c).1
          ((controlReward_bounds c).2.trans (by norm_num : (4/5:ℝ) ≤ 1))
          (personGround G p) hG ω).horizon_nonneg
        (actualFinite hε (controlReward_bounds c).1
          ((controlReward_bounds c).2.trans (by norm_num : (4/5:ℝ) ≤ 1))
          (personGround G p) hG ω).driver ⟨t,ht.1,by change t ≤ 11; linarith [ht.2]⟩]
    change |((E p c).supportHistory ω).driver ⟨t,ht.1⟩ k| ≤ noiseRadius
    rw [(hω.2 p c).2 ⟨t,ht.1⟩ ht.2 k]
    exact loadedSum_bound hε (by norm_num [noiseRadius]) (personGround G p) ⟨t,ht.1⟩ ω
      (fun j ↦ hraw ω hω.1 p j ⟨t,ht.1⟩ ht.2) k

end
end MindFormal.A617Market.Prepared
