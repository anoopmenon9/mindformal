import MindFormal.Example.A652Semantic.BatteryEvent
import MindFormal.Chapters.Ch17.A640Standards.Budget

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The likelihood instrument is fixed before any realization. -/
def instrument : ℝ := 1

/-- Exactly one description from each of the disjoint exhaustive events. -/
def probabilityAtoms : Finset (Fin 4) := {portCode (false,false),portCode (true,false)}

theorem probability_atoms : probabilityAtoms.card=2 ∧
    ∀ g : Bool,∃! p : Port,portCode p ∈ probabilityAtoms ∧ p.1=g := by
  constructor
  · decide
  · intro g
    refine ⟨(g,false),?_,?_⟩
    · cases g <;> simp [probabilityAtoms,portCode]
    · rintro ⟨a,b⟩ ⟨hp,hg⟩
      cases a <;> cases b <;> cases g <;> simp_all [probabilityAtoms,portCode]

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1000001
      (pairedGenerator.markLaw 1000001 (by norm_num) paired_rate_cap))

/-- The raw event covers every pool coordinate through all training and
reading. Only the physical zero-activity regulator enters this estimate. -/
theorem trial_budget (A : BankChoice) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (w : Word) (ω : Ω) (hc : TrialCertificate B hB clock A ε hε hε1 w ω)
    (atoms : Finset (Fin 4)) :
    let G := (wordExperiment B hB clock A ε (logicBar A) hε hε1
      (logicBar_pos A) w).supportHistory ω
    (∑ i ∈ atoms,G.x (trialHorizon A.C) i)/instrument ≤
      (1-A.C.P.activity.g)*(1-Real.exp (-A.C.P.activity.ν*trialHorizon A.C))+
        4*(∑ _i : Fin 4,(A.C.D.bx+A.C.J.bq)) ∧
    (1-A.C.P.activity.g)*(1-Real.exp (-A.C.P.activity.ν*trialHorizon A.C))+
        4*(∑ _i : Fin 4,(A.C.D.bx+A.C.J.bq)) < 1-A.C.P.activity.g/2 := by
  intro G
  have hz : G.state 0=0 := live_start A.C.P ε (logicBar A) hε hε1
    (logicBar_pos A) B hB (trialHorizon A.C) (neutralWorld B clock A w) ω
  have hx0 (i : Fin 4) : G.x 0 i=0 := by
    change mindActivity (G.state 0) i=0
    rw [hz]
    rfl
  have hs := A640Standards.ReadObject.activity_sum_own G
    ⟨(trialHorizon A.C).coe_nonneg,le_rfl⟩
    (fun _ ↦ A.C.D.bx+A.C.J.bq) (fun i t ht ↦ hc.raw t ht i)
  simp only [hx0,Finset.sum_const_zero,mul_zero,zero_add] at hs
  have hsub : (∑ i ∈ atoms,G.x (trialHorizon A.C) i) ≤ ∑ i,G.x (trialHorizon A.C) i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ atoms)
      (fun i _ _ ↦ (G.realPath (trialHorizon A.C)).property.1 i)
  have hnon : 0 ≤ ∑ _i : Fin 4,(A.C.D.bx+A.C.J.bq) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg A.C.D.bx_pos.le A.C.J.bq_pos.le
  have hd : G.data=liveData A.C.P ε (logicBar A) hε (logicBar_pos A) :=
    history_data _ ω
  rw [hd] at hs
  change (∑ i,G.x (trialHorizon A.C) i) ≤
    A640Standards.HeldPool.rise A.C.P.activity.ν (trialHorizon A.C)*(1-A.C.P.activity.g)+
      2*(∑ _i : Fin 4,(A.C.D.bx+A.C.J.bq)) at hs
  unfold A640Standards.HeldPool.rise at hs
  constructor
  · dsimp only [instrument]
    rw [div_one]
    nlinarith
  · have hb := A.raw_budget
    rw [← A.offset] at hb
    have he : 0 ≤ Real.exp (-A.C.P.activity.ν*trialHorizon A.C)*(1-A.C.P.activity.g) :=
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr A.C.P.activity.g_lt_one.le)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith

end
end MindFormal.A652Semantic
