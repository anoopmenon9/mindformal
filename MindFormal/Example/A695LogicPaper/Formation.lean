import MindFormal.Example.A695LogicPaper.JointBank
import MindFormal.Example.A695LogicPaper.PairLive
import MindFormal.Example.A695LogicPaper.StarLive

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators Matrix

/-- Both acquired banks use one mind and one physical calendar. Their
received training statistics are the only changed baseline data. -/
theorem formation_banks {allow : ℝ} (ha : 0 < allow) :
    ∃ A : Bank Star.generator Star.occupancy 1 allow,
      ∃ G : Bank Pair.generator Pair.occupancy 100000000 allow,
        A.C.P=G.C.P ∧ A.C.T=G.C.T := by
  let Qs : Fin 2 → Generator (Fin 4) := ![Star.generator,Pair.generator]
  let ds : Fin 2 → Fin 4 → ℝ := ![Star.occupancy,Pair.occupancy]
  let qs : Fin 2 → ℝ≥0 := ![1,100000000]
  have hir : ∀ k,(Qs k).Irreducible := by
    intro k
    fin_cases k
    · exact Star.irreducible
    · exact Pair.irreducible
  have hd : ∀ k,ds k ᵥ* (Qs k).Q=0 := by
    intro k
    fin_cases k
    · exact Star.stationary
    · exact Pair.stationary
  have hs : ∀ k,∑ i,ds k i=1 := by
    intro k
    fin_cases k
    · exact Star.occupancy_sum
    · exact Pair.occupancy_sum
  have hp : ∀ k i,0 < ds k i := by
    intro k
    fin_cases k
    · exact Star.occupancy_pos
    · exact Pair.occupancy_pos
  have hq : ∀ k,0 < (qs k:ℝ) := by intro k; fin_cases k <;> norm_num [qs]
  have hc : ∀ k i,-(qs k:ℝ) ≤ (Qs k).Q i i := by
    intro k
    fin_cases k
    · exact Star.rate_cap
    · exact Pair.rate_cap
  obtain ⟨As,hAs⟩ := joint_bank_exists (0:Fin 2) Qs ds hir hd hs hp qs hq hc ha
  exact ⟨As 0,As 1,(hAs 1).1.symm,(hAs 1).2.symm⟩

namespace Bank
variable {allow : ℝ} (A : Bank Star.generator Star.occupancy 1 allow)
  (G : Bank Pair.generator Pair.occupancy 100000000 allow)

theorem formation_scale (hP : A.C.P=G.C.P) : A.scale=G.scale := by
  simp only [scale,A.input_rate,G.input_rate,hP]

theorem formation_bar (hP : A.C.P=G.C.P) : A.starAlpha 0=G.pairAlpha 2 := by
  simp only [starAlpha,pairAlpha,A.formation_scale G hP]
  norm_num [wordCut,pairCut,Star.signal,Pair.signal]
  ring

theorem formation_horizon (hT : A.C.T=G.C.T) :
    CalendarRead.horizon A.C=CalendarRead.horizon G.C := by
  simp only [CalendarRead.horizon,A.blank,G.blank,A.duration,G.duration,hT]

theorem formation_error (hP : A.C.P=G.C.P) (hT : A.C.T=G.C.T) (ε : ℝ) :
    A.comparisonError ε=G.comparisonError ε := by
  simp only [comparisonError,A.input_rate,G.input_rate,hP,A.formation_horizon G hT]

end Bank

/-- One live mind acquires a star or classical table from two received
streams at the unchanged retained-card interface and bar. Every complete
mask and the native events and returns are charged on the common ground. -/
theorem acquired_formation_family {failure : ℝ} (hf : 0 < failure) :
    ∃ A : Bank Star.generator Star.occupancy 1 (failure/170),
      ∃ G : Bank Pair.generator Pair.occupancy 100000000 (failure/170),
        A.C.P=G.C.P ∧ A.C.T=G.C.T ∧ A.starAlpha 0=G.pairAlpha 2 ∧
        ∃ (ε : ℝ) (he : 0 < ε) (he1 : ε < 1),
          Live.liveMind (N := 4) A.C.P ε (A.starAlpha 0) he (A.star_alpha_bounds 0).1=
            Live.liveMind (N := 4) G.C.P ε (G.pairAlpha 2) he (G.pair_alpha_bounds 2).1 ∧
          ∀ (Ω : Type*) [MeasurableSpace Ω] (B : EquationGround Ω (Coord 4))
            (hB : CompletedEquationGround B)
            (cs : ClockRealization B 1 (Star.generator.markLaw 1 (by norm_num) Star.rate_cap))
            (cg : ClockRealization B 100000000
              (Pair.generator.markLaw 100000000 (by norm_num) Pair.rate_cap)),
            ∃ S : Set Ω,MeasurableSet S ∧ 1-failure ≤ B.μ.real S ∧
              (∀ ω ∈ S,∀ w : Word,
                ((∀ i,A.starAlpha 0 ≤ mindActivity
                  (((A.starTrial B hB cs ε he he1 0 w).supportHistory ω).state
                    (CalendarRead.horizon A.C)) i ↔ star w.list i=true) ∧
                  A.StarTeaching B hB cs ε he he1 0 w ω) ∧
                ((∀ i,G.pairAlpha 2 ≤ mindActivity
                  (((G.pairTrial B hB cg ε he he1 2 w).supportHistory ω).state
                    (CalendarRead.horizon G.C)) i ↔ classical w.list i=true) ∧
                  G.PairTeaching B hB cg ε he he1 2 w ω)) ∧
              (failure < 1/2 → ∀ (w : Word) (i : Port),
                ((1/2:ℝ) < B.μ.real {ω | A.starAlpha 0 ≤ mindActivity
                  (((A.starTrial B hB cs ε he he1 0 w).supportHistory ω).state
                    (CalendarRead.horizon A.C)) i} ↔ star w.list i=true) ∧
                ((1/2:ℝ) < B.μ.real {ω | G.pairAlpha 2 ≤ mindActivity
                  (((G.pairTrial B hB cg ε he he1 2 w).supportHistory ω).state
                    (CalendarRead.horizon G.C)) i} ↔ classical w.list i=true)) := by
  obtain ⟨A,G,hP,hT⟩ := formation_banks (show 0 < failure/170 by positivity)
  have hα := A.formation_bar G hP
  obtain ⟨ε,he,he1,he2,herr,_⟩ := A.star_live_parameter
  refine ⟨A,G,hP,hT,hα,ε,he,he1,?_,?_⟩
  · simp only [hP,hα]
  intro Ω _ B hB cs cg
  let := B.probability
  have hgerr : G.comparisonError ε < min 1 clearance := by
    rwa [← A.formation_error G hP hT ε]
  obtain ⟨Ss,hsm,hsp,hss⟩ := A.star_live_battery B hB cs ε he he1 he2 herr 0
  obtain ⟨Sg,hgm,hgp,hgs⟩ := G.pair_live_battery B hB cg ε he he1 he2 hgerr 2
  have hmass := measureReal_union_add_inter (μ := B.μ) (s := Ss) hgm
    (measure_ne_top _ _) (measure_ne_top _ _)
  have hmax : B.μ.real (Ss∪Sg) ≤ 1 := measureReal_le_one
  have hp : 1-failure ≤ B.μ.real (Ss∩Sg) := by
    linarith [A.price,G.price]
  have hall (ω : Ω) (hω : ω ∈ Ss∩Sg) (w : Word) :=
    And.intro (hss ω hω.1 w) (hgs ω hω.2 w)
  have hread : ∀ ω ∈ Ss∩Sg,∀ w : Word,
      ((∀ i,A.starAlpha 0 ≤ mindActivity
        (((A.starTrial B hB cs ε he he1 0 w).supportHistory ω).state
          (CalendarRead.horizon A.C)) i ↔ star w.list i=true) ∧
        A.StarTeaching B hB cs ε he he1 0 w ω) ∧
      ((∀ i,G.pairAlpha 2 ≤ mindActivity
        (((G.pairTrial B hB cg ε he he1 2 w).supportHistory ω).state
          (CalendarRead.horizon G.C)) i ↔ classical w.list i=true) ∧
        G.PairTeaching B hB cg ε he he1 2 w ω) := by
    intro ω hω w
    simpa only [wordRelation,Fin.isValue,pairRelation,
      show (2:Fin 3) ≠ 1 by decide,↓reduceIte]
      using hall ω hω w
  refine ⟨Ss∩Sg,hsm.inter hgm,hp,hread,?_⟩
  intro hhalf w i
  exact ⟨Grouped.majority_on_event B.μ _ (hsm.inter hgm) (by linarith) _ _
      (fun ω hω ↦ (hread ω hω w).1.1 i),
    Grouped.majority_on_event B.μ _ (hsm.inter hgm) (by linarith) _ _
      (fun ω hω ↦ (hread ω hω w).2.1 i)⟩

end
end MindFormal.A695LogicPaper.Natural
