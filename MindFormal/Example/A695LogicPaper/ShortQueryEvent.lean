import MindFormal.Example.A695LogicPaper.QueryControl
import MindFormal.Example.A617Judgment.EpisodeBlankQueryFrozen

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.NativeRead
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem single_nonneg {Q : Generator (Fin N)} {d : Fin N → ℝ}
    (C : TrainingRead Q d) (e i : Fin N) :
    0 ≤ (Pi.single e C.P.activity.σ : Fin N → ℝ) i := by
  by_cases hi : i=e <;> simp [hi,C.P.activity.σ_pos.le]

omit [NeZero N] in
theorem single_le {Q : Generator (Fin N)} {d : Fin N → ℝ}
    (C : TrainingRead Q d) (e i : Fin N) :
    (Pi.single e C.P.activity.σ : Fin N → ℝ) i ≤ C.P.activity.σ := by
  by_cases hi : i=e <;> simp [hi,C.P.activity.σ_pos.le]

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q=0) (hds : ∑ i,d i=1) (hdpos : ∀ i,0 < d i)
    (q : ℝ≥0) (hq : 0 < (q:ℝ)) (hcap : ∀ i,-(q:ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (C : TrainingRead Q d) (initial e : Fin N)

def singleExperiment := experiment B hB Q d q hq hcap clock C initial
  (Pi.single e C.P.activity.σ) (single_nonneg C e) (single_le C e)

set_option maxHeartbeats 800000 in
-- Identifying the shared native histories unfolds both complete solver records.
include hir hd hds hdpos in
/-- The blank and all subsequent short deadlines use the inherited native
state, its original innovations and its continuously moving learned bank. -/
theorem short_query_event (hKw : C.D.Kw ≤ 4) (hK1 : C.J.K1 ≤ 4) (hX : C.J.X ≤ 4)
    (x : C(ℝ,Fin N → ℝ))
    (hx : ∀ t ∈ Icc (0:ℝ) C.J.H,∀ i,x t i=expConv C.P.activity.ν 0
      (fun s ↦ PageReductions.Query.field C.P.activity.σ C.P.activity.g C.G e (x s) i) t) :
    let E := singleExperiment B hB Q d q hq hcap clock C initial e
    ∃ S : Set Ω,MeasurableSet S ∧ 1-C.price q ≤ B.μ.real S ∧
      ∀ ω ∈ S,E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0:ℝ) (horizon C),∀ i,
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ C.D.bx+C.J.bq) ∧
        (∀ t ∈ Icc (0:ℝ) (horizon C),
          ‖NativeCore.coreState ((E.supportHistory ω).state t)‖ ≤ 4) ∧
        (∀ t ∈ Icc (0:ℝ) (horizon C),(E.supportHistory ω).pulse t=0) ∧
        ∀ t ∈ Icc (0:ℝ) C.J.H,∀ i,
          |mindActivity ((E.supportHistory ω).state (C.T+C.J.Lq+t)) i-x t i| ≤
            continuationActivityError (N := N) C.P C.J.M C.delta (C.J.Lq+C.J.H)
              C.J.Lq C.J.X C.J.K1 C.J.bq C.J.bw := by
  intro E
  let u : Fin N → ℝ := Pi.single e C.P.activity.σ
  let W := world B Q d q hq hcap clock C initial u (single_nonneg C e) (single_le C e)
  obtain ⟨S,hSm,hSp,hS⟩ := controlled_event B hB Q hir d hd hds hdpos q hq hcap clock
    C initial u (single_nonneg C e) (single_le C e) hKw hK1 hX
  refine ⟨S,hSm,hSp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,htrain,hnoise,hcore,hpulse,_,_,hnew,hwriter,_,hpast⟩ := hS ω hω
  refine ⟨hg,hsimple,hnoise,hcore,hpulse,?_⟩
  let R := E.supportHistory ω
  have hDX : 0 ≤ C.D.X := by linarith [C.D.activity_cap,C.P.activity.g_lt_one,C.D.bx_pos]
  have hδ := acquisitionError_nonneg C.P Q d C.D.z C.D.U_pos.le C.D.amplitude_pos.le
    C.D.Kw_pos.le hDX C.D.bx_pos.le C.D.bw_pos.le C.D.input_clearance C.T.coe_nonneg
  have hG := learnedMatrix_bound C.P Q hir d hd hds hdpos C.D.amplitude_pos
    C.T.coe_nonneg q hq hcap
  have hstart (i j : Fin N) : |mindRelation (R.state C.T) i j-C.G i j| ≤ C.delta := by
    have hh := htrain C.T ⟨C.T.coe_nonneg,le_rfl⟩ i j
    simpa only [R,E,singleExperiment,u,TrainingRead.G,sub_self,abs_zero,add_zero] using hh
  have hin (r : ℝ) (hr : 0 ≤ r) : R.input r=
      RandomVectorProgram.input B q (Q.markLaw q hq hcap) clock C.D.U C.J.Lq
        (episodeCap C) C.T initial (fun _ ↦ u) ω r :=
    input_native B hB Q d q hq hcap clock C initial u
      (single_nonneg C e) (single_le C e) ω hg hr
  have hu (r : ℝ) (hr : r ∈ Ioc (C.T:ℝ) (C.T+C.J.Lq+C.J.H)) (i : Fin N) :
      R.input r i ≤ C.P.activity.σ := by
    rw [hin r (C.T.coe_nonneg.trans hr.1.le)]
    dsimp only [RandomVectorProgram.input]
    rw [ite_eq_right (not_le.mpr hr.1)]
    split_ifs
    · exact C.P.activity.σ_pos.le
    · exact single_le C e i
  have hblank (r : ℝ) (hr : r ∈ Ioc (C.T:ℝ) (C.T+C.J.Lq)) : R.input r=0 := by
    rw [hin r (C.T.coe_nonneg.trans hr.1.le)]
    simp only [RandomVectorProgram.input,ite_eq_right (not_le.mpr hr.1),
      ite_eq_left hr.2]
  have hquery (r : ℝ) (hr : r ∈ Ioc ((C.T:ℝ)+C.J.Lq) (C.T+C.J.Lq+C.J.H)) :
      R.input r=Pi.single e C.P.activity.σ := by
    have hTr : (C.T:ℝ) < r := by linarith [hr.1,C.J.Lq.coe_nonneg]
    rw [hin r (C.T.coe_nonneg.trans hTr.le)]
    simp only [RandomVectorProgram.input,ite_eq_right (not_le.mpr hTr),
      ite_eq_right (not_le.mpr hr.1),u]
  have hh := (blank_query_frozen_path C.P B hB (horizon C) W ω C.T
    C.D.bx_pos.le hδ C.G e C.J hG hstart hpast
    (fun r hr i ↦ hnew r ⟨hr.1,by
      simpa only [horizon,NNReal.coe_add] using hr.2⟩ i)
    (fun r hr i j ↦ hwriter r ⟨hr.1,by
      simpa only [horizon,NNReal.coe_add] using hr.2⟩ i j) hu hblank hquery x hx).2
  intro t ht i
  exact hh t ht i

end
end MindFormal.A695LogicPaper.NativeRead
