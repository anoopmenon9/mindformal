import MindFormal.Example.A617Judgment.EpisodeRandomVectorRestEvent
import MindFormal.Run.A695LogicPaper.CorePaths

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.WideRead
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ} [NeZero N]

def horizon {Q : Generator (Fin N)} {d : Fin N → ℝ} (C : TrainingRead Q d) : ℝ≥0 :=
  C.T+C.J.Lq+C.J.H

def episodeCap {Q : Generator (Fin N)} {d : Fin N → ℝ} (C : TrainingRead Q d) : ℕ :=
  Nat.ceil (C.T:ℝ)+1

omit [NeZero N] in
theorem episodeCap_large {Q : Generator (Fin N)} {d : Fin N → ℝ} (C : TrainingRead Q d) :
    (C.T:ℝ) < episodeCap C := by
  exact (Nat.le_ceil (C.T:ℝ)).trans_lt (by
    change (Nat.ceil (C.T:ℝ):ℝ) < (Nat.ceil (C.T:ℝ)+1:ℕ)
    exact_mod_cast Nat.lt_succ_self (Nat.ceil (C.T:ℝ)))

def error {Q : Generator (Fin N)} {d : Fin N → ℝ} (C : TrainingRead Q d) : ℝ :=
  C.J.X*Real.exp (-C.P.activity.ν*(1-PageReductions.Query.rate N C.P.activity.σ C.J.M)*C.J.H)+
    (N*(N+1)*C.J.X*(C.delta+C.P.m*(C.J.Lq+C.J.H)*
        PageReductions.Query.force (flat (N := N) C.P) (4*C.P.activity.σ) C.J.X C.J.K1+C.J.bw)/
          C.P.activity.σ+4*C.J.bq)/(1-PageReductions.Query.rate N C.P.activity.σ C.J.M)

def matrixError (P : Parameters) (δ H X K bw : ℝ) : ℝ :=
  δ+P.m*H*PageReductions.Query.force (flat (N := N) P) (4*P.activity.σ) X K+bw

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q=0) (hds : ∑ i,d i=1) (hdpos : ∀ i,0 < d i)
    (q : ℝ≥0) (hq : 0 < (q:ℝ)) (hcap : ∀ i,-(q:ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (C : TrainingRead Q d) (initial : Fin N) (u : Fin N → ℝ)
    (hu0 : ∀ i,0 ≤ u i) (hu : ∀ i,u i ≤ 4*C.P.activity.σ)

def world : ConstructedWorld (mind C.P) B :=
  RandomVectorProgram.world C.P B q (Q.markLaw q hq hcap) clock
    C.D.U_pos.le C.J.Lq (show 0 < (C.T:ℝ) from C.T_pos) (episodeCap_large C)
    initial (fun _ ↦ u) (fun _ ↦ measurable_const) (show 0 ≤ 4*C.P.activity.σ from
      mul_nonneg (by norm_num) C.P.activity.σ_pos.le)
    (fun _ ↦ hu0) (fun _ ↦ hu)

def experiment := experimentWorld C.P B hB (horizon C)
  (world B Q d q hq hcap clock C initial u hu0 hu)

omit [NeZero N] hir hd hds hdpos in
theorem input_native (ω : Ω)
    (hω :
      (experiment B hB Q d q hq hcap clock C initial u hu0 hu).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((experiment B hB Q d q hq hcap clock C initial u hu0 hu).supportHistory ω).input t=
      RandomVectorProgram.input B q (Q.markLaw q hq hcap) clock C.D.U C.J.Lq
        (episodeCap C) C.T initial (fun _ ↦ u) ω t :=
  RandomVectorProgram.input_native C.P B q (Q.markLaw q hq hcap) clock hB (horizon C)
    C.D.U_pos.le C.J.Lq (show 0 < (C.T:ℝ) from C.T_pos) (episodeCap_large C)
    initial (fun _ ↦ u) (fun _ ↦ measurable_const) (show 0 ≤ 4*C.P.activity.σ from
      mul_nonneg (by norm_num) C.P.activity.σ_pos.le)
    (fun _ ↦ hu0) (fun _ ↦ hu) ω hω ht

include hir hd hds hdpos in
/-- The event is built from the installed finite episode and original-row
estimates. The bank, all-time core cap, quiet neutral pulse, cumulative
activity driver and full-pool fixed-point read are conclusions. -/
theorem controlled_event (hKw : C.D.Kw ≤ 4) (hK1 : C.J.K1 ≤ 4) (hX : C.J.X ≤ 4)
    (hwide : learnedCeiling C.P Q d C.D.U+C.delta+
      C.P.m*(C.J.Lq+C.J.H)*PageReductions.Query.force (flat (N := N) C.P)
        (4*C.P.activity.σ) C.J.X C.J.K1+C.J.bw < C.J.K1) :
    let E := experiment B hB Q d q hq hcap clock C initial u hu0 hu
    ∃ S : Set Ω,MeasurableSet S ∧ 1-C.price q ≤ B.μ.real S ∧
      ∀ ω ∈ S,E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0:ℝ) C.T,∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j-C.G i j| ≤
            C.delta+|learnedMatrix C.P Q d C.D.U t i j-C.G i j|) ∧
        (∀ t ∈ Icc (0:ℝ) (horizon C),∀ i,
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ C.D.bx+C.J.bq) ∧
        (∀ t ∈ Icc (0:ℝ) (horizon C),
          ‖NativeCore.coreState ((E.supportHistory ω).state t)‖ ≤ 4) ∧
        (∀ t ∈ Icc (0:ℝ) (horizon C),(E.supportHistory ω).pulse t=0) ∧
        (∃ z : Fin N → ℝ,VectorQuery.field C.P.activity.σ C.P.activity.g C.G u z=z ∧
          (∀ i,0 ≤ z i ∧ z i ≤ 1-C.P.activity.g) ∧
          ∀ i,|mindActivity ((E.supportHistory ω).state (horizon C)) i-z i| ≤ error C) ∧
        (∀ t ∈ Icc (C.T:ℝ) (horizon C),∀ i j,
          |mindRelation ((E.supportHistory ω).state t) i j-C.G i j| ≤
            matrixError (N := N) C.P C.delta (C.J.Lq+C.J.H)
              C.J.X C.J.K1 C.J.bw) ∧
        (∀ t ∈ Icc (C.T:ℝ) (horizon C),∀ i,
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))-
            (E.supportHistory ω).driver C.T (.inr (.inl i))| ≤ C.J.bq) ∧
        (∀ t ∈ Icc (C.T:ℝ) (horizon C),∀ i j,
          |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))-
            (E.supportHistory ω).driver C.T (.inl (i,j))| ≤ C.J.bw) ∧
        (∀ t ∈ Icc (0:ℝ) (horizon C),∀ i,
          0 ≤ mindActivity ((E.supportHistory ω).state t) i ∧
            mindActivity ((E.supportHistory ω).state t) i ≤ C.J.X) ∧
        (∀ t ∈ Icc (0:ℝ) C.T,∀ i,
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ C.D.bx) := by
  intro E
  let W := world B Q d q hq hcap clock C initial u hu0 hu
  let := B.probability
  have hTH : C.T ≤ horizon C :=
    (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ C.J.Lq from zero_le)).trans
      (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ C.J.H from zero_le))
  obtain ⟨S,hS,hpS,hacq⟩ := acquisition_event_world C.P B hB (horizon C) Q hir d hd
    hds hdpos q hq hcap clock C.T C.T_pos hTH (episodeCap C) (episodeCap_large C)
    C.D W initial (by
      intro ω hg hs t ht
      have hh := input_native B hB Q d q hq hcap clock C initial u hu0 hu ω hg ht.1
      change ((experimentWorld C.P B hB (horizon C) W).supportHistory ω).input t=_ at hh
      rw [hh]
      dsimp only [RandomVectorProgram.input]
      rw [ite_eq_left ht.2]
      unfold trainInput portSignal
      simp only [Clock.stoppedWorld_eq_world (episodeCap C) C.T initial (clock.sample ω) hs ht.2]
      funext i
      by_cases hi : Clock.world (clock.sample ω) (episodeCap C) initial t=i
      · subst i; simp
      · simp [hi,Ne.symm hi])
  obtain ⟨V,hV,hpV,hfuture⟩ := tube_event_from C.P B hB (horizon C) W
    C.J.bq_pos C.J.bw_pos C.T (C.J.Lq+C.J.H) C.J.duration_pos
    (by simp only [horizon,add_assoc,le_refl])
  have hpair := pair_event_mass B.μ S V hS hV hpS
    ((sub_le_sub_left (min_le_right 1 _) 1).trans hpV)
  obtain ⟨A,hA,hAmass,hpoint⟩ := event_restrict_ae B.μ
    (fun s hs ↦ B.filtration.le 0 _ (hB s hs)) (S∩V) (hS.inter hV) _ hfuture
  refine ⟨A,hA,by rw [hAmass]; exact hpair,?_⟩
  intro ω hω
  obtain ⟨⟨hs,hv⟩,hf⟩ := hpoint ω hω
  obtain ⟨hg,hsimple,htrain,happrox,hpast,_⟩ := hacq ω hs
  obtain ⟨hnew,hwriter⟩ := hf hv
  let R := E.supportHistory ω
  have hDX : 0 ≤ C.D.X := by linarith [C.D.activity_cap,C.P.activity.g_lt_one,C.D.bx_pos]
  have hδ := acquisitionError_nonneg C.P Q d C.D.z C.D.U_pos.le C.D.amplitude_pos.le
    C.D.Kw_pos.le hDX C.D.bx_pos.le C.D.bw_pos.le C.D.input_clearance C.T.coe_nonneg
  have hG := learnedMatrix_bound C.P Q hir d hd hds hdpos C.D.amplitude_pos
    C.T.coe_nonneg q hq hcap
  have hin (r : ℝ) (hr : 0 ≤ r) : R.input r=
      RandomVectorProgram.input B q (Q.markLaw q hq hcap) clock C.D.U C.J.Lq
        (episodeCap C) C.T initial (fun _ ↦ u) ω r :=
    input_native B hB Q d q hq hcap clock C initial u hu0 hu ω hg hr
  have hdrive (r : ℝ) (hr : r ∈ Ioc (C.T:ℝ) (C.T+C.J.Lq+C.J.H)) (i : Fin N) :
      R.input r i ≤ 4*C.P.activity.σ := by
    rw [hin r (C.T.coe_nonneg.trans hr.1.le)]
    dsimp only [RandomVectorProgram.input]
    rw [ite_eq_right (not_le.mpr hr.1)]
    split_ifs
    · exact (show 0 ≤ 4*C.P.activity.σ from
      mul_nonneg (by norm_num) C.P.activity.σ_pos.le)
    · exact hu i
  have hquery (r : ℝ) (hr : r ∈ Ioc ((C.T:ℝ)+C.J.Lq) (C.T+C.J.Lq+C.J.H)) :
      R.input r=u := by
    have hTr : (C.T:ℝ) < r := by linarith [hr.1,C.J.Lq.coe_nonneg]
    rw [hin r (C.T.coe_nonneg.trans hTr.le)]
    dsimp only [RandomVectorProgram.input]
    rw [ite_eq_right (not_le.mpr hTr),ite_eq_right (not_le.mpr hr.1)]
  have hclosed := hwide
  obtain ⟨hact,hpulse,hrelation,hmove⟩ := vector_continuation_caps C.P B hB
    (horizon C) W ω C.T (C.J.Lq+C.J.H) (show 0 ≤ 4*C.P.activity.σ from
      mul_nonneg (by norm_num) C.P.activity.σ_pos.le)
    C.D.bx_pos.le C.J.bq_pos.le C.J.bw_pos.le C.J.K1_pos.le
    C.J.activity_cap.le C.J.quiet_cap C.G hG (happrox C.T ⟨C.T.coe_nonneg,le_rfl⟩)
    hpast hnew hwriter
    (by intro r hr i; exact hdrive r (by simpa only [NNReal.coe_add,add_assoc] using hr) i)
    (by simpa only [NNReal.coe_add,TrainingRead.delta] using hclosed)
  obtain ⟨_,z,hz,hzb,hread⟩ := vector_rest_path_bounded_drive C.P B hB
    (horizon C) W ω C.T (show 0 ≤ 4*C.P.activity.σ from
      mul_nonneg (by norm_num) C.P.activity.σ_pos.le) C.D.bx_pos.le hδ C.G u C.J hG
    (happrox C.T ⟨C.T.coe_nonneg,le_rfl⟩) hpast
    (by simpa only [NNReal.coe_add,add_assoc] using hnew)
    (by simpa only [NNReal.coe_add,add_assoc] using hwriter) hdrive hquery hclosed
  refine ⟨hg,hsimple,?_,?_,?_,?_,⟨z,hz,hzb,?_⟩,?_,?_,?_,?_,?_⟩
  · intro t ht i j
    have hh := abs_sub_le (mindRelation (R.state t) i j)
      (learnedMatrix C.P Q d C.D.U t i j) (C.G i j)
    have ha := happrox t ht i j
    change |mindRelation (R.state t) i j-learnedMatrix C.P Q d C.D.U t i j| ≤ C.delta at ha
    linarith
  · intro t ht i
    exact PageReductions.Flat.cumulative_bound
      (fun r ↦ R.driver r.toNNReal (.inr (.inl i))) C.T.coe_nonneg C.J.bq_pos.le
      (fun r hr ↦ hpast r hr i) (fun r hr ↦ by
        simpa [R,E,experiment,W] using hnew r hr i) t
      (by simpa only [horizon,NNReal.coe_add,add_assoc] using ht)
  · intro t ht
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr
    rintro (⟨i,j⟩ | (i | i))
    · change |mindRelation (R.state t) i j| ≤ 4
      by_cases htT : t ≤ C.T
      · exact (htrain t ⟨ht.1,htT⟩ i j).le.trans hKw
      · exact (hrelation t ⟨(not_le.mp htT).le,by
          simpa only [horizon,NNReal.coe_add,add_assoc] using ht.2⟩ i j).le.trans hK1
    · change |mindActivity (R.state t) i| ≤ 4
      have hh := (hact t (by simpa only [horizon,NNReal.coe_add,add_assoc] using ht) i).1
      change 0 ≤ mindActivity (R.state t) i ∧ mindActivity (R.state t) i ≤ C.J.X at hh
      rw [abs_of_nonneg hh.1]
      exact hh.2.trans hX
    · change |mindTrace (R.state t) i ()| ≤ 4
      have hh := (hact t (by simpa only [horizon,NNReal.coe_add,add_assoc] using ht) i).2
      change 0 ≤ mindTrace (R.state t) i () ∧ mindTrace (R.state t) i () ≤ C.J.X at hh
      rw [abs_of_nonneg hh.1]
      exact hh.2.trans hX
  · intro t ht
    exact hpulse t (by simpa only [horizon,NNReal.coe_add,add_assoc] using ht)
  · intro i
    have hh := hread C.J.H ⟨C.J.H.coe_nonneg,le_rfl⟩ i
    simpa only [E,experiment,W,horizon,error,NNReal.coe_add,TrainingRead.delta] using hh
  · intro t ht i j
    simpa only [E,experiment,W,matrixError,TrainingRead.delta,
      NNReal.coe_add,add_assoc] using
      hmove t (by simpa only [horizon,NNReal.coe_add,add_assoc] using ht) i j
  · intro t ht i
    exact hnew t (by simpa only [horizon,NNReal.coe_add,add_assoc] using ht) i
  · intro t ht i j
    exact hwriter t (by simpa only [horizon,NNReal.coe_add,add_assoc] using ht) i j
  · intro t ht i
    exact (hact t (by simpa only [horizon,NNReal.coe_add,add_assoc] using ht) i).1
  · exact hpast

end
end MindFormal.A695LogicPaper.WideRead
