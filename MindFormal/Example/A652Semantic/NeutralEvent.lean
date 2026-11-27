import MindFormal.Example.A652Semantic.WordProgram
import MindFormal.Example.A652Semantic.LiveFields
import MindFormal.Example.A617Judgment.EpisodeRandomVectorRestEvent

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def trialHorizon (C : PairTraining) : ℝ≥0 := C.T+C.J.Lq+C.J.H
def episodeCap (C : PairTraining) : ℕ := Nat.ceil (C.T:ℝ)+1

theorem episodeCap_large (C : PairTraining) : (C.T:ℝ) < episodeCap C := by
  exact (Nat.le_ceil (C.T:ℝ)).trans_lt (by
    change (Nat.ceil (C.T:ℝ):ℝ) < (Nat.ceil (C.T:ℝ)+1:ℕ)
    exact_mod_cast Nat.lt_succ_self (Nat.ceil (C.T:ℝ)))

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 1000001
      (pairedGenerator.markLaw 1000001 (by norm_num) paired_rate_cap))

def neutralWorld (A : BankChoice) (w : Word) : ConstructedWorld (mind A.C.P) B :=
  wordWorld B 1000001 _ clock A.C.P A.C.D.U_pos.le (episodeCap A.C) A.C.T
    (show 0 < (A.C.T:ℝ) from A.C.T_pos) (episodeCap_large A.C) 0 w

def neutralExperiment (A : BankChoice) (w : Word) :=
  experimentWorld A.C.P B hB (trialHorizon A.C) (neutralWorld B clock A w)

theorem neutral_input (A : BankChoice) (w : Word) (ω : Ω)
    (hg : (neutralExperiment B hB clock A w).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((neutralExperiment B hB clock A w).supportHistory ω).input t =
      wordInput B 1000001 _ clock A.C.D.U (episodeCap A.C) A.C.T 0 w ω t := by
  let E := neutralExperiment B hB clock A w
  let R := E.supportHistory ω
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht,by simp [Real.coe_toNNReal _ ht]⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0)=_
  rw [ite_eq_left hg]
  rfl

/-- The event is constructed from finite Poisson occupation and original
Brownian excursions. Its bank, continuing writers, whole-history raw noise,
quiet neutral modes, all-time core box and fixed-point read are conclusions. -/
theorem neutral_event (A : BankChoice) (w : Word) :
    let C := A.C
    let E := neutralExperiment B hB clock A w
    ∃ S : Set Ω, MeasurableSet S ∧ 1-C.price 1000001 ≤ B.μ.real S ∧
      ∀ ω ∈ S, E.own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock.sample ω) ∧
        (∀ t ∈ Icc (0:ℝ) C.T,∀ i j,|mindRelation ((E.supportHistory ω).state t) i j| < C.D.Kw) ∧
        (∀ t ∈ Icc (0:ℝ) (trialHorizon C),∀ i,
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ C.D.bx+C.J.bq) ∧
        (∀ t ∈ Icc (0:ℝ) (trialHorizon C),‖coreState ((E.supportHistory ω).state t)‖ ≤ 4) ∧
        (∀ t ∈ Icc (0:ℝ) (trialHorizon C),(E.supportHistory ω).pulse t=0) ∧
        (∃ z : Fin 4 → ℝ, A617Judgment.VectorQuery.field readSigma readOffset C.G
          (display (wordSet w)) z=z ∧ (∀ i,0 ≤ z i ∧ z i ≤ 1-readOffset) ∧
          ∀ i,|mindActivity ((E.supportHistory ω).state (trialHorizon C)) i-z i| ≤
            readError C) := by
  intro C E
  let W := neutralWorld B clock A w
  let := B.probability
  have hσ : C.P.activity.σ=readSigma := A.sigma
  have hgbar : C.P.activity.g=readOffset := A.offset
  have hK : C.D.Kw=3 := A.training_relation
  have hK1 : C.J.K1=4 := A.relation_cap
  have hX : C.J.X=3/2 := A.activity_cap
  have hL : C.J.Lq=1 := A.preparation
  have hH : C.J.H=1 := A.read_duration
  have hM : C.J.M=2 := A.matrix_bound
  have hTH : C.T ≤ trialHorizon C :=
    (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ C.J.Lq from zero_le)).trans
      (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ C.J.H from zero_le))
  obtain ⟨S,hS,hpS,hacq⟩ := acquisition_event_world C.P B hB (trialHorizon C)
    pairedGenerator paired_irreducible (fun _ ↦ (1/4:ℝ)) paired_stationary
    (by norm_num [Fin.sum_univ_succ]) (fun _ ↦ by norm_num)
    1000001 (by norm_num) paired_rate_cap clock C.T C.T_pos hTH
    (episodeCap C) (episodeCap_large C) C.D W 0 (by
      intro ω hg hs t ht
      calc
        _ = wordInput B 1000001 _ clock C.D.U (episodeCap C) C.T 0 w ω t :=
          neutral_input B hB clock A w ω hg ht.1
        _ = _ := ?_
      dsimp only [wordInput]
      rw [ite_eq_left ht.2]
      unfold trainInput portSignal
      dsimp only
      simp only [Clock.stoppedWorld_eq_world (episodeCap C) C.T 0 (clock.sample ω) hs ht.2]
      funext i
      by_cases hi : Clock.world (clock.sample ω) (episodeCap C) 0 t=i
      · subst i; simp
      · simp [hi,Ne.symm hi])
  obtain ⟨Q,hQ,hpQ,hfuture⟩ := tube_event_from C.P B hB (trialHorizon C) W
    C.J.bq_pos C.J.bw_pos C.T (C.J.Lq+C.J.H) C.J.duration_pos
    (by simp only [trialHorizon,add_assoc,le_refl])
  have hpair := pair_event_mass B.μ S Q hS hQ hpS
    ((sub_le_sub_left (min_le_right 1 _) 1).trans hpQ)
  obtain ⟨V,hV,hVmass,hpoint⟩ := event_restrict_ae B.μ
    (fun s hs ↦ B.filtration.le 0 _ (hB s hs)) (S∩Q) (hS.inter hQ) _ hfuture
  refine ⟨V,hV,by rw [hVmass]; exact hpair,?_⟩
  intro ω hω
  obtain ⟨⟨hs,hq⟩,hf⟩ := hpoint ω hω
  obtain ⟨hg,hsimple,htrain,happrox,hpast,_⟩ := hacq ω hs
  obtain ⟨hnew,hwriter⟩ := hf hq
  let R := E.supportHistory ω
  have hDX : 0 ≤ C.D.X := by linarith [C.D.activity_cap,C.P.activity.g_lt_one,C.D.bx_pos]
  have hδ := acquisitionError_nonneg C.P pairedGenerator (fun _ ↦ (1/4:ℝ)) C.D.z
    C.D.U_pos.le C.D.amplitude_pos.le C.D.Kw_pos.le hDX C.D.bx_pos.le C.D.bw_pos.le
    C.D.input_clearance C.T.coe_nonneg
  have hG := learnedMatrix_bound C.P pairedGenerator paired_irreducible
    (fun _ ↦ (1/4:ℝ)) paired_stationary (by norm_num [Fin.sum_univ_succ])
    (fun _ ↦ by norm_num) C.D.amplitude_pos C.T.coe_nonneg
    1000001 (by norm_num) paired_rate_cap
  have hin (r : ℝ) (hr : 0 ≤ r) : R.input r=
      wordInput B 1000001 _ clock C.D.U (episodeCap C) C.T 0 w ω r :=
    neutral_input B hB clock A w ω hg hr
  have hdrive (r : ℝ) (hr : r ∈ Ioc (C.T:ℝ) (C.T+C.J.Lq+C.J.H)) (i : Fin 4) :
      R.input r i ≤ readSigma := by
    rw [hin r (C.T.coe_nonneg.trans hr.1.le)]
    simp only [wordInput,ite_apply,ite_eq_right (not_le.mpr hr.1)]
    exact (card_bounds C.T w r i).2
  have hquery (r : ℝ) (hr : r ∈ Ioc ((C.T:ℝ)+C.J.Lq) (C.T+C.J.Lq+C.J.H)) :
      R.input r=display (wordSet w) := by
    have hTr : (C.T:ℝ) < r := by linarith [hr.1,C.J.Lq.coe_nonneg]
    rw [hin r (C.T.coe_nonneg.trans hTr.le)]
    simp only [wordInput,ite_eq_right (not_le.mpr hTr)]
    apply card_final
    have hh : (C.J.Lq:ℝ)=1 := by exact_mod_cast A.preparation
    linarith [hr.1]
  have hclosed : learnedCeiling C.P pairedGenerator (fun _ ↦ (1/4:ℝ)) C.D.U+C.delta+
      C.P.m*(C.J.Lq+C.J.H)*PageReductions.Query.force (flat (N:=4) C.P)
        readSigma C.J.X C.J.K1+C.J.bw < C.J.K1 := by
    have hh := C.J.relation_cap
    dsimp only [continuationMatrixError] at hh
    rw [hσ] at hh
    simpa only [TrainingRead.delta,add_assoc] using hh
  obtain ⟨hcap,hpulse,hrelation,_⟩ := vector_continuation_caps C.P B hB
    (trialHorizon C) W ω C.T (C.J.Lq+C.J.H) (show 0 ≤ readSigma by norm_num [readSigma])
    C.D.bx_pos.le C.J.bq_pos.le C.J.bw_pos.le C.J.K1_pos.le
    C.J.activity_cap.le C.J.quiet_cap C.G hG (happrox C.T ⟨C.T.coe_nonneg,le_rfl⟩)
    hpast hnew hwriter
    (by intro r hr i; exact hdrive r (by simpa only [NNReal.coe_add,add_assoc] using hr) i)
    (by simpa only [NNReal.coe_add,TrainingRead.delta] using hclosed)
  obtain ⟨_,z,hz,hzb,hread⟩ := vector_rest_path_bounded_drive C.P B hB
    (trialHorizon C) W ω C.T (by norm_num [readSigma]) C.D.bx_pos.le hδ C.G
    (display (wordSet w)) C.J hG (happrox C.T ⟨C.T.coe_nonneg,le_rfl⟩) hpast
    (by simpa only [NNReal.coe_add,add_assoc] using hnew)
    (by simpa only [NNReal.coe_add,add_assoc] using hwriter) hdrive hquery hclosed
  refine ⟨hg,hsimple,htrain,?_,?_,?_,z,?_,?_,?_⟩
  · intro t ht i
    exact PageReductions.Flat.cumulative_bound
      (fun r ↦ R.driver r.toNNReal (.inr (.inl i))) C.T.coe_nonneg C.J.bq_pos.le
      (fun r hr ↦ hpast r hr i) (fun r hr ↦ by
        simpa [R,E,neutralExperiment,W] using hnew r hr i) t
      (by simpa only [trialHorizon,NNReal.coe_add,add_assoc] using ht)
  · intro t ht
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr
    rintro (⟨i,j⟩ | (i | i))
    · change |mindRelation (R.state t) i j| ≤ 4
      by_cases htT : t ≤ C.T
      · have hh := htrain t ⟨ht.1,htT⟩ i j
        rw [hK] at hh
        exact (show |mindRelation (R.state t) i j| < 3 from hh).le.trans (by norm_num)
      · have hh := hrelation t ⟨(not_le.mp htT).le,by
          simpa only [trialHorizon,NNReal.coe_add,add_assoc] using ht.2⟩ i j
        rw [hK1] at hh
        exact hh.le
    · change |mindActivity (R.state t) i| ≤ 4
      have hh := (hcap t (by simpa only [trialHorizon,NNReal.coe_add,add_assoc] using ht) i).1
      change 0 ≤ mindActivity (R.state t) i ∧ mindActivity (R.state t) i ≤ C.J.X at hh
      rw [abs_of_nonneg hh.1]
      have hx : C.J.X ≤ 4 := by rw [hX]; norm_num
      exact hh.2.trans hx
    · change |mindTrace (R.state t) i ()| ≤ 4
      have hh := (hcap t (by simpa only [trialHorizon,NNReal.coe_add,add_assoc] using ht) i).2
      change 0 ≤ mindTrace (R.state t) i () ∧ mindTrace (R.state t) i () ≤ C.J.X at hh
      rw [abs_of_nonneg hh.1]
      have hx : C.J.X ≤ 4 := by rw [hX]; norm_num
      exact hh.2.trans hx
  · intro t ht
    exact hpulse t (by simpa only [trialHorizon,NNReal.coe_add,add_assoc] using ht)
  · simpa only [hσ,hgbar] using hz
  · simpa only [hgbar] using hzb
  · intro i
    have hh := hread C.J.H ⟨C.J.H.coe_nonneg,le_rfl⟩ i
    change |mindActivity (R.state ((C.T:ℝ)+C.J.Lq+C.J.H)) i-z i| ≤ _ at hh
    convert hh using 1 <;>
      norm_num [trialHorizon,readError,hX,hL,hH,hM,hK1,hσ,TrainingRead.delta,
        PageReductions.Query.rate]
    rfl

end
end MindFormal.A652Semantic
