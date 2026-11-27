import MindFormal.Chapters.Ch16.RecordLearning
import MindFormal.Chapters.Ch15.ConsequenceWindows
set_option linter.style.header false
namespace MindFormal.MarketLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open Transactions
universe u_1 u_2 u_3 u_4
local instance bothCluesProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- The two clue contexts retain all dependent prefix controls.
/-- The same received joint table determines both clue means. Under (1.6)
and complete margins both actual continuations follow the recorded direction. -/
theorem history_following_both_clues :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
  (chosen : Fin N)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t z
    => (y caseArg z) t)
  (g : (caseArg : Bool) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Bool) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Bool) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Bool) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n T
    Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Bool) → ℝ} (_hL : ∀ (caseArg : Bool), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Bool), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Bool), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Bool), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Bool) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Bool) → Set Ω) (_hcapm : ∀ (caseArg : Bool), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Bool), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg),
      IntervalIntegrable
        (fun s =>
          ‖assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖)
        MeasureTheory.volume 0 ↑(H caseArg))
  (_hmode :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ∫ (s : ℝ) in 0..↑t,
          ‖assembledDrift ((E caseArg).supportHistory z).data
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput s)
                ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode s)
                ((ContinuousMap.IccExtend (NNReal.coe_nonneg (H caseArg))
                    (Transactions.referenceRestriction (H caseArg) (y caseArg z)))
                  s) -
              g caseArg z s‖ ≤
        mode caseArg)
  (_hlip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
      MindState (Fin N) n T Λ)
      (_a : PhysicalMindState x)
      (_a : ‖x - (Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖ ≤ ↑(clearance
        caseArg)),
      ‖assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t) x -
            assembledDrift ((E caseArg).supportHistory z).data
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledInput ↑t)
              ((((E caseArg).supportHistory z).toFinite (H caseArg)).coupledMode ↑t)
              ((Transactions.referenceRestriction (H caseArg) (y caseArg z)) t)‖ ≤
        L caseArg * ‖x - (Transactions.referenceRestriction (H caseArg) (y caseArg z)) t‖)
  (_hclose :
    ∀ (caseArg : Bool),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : Bool) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (c : (caseArg : Bool) → Bool) (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool) →
    (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ)
  (_htimes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            (c caseArg)) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards (c caseArg)) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg chosen *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            chosen)
  {R O : Type*} [_outcomes : Fintype O]
  (weight : R → Bool → O → ℝ) (redemption : O → ℝ) (record : R)
  (_nonnegative : ∀ clue o, 0 ≤ weight record clue o)
  (_observed : ∀ clue, 0 < ∑ o, weight record clue o)
  (price scale : ℝ) (_scale : 0 < scale) (tradeCode : Fin N → Fin 3)
  (buy : Bool) (_code : tradeCode chosen = if buy then 0 else 1)
  (_criterion : if buy then price < min (clueMean weight redemption record false)
      (clueMean weight redemption record true)
    else max (clueMean weight redemption record false)
      (clueMean weight redemption record true) < price)
  (offset : Bool → Ω → ℕ → ℝ → ℝ)
  (_onWindow : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k),
    guardMod o chosen * transactionError (H o) (L o) (entering o) ‖b o‖
      (mode o) (comparison o) ≤ ((E o).supportHistory z).reads.guards (c o)
        ⟨y o z t.toNNReal, hyphys o z _⟩ chosen)
  (_calibrated : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k), ∀ j,
    ((E o).supportHistory z).reads.scores (c o) ⟨y o z t.toNNReal, hyphys o z _⟩ j =
      offset o z k t + (fun clue j ↦ if tradeCode j = 0 then scale * (clueMean weight redemption
        record clue - price)
      else if tradeCode j = 1 then -scale * (clueMean weight redemption record clue - price)
      else 0) o j)
  (_gap : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ j, j ≠ chosen →
    (scoreMod o j + scoreMod o chosen) *
      transactionError (H o) (L o) (entering o) ‖b o‖ (mode o) (comparison o) <
        (fun clue j ↦ if tradeCode j = 0 then scale * (clueMean weight redemption record clue -
          price)
      else if tradeCode j = 1 then -scale * (clueMean weight redemption record clue - price)
      else 0) o chosen - (fun clue j ↦ if tradeCode j = 0 then scale * (clueMean weight
        redemption record clue - price)
      else if tradeCode j = 1 then -scale * (clueMean weight redemption record clue - price)
      else 0) o j),
  (∀ clue, 0 < (fun clue j ↦ if tradeCode j = 0 then scale * (clueMean weight redemption record
    clue - price)
      else if tradeCode j = 1 then -scale * (clueMean weight redemption record clue - price)
      else 0) clue chosen) ∧
  ∀ clue, ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap clue ∧
    1 - min 1 (epsilon clue + ∑ j, bracketPrice (b clue j) (Q clue j)) ≤
      (E clue).ground.μ.real good ∧
    ∀ z ∈ good, ∀ k ≤ K clue, ∃ t ∈ Icc (lo clue z k) (hi clue z k),
      (E clue).supportRecord (H clue) (c clue) k z = (t,Sum.inl chosen) := by
  intro Ω _ N n T Λ J _ _ _ E chosen H hH y hadapt g hg v defect f clearance b Q
    L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href
    hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm
    guardLip scoreLip lo hi htimes hreleases before qualifies R O _ weight redemption record
    nonnegative observed price scale hscale tradeCode buy code criterion offset onWindow
      calibrated gap
  constructor
  · intro clue
    have tests := two_clue_criterion (clueMean weight redemption record) price hscale
    cases buy
    · have sign := tests.2.mpr criterion clue
      simpa [code] using sign
    · have sign := tests.1.mpr criterion clue
      simpa [code] using sign
  · intro o
    exact Transactions.consequence_native_prefix (E o) (hH o) (y o) (hadapt o)
      (g o) (hg o) (v o) (defect o) (f o) (clearance o) (b o) (Q o) (hL o) (he o) (hm o)
      (hc o) (hQ o) (hb o) (hpos o) (cap o) (hcapm o) (hcap o) (budget o) (href o)
      (hrefdriver o) (hdefect o) (hstart o) (hmodes o) (hmode o) (hlip o) (hclose o)
      (hyphys o) (c o) (K o) (guardMod o) (scoreMod o) (hgm o) (hsm o) (guardLip o)
      (scoreLip o) (lo o) (hi o) (fun _ _ ↦ chosen) (htimes o)
      (hreleases o) (before o) (qualifies o) (fun _ _ j ↦ (fun clue j ↦ if tradeCode j = 0 then
        scale * (clueMean weight redemption record clue - price)
      else if tradeCode j = 1 then -scale * (clueMean weight redemption record clue - price)
      else 0) o j)
      (offset o) (onWindow o) (calibrated o) (gap o)

end
end MindFormal.MarketLearning
