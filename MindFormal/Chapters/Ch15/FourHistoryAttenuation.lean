import MindFormal.Chapters.Ch15.FamilyReads
import MindFormal.Chapters.Ch15.ReadBills
import MindFormal.Chapters.Ch15.ForecastAttenuation
import MindFormal.Chapters.Ch15.EventError
import MindFormal.Chapters.Ch15.NormalQuantile
set_option linter.style.header false
namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal
universe u_1 u_2 u_3 u_4 u_5
local instance FourHistoryAttenuation_groundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ :=
  E.ground.probability

set_option maxHeartbeats 2000000 in
-- Elaborating all four histories and their dependent controls requires this budget.
/-- Full native application: the larger elaboration budget checks the complete dependent family. -/
theorem FourHistoryAttenuation :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : (Bool × Bool)) → StateExperiment Ω N n
    T Λ J)
  {H : (caseArg : (Bool × Bool)) → NNReal} (_hH : ∀ (caseArg : (Bool × Bool)), H caseArg ≤ (E
    caseArg).horizon)
  (y : (caseArg : (Bool × Bool)) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : (Bool × Bool)), MeasureTheory.StronglyAdapted (E
    caseArg).ground.filtration fun t z => (y caseArg z) t)
  (g : (caseArg : (Bool × Bool)) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : (Bool × Bool)) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0
    ↑(H caseArg))
  (v defect : (caseArg : (Bool × Bool)) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N)
    n T Λ))
  (f :
    (caseArg : (Bool × Bool)) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × Bool)) → NNReal) (b Q : (caseArg : (Bool × Bool)) → (a :
    CoordinateIndex (Fin N) n T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × Bool)) → ℝ} (_hL : ∀ (caseArg : (Bool ×
    Bool)), 0 ≤ L caseArg)
  (_he : ∀ (caseArg : (Bool × Bool)), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool × Bool)), 0 ≤
    mode caseArg)
  (_hc : ∀ (caseArg : (Bool × Bool)), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × Bool)) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : (Bool × Bool)) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : (Bool × Bool)) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0
    < b caseArg c)
  (cap : (caseArg : (Bool × Bool)) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × Bool)), MeasurableSet
    (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × Bool)), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap
    caseArg))
  (_budget :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x
      : MindState (Fin N) n T Λ)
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
    ∀ (caseArg : (Bool × Bool)),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : (Bool × Bool)) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (c : (caseArg : (Bool × Bool)) → Bool) (query : (caseArg : (Bool × Bool)) → ℕ)
  (guardMod scoreMod : (caseArg : (Bool × Bool)) → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × Bool)) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × Bool)) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H
      caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H
      caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × Bool)) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : (Bool × Bool)) →
    (a : Ω) → (a : ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg) (t :
      ℝ)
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
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k < query caseArg) (t :
      ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin N) (_a : j ≠ winner caseArg z
        k),
      guardMod caseArg (winner caseArg z k) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
            scoreMod caseArg j *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg))
  (release : (caseArg : (Bool × Bool)) → ↑(HorizonTime ↑(H caseArg))) (good money : (caseArg : (Bool
    × Bool)) → Fin N)
  (_hne : ∀ (caseArg : (Bool × Bool)), good caseArg ≠ money caseArg)
  (_initial : ∀ (caseArg : (Bool × Bool)) (_a : query caseArg = 0), (release caseArg : ℝ) = 0)
  (_after :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (_a : query caseArg ≠ 0),
      lo caseArg z (query caseArg - 1) = hi caseArg z (query caseArg - 1) ∧
        hi caseArg z (query caseArg - 1) + ((E caseArg).supportHistory z).pause (c caseArg) =
          (release caseArg : ℝ))
  (_qGuard :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg),
      guardMod caseArg (good caseArg) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (good caseArg) ∧
        guardMod caseArg (money caseArg) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (money caseArg))
  (_qOthers :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (j : Fin N) (_a : j ≠ good caseArg)
      (_a : j ≠ money caseArg),
      (((E caseArg).supportHistory z).reads.guards (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (fdet :
    (caseArg : (Bool × Bool)) →
      (a : J) → ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (release caseArg :
        ℝ)))))
  (mean : (caseArg : (Bool × Bool)) → ℝ) (_hvariance : ∀ (caseArg : (Bool × Bool)), 0 < ∑ j, ‖fdet
    caseArg j‖ ^ 2)
  (_read_at_release :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg),
      (((E caseArg).supportHistory z).reads.scores (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (good caseArg) -
          (((E caseArg).supportHistory z).reads.scores (c caseArg))
            ⟨(y caseArg z) ⟨(release caseArg : ℝ), (release caseArg).property.left⟩,
              hyphys caseArg z ⟨(release caseArg : ℝ), (release caseArg).property.left⟩⟩
            (money caseArg) =
        Transactions.deterministicReference (E caseArg) ⟨(release caseArg : ℝ), (release
          caseArg).property.left⟩
          (mean caseArg) (fdet caseArg) z)
  (baseline spread duration : ℝ) (amount rate : T × Fin n → ℝ) (count : ℕ)
  (_hs : 0 < spread) (_hd : 0 < duration)
  (_ha : ∀ a, 0 ≤ amount a) (_hr : ∀ a, 0 < rate a) (_hp : ∃ a, 0 < amount a)
  (_hspread : ∀ q, Real.sqrt (∑ j, ‖fdet q j‖ ^ 2) = spread)
  (_hmean : ∀ q, mean q = baseline + (if q.2 then 1 else -1) *
    remainingPremium amount rate duration (if q.1 then count+1 else count)),
  let prob := fun q ↦ (E q).ground.μ.real
    {z | ((E q).supportRecord (H q) (c q) (query q) z).2 = Sum.inl (good q)}
  let error := fun q ↦ (scoreMod q (good q) + scoreMod q (money q)) *
    transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q)
  let failure := fun q ↦ min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j))
  let bill := fun q ↦ gaussianMarkBill (mean q) spread (error q) (failure q)
  let oldPremium := remainingPremium amount rate duration count
  let newPremium := remainingPremium amount rate duration (count+1)
  (∀ level, |(prob (level,true)-prob (level,false)) -
      exchangeRead baseline spread (if level then newPremium else oldPremium)| ≤
        bill (level,true)+bill (level,false)) ∧
  exchangeRead baseline spread newPremium < exchangeRead baseline spread oldPremium ∧
  (bill (false,true)+bill (false,false)+bill (true,true)+bill (true,false) <
      exchangeRead baseline spread oldPremium - exchangeRead baseline spread newPremium →
    prob (true,true)-prob (true,false) < prob (false,true)-prob (false,false)) := by
  intro Ω _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison
    epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode
    hlip hclose hyphys c query guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes
    hreleases before qualifies dominates release good money hne initial after qGuard qOthers fdet
    mean hvariance read_at_release baseline spread duration amount rate count hs hd ha hr hp hspread
    hmean
  have reads := @family_full_native_gaussian_read Ω _ N n T Λ J _ _ _ (Bool × Bool) E H hH y hadapt
    g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap
    hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c query
    guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies
    dominates release good money hne initial after qGuard qOthers fdet mean hvariance
    read_at_release
  dsimp only
  let prob := fun q ↦ (E q).ground.μ.real
    {z | ((E q).supportRecord (H q) (c q) (query q) z).2 = Sum.inl (good q)}
  let error := fun q ↦ (scoreMod q (good q) + scoreMod q (money q)) *
    transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q)
  let failure := fun q ↦ min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j))
  let bill := fun q ↦ gaussianMarkBill (mean q) spread (error q) (failure q)
  have per (q : Bool × Bool) : |prob q-normalCDF (mean q/spread)| ≤ bill q := by
    simpa only [prob, bill, error, failure, gaussianMarkBill, hspread q, neg_mul] using (reads q).2
  have pair (level : Bool) : |(prob (level,true)-prob (level,false)) -
      exchangeRead baseline spread
        (remainingPremium amount rate duration (if level then count+1 else count))| ≤
      bill (level,true)+bill (level,false) := by
    have h := paired_read_error (per (level,true)) (per (level,false))
    simpa [exchangeRead, hmean, sub_eq_add_neg] using h
  have hprem := (remaining_premium_shrinks amount rate hd ha hr hp count).2
  refine ⟨?_, exchange_read_strictMono baseline hs hprem, ?_⟩
  · intro level
    cases level with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte] using pair false
    | true => simpa only [↓reduceIte] using pair true
  · intro margin
    exact (exchange_attenuation_error hs hprem (pair false) (pair true) (by simpa only [add_assoc]
      using margin)).1

end
end MindFormal.Transactions
