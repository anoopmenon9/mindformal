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
local instance NativePriceBands_groundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ} {T :
  Type u_2}
    {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ :=
  E.ground.probability

set_option maxHeartbeats 2000000 in
-- Elaborating every represented price and its dependent controls requires this budget.
/-- Full native application: the larger elaboration budget checks the complete dependent family. -/
theorem NativePriceBands :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (grid : Finset ℝ) (E : (caseArg : (Bool × {p : ℝ // p
    ∈ grid})) → StateExperiment Ω N n T Λ J)
  {H : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → NNReal} (_hH : ∀ (caseArg : (Bool × {p : ℝ // p ∈
    grid})), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), MeasureTheory.StronglyAdapted (E
    caseArg).ground.filtration fun t z => (y caseArg z) t)
  (g : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω), IntervalIntegrable (g caseArg z)
    MeasureTheory.volume 0 ↑(H caseArg))
  (v defect : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)),
    MindState (Fin N) n T Λ))
  (f :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → NNReal) (b Q : (caseArg : (Bool × {p : ℝ
    // p ∈ grid})) → (a : CoordinateIndex (Fin N) n T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ℝ} (_hL : ∀
    (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ L caseArg)
  (_he : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool
    × {p : ℝ // p ∈ grid})), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q
    caseArg c)
  (_hb : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b
    caseArg c)
  (_hpos : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q
    caseArg c ≠ 0), 0 < b caseArg c)
  (cap : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × {p : ℝ //
    p ∈ grid})), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), 1 - epsilon caseArg ≤ (E
    caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex
      (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))),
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H
      caseArg))) (x : MindState (Fin N) n T Λ)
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (t : NNReal), PhysicalMindState ((y
    caseArg z) t))
  (c : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Bool) (query : (caseArg : (Bool × {p : ℝ // p ∈
    grid})) → ℕ)
  (guardMod scoreMod : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈
      Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈
      Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg :
    (Bool × {p : ℝ // p ∈ grid})) → (a : Ω) → (a : ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg) (t : ℝ)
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k <
      query caseArg) (t : ℝ)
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
  (release : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ↑(HorizonTime ↑(H caseArg))) (good money :
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) → Fin N)
  (_hne : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})), good caseArg ≠ money caseArg)
  (_initial : ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (_a : query caseArg = 0), (release caseArg
    : ℝ) = 0)
  (_after :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (_a : query caseArg ≠
      0),
      lo caseArg z (query caseArg - 1) = hi caseArg z (query caseArg - 1) ∧
        hi caseArg z (query caseArg - 1) + ((E caseArg).supportHistory z).pause (c caseArg) =
          (release caseArg : ℝ))
  (_qGuard :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg) (j : Fin N) (_a : j ≠
      good caseArg) (_a : j ≠ money caseArg),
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
    (caseArg : (Bool × {p : ℝ // p ∈ grid})) →
      (a : J) → ↥(MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (release caseArg :
        ℝ)))))
  (mean : (caseArg : (Bool × {p : ℝ // p ∈ grid})) → ℝ) (_hvariance : ∀ (caseArg : (Bool × {p : ℝ //
    p ∈ grid})), 0 < ∑ j, ‖fdet caseArg j‖ ^ 2)
  (_read_at_release :
    ∀ (caseArg : (Bool × {p : ℝ // p ∈ grid})) (z : Ω) (_a : z ∈ cap caseArg),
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
  (p0 slope : ℝ) (dx : Bool → ℝ) (ell : T → Fin n → ℝ)
  (forecast : Bool → T → Fin n → ℝ) (spread : Bool → ℝ)
  (_hs : 0 < slope) (_hv : ∀ o, 0 < spread o)
  (_hspread : ∀ q, Real.sqrt (∑ j, ‖fdet q j‖ ^ 2) = spread q.1)
  (_hmean : ∀ q, mean q = dx q.1 + ∑ a, ∑ d, ell a d * forecast q.1 a d -
    slope*((q.2 : ℝ)-p0))
  (_failure_half : ∀ q, min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j)) < 1/2),
  let prob := fun q ↦ (E q).ground.μ.real
    {z | ((E q).supportRecord (H q) (c q) (query q) z).2 = Sum.inl (good q)}
  let error := fun q ↦ (scoreMod q (good q) + scoreMod q (money q)) *
    transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q)
  let failure := fun q ↦ min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j))
  let intercept := fun o ↦ dx o + ∑ a, ∑ d, ell a d * forecast o a d
  let cutoff := fun o ↦ affinePriceZero p0 (intercept o) slope
  let radius := fun q ↦ (error q + spread q.1 * normalQuantile (1/2+failure q))/slope
  (∀ q, max 0 (normalCDF ((mean q-error q)/spread q.1)-failure q) ≤ prob q ∧
    prob q ≤ min 1 (normalCDF ((mean q+error q)/spread q.1)+failure q)) ∧
  (∀ o (p : {p : ℝ // p ∈ grid}), prob (o,p) = 1/2 → |(p : ℝ)-cutoff o| ≤ radius (o,p)) ∧
  (∀ owned nonowned reportedOwned reportedNonowned ownedWidth nonownedWidth,
    prob (true,owned) = 1/2 → prob (false,nonowned) = 1/2 →
    |reportedOwned-(owned : ℝ)| ≤ ownedWidth → |reportedNonowned-(nonowned : ℝ)| ≤ nonownedWidth →
    |(reportedOwned-reportedNonowned) -
      ((dx true-dx false) + ∑ a, ∑ d, ell a d *
        (forecast true a d-forecast false a d))/slope| ≤
      radius (true,owned)+radius (false,nonowned)+ownedWidth+nonownedWidth) ∧
  (∀ owned nonowned,
    prob (true,owned) = 1/2 → prob (false,nonowned) = 1/2 →
    radius (true,owned)+radius (false,nonowned) < cutoff true-cutoff false → nonowned < owned) := by
  intro Ω _ N n T Λ J _ _ _ grid E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys c query guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies dominates release good money hne initial after qGuard qOthers
    fdet mean hvariance read_at_release p0 slope dx ell forecast spread hs hv hspread hmean
    failure_half
  have reads := @family_full_native_gaussian_read Ω _ N n T Λ J _ _ _ (Bool × {p : ℝ // p ∈ grid}) E
    H hH y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb
    hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c
    query guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies
    dominates release good money hne initial after qGuard qOthers fdet mean hvariance
    read_at_release
  dsimp only
  let prob := fun q ↦ (E q).ground.μ.real
    {z | ((E q).supportRecord (H q) (c q) (query q) z).2 = Sum.inl (good q)}
  let error := fun q ↦ (scoreMod q (good q) + scoreMod q (money q)) *
    transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q)
  let failure := fun q ↦ min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j))
  let intercept := fun o ↦ dx o + ∑ a, ∑ d, ell a d * forecast o a d
  let cutoff := fun o ↦ affinePriceZero p0 (intercept o) slope
  let radius := fun q ↦ (error q + spread q.1 * normalQuantile (1/2+failure q))/slope
  have hep (q : Bool × {p : ℝ // p ∈ grid}) : 0 ≤ failure q := by
    have heps : 0 ≤ epsilon q := by
      have hp := measureReal_le_one (μ := (E q).ground.μ) (s := cap q)
      linarith [hcap q]
    apply le_min (by norm_num)
    apply add_nonneg heps
    apply Finset.sum_nonneg
    intro j _
    unfold bracketPrice
    split_ifs <;> positivity
  have band (o : Bool) (p : {p : ℝ // p ∈ grid}) (crossing : prob (o,p) = 1/2) :
      |(p : ℝ)-cutoff o| ≤ radius (o,p) := by
    have bounds := (reads (o,p)).1
    have lower := (le_max_right _ _).trans bounds.1
    have upper := bounds.2.trans (min_le_right _ _)
    rw [hspread, hmean] at lower upper
    exact median_crossing_band hs (hv o) (hep (o,p))
      (failure_half (o,p)) lower upper crossing
  have gap : cutoff true-cutoff false =
      ((dx true-dx false) + ∑ a, ∑ d, ell a d *
        (forecast true a d-forecast false a d))/slope := by
    rw [show cutoff true-cutoff false = (intercept true-intercept false)/slope from
      affine_price_gap p0 _ _ slope]
    congr 1
    dsimp only [intercept]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨?_,band,?_,?_⟩
  · intro q
    simpa only [hspread] using (reads q).1
  · intro owned nonowned reportedOwned reportedNonowned ownedWidth nonownedWidth hcown hcnon hwo hwn
    have hb := paired_read_error (band true owned hcown) (band false nonowned hcnon)
    have hg := paired_read_error hwo hwn
    have h := (abs_sub (reportedOwned-reportedNonowned-((owned : ℝ)-(nonowned : ℝ)))
      (-(owned-nonowned-(cutoff true-cutoff false)))).trans
        (add_le_add hg (by simpa only [abs_neg] using hb))
    rw [← gap]
    convert h using 1 <;> ring
  · intro owned nonowned hcown hcnon margin
    have h := paired_read_error (band true owned hcown) (band false nonowned hcnon)
    have hl := (abs_le.mp h).1
    change (nonowned : ℝ) < (owned : ℝ)
    linarith

end
end MindFormal.Transactions
