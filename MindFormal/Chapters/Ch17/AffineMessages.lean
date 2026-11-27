import MindFormal.Chapters.Ch15.FamilyReads
import MindFormal.Chapters.Ch17.RecordMeans
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.MessageNative
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators ENNReal
universe u_1 u_2 u_3 u_4 u_5
local instance groundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- The complete dependent reference and native prefix need this elaboration budget.
/-- The source's affine support/return calibration and complete prefix margins
imply every original native mark and its clock on the mind's own noise. The
score-dominance certificate is derived by subtraction, never supplied. -/
theorem affine_prefix :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Cases : Type u_5) (E : (caseArg : Cases) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Cases) → NNReal} (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Cases) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : Cases) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Cases) → NNReal) (b Q : (caseArg : Cases) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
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
    ∀ (caseArg : Cases),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : Cases) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (c : (caseArg : Cases) → Bool) (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Cases) → (a : Ω) → (a :
    ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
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
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q (winner q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards (c q))
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ (winner q z k))
  (support : Cases → Ω → ℝ → Fin N → ℝ)
  (utility : Cases → Ω → ℕ → Fin N → ℝ)
  (offset : Cases → Ω → ℝ → ℝ) (chi valueError : Cases → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores (c q))
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        (support q z t j + chi q * utility q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ winner q z k),
      support q z t j - support q z t (winner q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q (winner q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      chi q * (utility q z k (winner q z k) - utility q z k j)),
  ∀ caseArg : Cases,
  ∃ good,
    MeasurableSet good ∧
      good ⊆ cap caseArg ∧
        1 - min 1 (epsilon caseArg + ∑ j, Transactions.bracketPrice (b caseArg j) (Q caseArg j)) ≤
            (E caseArg).ground.μ.real good ∧
          ∀ (z : Ω) (_a : z ∈ good) (k : ℕ) (_a : k ≤ K caseArg),
            ∃ t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k),
              (E caseArg).supportRecord (H caseArg) (c caseArg) k z = (t, Sum.inl (winner caseArg z
                k)) := by
  intro Ω _ N n T Λ J _ _ _ Cases E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies windowGuard support utility offset chi valueError calibration advantage
  apply @Transactions.family_full_native_prefix Ω _ N n T Λ J _ _ _ Cases E H hH
    y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb
    hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys
    c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies
  intro q z hz k hk t ht j hj
  refine ⟨windowGuard q z hz k hk t ht, ?_⟩
  have hw := abs_le.mp (calibration q z hz k hk t ht (winner q z k))
  have hjc := abs_le.mp (calibration q z hz k hk t ht j)
  have hm := advantage q z hz k hk t ht j hj
  linarith [hw.1, hjc.2]

end
end MindFormal.MessageNative
