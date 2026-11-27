import MindFormal.Chapters.Ch15.NativeFamilyProbabilities
import MindFormal.Chapters.Ch15.ForecastAttenuation
set_option linter.style.header false
namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal
universe u_1 u_2 u_3 u_4 u_5
local instance ExperienceNativeWrites_groundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
  {T : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ :=
  E.ground.probability

set_option maxHeartbeats 2000000 in
-- The complete dependent comparison family needs this elaboration budget.
/-- Four complete histories, their separate durations and money slopes, and native window bills. -/
theorem experience_full_native_writes :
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
  (c : (caseArg : (Bool × Bool)) → Bool) (K : (caseArg : (Bool × Bool)) → ℕ) (guardMod scoreMod :
    (caseArg : (Bool × Bool)) → (a : Fin N) → ℝ)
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
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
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
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × Bool)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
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
  (ell : T → Fin n → ℝ) (target alternative : Fin N) (slope : Bool → ℝ)
  (_hslope : ∀ level, 0 < slope level),
  let G := fun q z ↦ (E q).supportHistory z
  let score := fun q z ↦ ownershipScore (G q z) ell target alternative (H q)
  let sum := fun level z ↦
    ((G (level,true) z).x (H (level,true)) target-
        (G (level,true) z).x (H (level,true)) alternative) -
      ((G (level,false) z).x (H (level,false)) target-
        (G (level,false) z).x (H (level,false)) alternative) +
      (enteringContrast (G (level,true) z) ell target alternative-
        enteringContrast (G (level,false) z) ell target alternative) +
      (ownershipWrite (G (level,true) z) ell target alternative (H (level,true))-
        ownershipWrite (G (level,false) z) ell target alternative (H (level,false)))
  let prob := fun q ↦ (E q).ground.μ.real
    {z | ((E q).supportRecord (H q) (c q) (K q) z).2 = Sum.inl target}
  let ref := fun q ↦ (E q).ground.μ.real {z | winner q z (K q) = target}
  let failure := fun q ↦ min 1 (epsilon q + ∑ j, bracketPrice (b q j) (Q q j))
  (∀ level z, score (level,true) z-score (level,false) z = sum level z +
      (ownershipNoise (G (level,true) z) ell target alternative (H (level,true))-
        ownershipNoise (G (level,false) z) ell target alternative (H (level,false)))) ∧
  (∀ z, sum true z/slope true-sum false z/slope false =
    (slope false*(sum true z-sum false z)-sum false z*(slope true-slope false)) /
      (slope false*slope true)) ∧
  (∀ z, slope false*(sum true z-sum false z)-sum false z*(slope true-slope false) < 0 →
    sum true z/slope true < sum false z/slope false) ∧
  (∀ level, |(prob (level,true)-prob (level,false))-(ref (level,true)-ref (level,false))| ≤
    failure (level,true)+failure (level,false)) ∧
  (failure (false,true)+failure (false,false)+failure (true,true)+failure (true,false) <
    (ref (false,true)-ref (false,false))-(ref (true,true)-ref (true,false)) →
      prob (true,true)-prob (true,false) < prob (false,true)-prob (false,false)) := by
  intro Ω _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison
    epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode
    hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases
    before qualifies dominates ell target alternative slope hslope
  have reads := @full_family_mark_probabilities Ω _ N n T Λ J _ _ _ (Bool × Bool) E H hH y hadapt g
    hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm
    hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K guardMod scoreMod
    hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates (fun _ ↦
    target)
  dsimp only
  let G := fun q z ↦ (E q).supportHistory z
  let sum := fun level z ↦
    ((G (level,true) z).x (H (level,true)) target-
        (G (level,true) z).x (H (level,true)) alternative) -
      ((G (level,false) z).x (H (level,false)) target-
        (G (level,false) z).x (H (level,false)) alternative) +
      (enteringContrast (G (level,true) z) ell target alternative-
        enteringContrast (G (level,false) z) ell target alternative) +
      (ownershipWrite (G (level,true) z) ell target alternative (H (level,true))-
        ownershipWrite (G (level,false) z) ell target alternative (H (level,false)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro level z
    rw [ownership_score_accounting _ _ _ _ (H (level,true)).coe_nonneg,
      ownership_score_accounting _ _ _ _ (H (level,false)).coe_nonneg]
    ring
  · intro z
    exact changing_money_scale (hslope false).ne' (hslope true).ne'
  · intro z margin
    have h := changing_money_scale (oldSum := sum false z) (newSum := sum true z)
      (hslope false).ne' (hslope true).ne'
    have hn : (slope false*(sum true z-sum false z)-sum false z*(slope true-slope false)) /
        (slope false*slope true) < 0 := div_neg_of_neg_of_pos margin
          (mul_pos (hslope false) (hslope true))
    exact sub_neg.mp (h.symm ▸ hn)
  · intro level
    exact paired_read_error (reads (level,true)) (reads (level,false))
  · intro margin
    have ho := (abs_le.mp (paired_read_error (reads (false,true)) (reads (false,false)))).1
    have hn := (abs_le.mp (paired_read_error (reads (true,true)) (reads (true,false)))).2
    linarith

end
end MindFormal.Transactions
