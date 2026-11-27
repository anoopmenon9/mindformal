import MindFormal.Chapters.Ch15.NativeFamilyProbabilities
import MindFormal.Chapters.Ch15.LinearContrast
set_option linter.style.header false
namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal
universe u_1 u_2 u_3 u_4 u_5
local instance PairedNativeWrites_groundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ} {T
  : Type u_2}
    {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ :=
  E.ground.probability

set_option maxHeartbeats 2000000 in
-- Elaborating both complete histories and their dependent controls requires this budget.
/-- Paired complete writes and original native marks; the larger budget elaborates both full
  histories. -/
theorem paired_full_native_writes :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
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
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Bool) → (a : Ω) → (a : ℕ)
    → Fin N)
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
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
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
  (ell : T → Fin n → ℝ) (target alternative : Fin N)
  (_measure_match : (E true).ground.μ = (E false).ground.μ),
  let prob := fun o ↦ (E o).ground.μ.real
    {z | ((E o).supportRecord (H o) (c o) (K o) z).2 = Sum.inl target}
  let reference := fun o ↦ (E o).ground.μ.real {z | winner o z (K o) = target}
  let failure := fun o ↦ min 1 (epsilon o + ∑ j, bracketPrice (b o j) (Q o j))
  (∀ _calibration : (∀ o z (x : PhysicalState N n T Λ) j,
    ((E o).supportHistory z).reads.scores (c o) x j = mindActivity x.val j +
      ∑ a, ∑ d, ell a d * mindValue x.val j d a),
    ∀ o z t, ownershipScore ((E o).supportHistory z) ell target alternative t =
      ((E o).supportHistory z).reads.scores (c o)
        (((E o).supportHistory z).realPath t) target -
      ((E o).supportHistory z).reads.scores (c o)
        (((E o).supportHistory z).realPath t) alternative) ∧
  (∀ z t, 0 ≤ t →
    ownershipScore ((E true).supportHistory z) ell target alternative t -
      ownershipScore ((E false).supportHistory z) ell target alternative t =
    ((((E true).supportHistory z).x t target-((E true).supportHistory z).x t alternative) -
      (((E false).supportHistory z).x t target-((E false).supportHistory z).x t alternative)) +
    (enteringContrast ((E true).supportHistory z) ell target alternative-
      enteringContrast ((E false).supportHistory z) ell target alternative) +
    (ownershipWrite ((E true).supportHistory z) ell target alternative t-
      ownershipWrite ((E false).supportHistory z) ell target alternative t) +
    (ownershipNoise ((E true).supportHistory z) ell target alternative t-
      ownershipNoise ((E false).supportHistory z) ell target alternative t)) ∧
  (∀ o a, (∀ j, mindFloor j = true → a j = 0) →
    ∀ z s t, 0 ≤ s → s ≤ t →
    linearValue ((E o).supportHistory z) a t-linearValue ((E o).supportHistory z) a s =
      (∫ u in s..t, linearDrift ((E o).supportHistory z) a u) +
      (∑ j, a j * (((E o).supportHistory z).driver t.toNNReal j-
        ((E o).supportHistory z).driver s.toNNReal j))) ∧
  (∀ o, |prob o-reference o| ≤ failure o) ∧
  |(prob true-prob false)-(reference true-reference false)| ≤ failure true+failure false ∧
  (failure true+failure false < reference true-reference false → prob false < prob true ∧
    0 < (E false).ground.μ.real {z |
      ((E true).supportRecord (H true) (c true) (K true) z).2 = Sum.inl target ∧
      ((E false).supportRecord (H false) (c false) (K false) z).2 ≠ Sum.inl target}) := by
  intro Ω _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison
    epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode
    hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases
    before qualifies dominates ell target alternative measure_match
  have reads := @full_family_mark_probabilities Ω _ N n T Λ J _ _ _ Bool E H hH y hadapt g hg v
    defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap
    budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm
    hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates (fun _ ↦ target)
  dsimp only
  refine ⟨?_, ?_, ?_, reads, paired_read_error (reads true) (reads false), ?_⟩
  · intro calibration o z t
    rw [calibration, calibration]
    simp only [ownershipScore, PhysicalGlobalData.x, PhysicalGlobalData.v,
      PhysicalGlobalData.state, ContinuousMap.coe_mk, mul_sub, Finset.sum_sub_distrib]
    ring
  · intro z t ht
    exact paired_ownership_accounting ((E true).supportHistory z)
      ((E false).supportHistory z) ell target alternative ht
  · intro o a ha z s t hs ht
    exact linear_accounting ((E o).supportHistory z) a ha hs ht
  · intro margin
    have h := (abs_le.mp (paired_read_error (reads true) (reads false))).1
    have hp : (E false).ground.μ.real
        {z | ((E false).supportRecord (H false) (c false) (K false) z).2 = Sum.inl target} <
      (E true).ground.μ.real
        {z | ((E true).supportRecord (H true) (c true) (K true) z).2 = Sum.inl target} := by
      linarith
    refine ⟨hp, ?_⟩
    rw [measure_match] at hp
    have hincl : {z | ((E true).supportRecord (H true) (c true) (K true) z).2 = Sum.inl target} ⊆
      {z | ((E false).supportRecord (H false) (c false) (K false) z).2 = Sum.inl target} ∪
      {z | ((E true).supportRecord (H true) (c true) (K true) z).2 = Sum.inl target ∧
        ((E false).supportRecord (H false) (c false) (K false) z).2 ≠ Sum.inl target} := by
      intro z hz
      by_cases hn : ((E false).supportRecord (H false) (c false) (K false) z).2 = Sum.inl target
      · exact Or.inl hn
      · exact Or.inr ⟨hz,hn⟩
    have hh := (measureReal_mono (μ := (E false).ground.μ) hincl).trans (measureReal_union_le _ _)
    linarith

end
end MindFormal.Transactions
