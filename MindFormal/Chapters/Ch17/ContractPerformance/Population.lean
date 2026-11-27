import MindFormal.Chapters.Ch17.ContractPerformance.Qualified
import MindFormal.Tools.AwareSets
import MindFormal.Run.ActualWriting
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ContractPerformance
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
universe u_1 u_2 u_3 u_4 u_5
local instance populationGroundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- The dependent full-state reference and every prefix margin require this budget.
/-- Any finite set of heterogeneous partners, adjudicators and compared presentations, on
arbitrarily dependent original grounds with one joint law. Each full native
continuation, including its qualified post-message response, is derived from
reference-only margins and the stopped own-loading difference bill. -/
theorem heterogeneous_native_performance :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (Cases : Type u_5)
  (N n : Cases → ℕ) (T : Cases → Type u_2) (Λ : Cases → Type u_3) (J : Cases → Type u_4)
  [_inst_1 : ∀ q, Fintype (T q)] [_inst_2 : ∀ q, Fintype (Λ q)]
  [_inst_3 : ∀ q, Fintype (J q)]
  (E : (caseArg : Cases) → StateExperiment Ω (N caseArg) (n caseArg)
    (T caseArg) (Λ caseArg) (J caseArg))
  {H : (caseArg : Cases) → NNReal} (_hH : ∀ (caseArg : Cases), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Cases) → (a : Ω) → C(NNReal, MindState (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg)))
  (_hadapt : ∀ (caseArg : Cases), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : Cases) → (a : Ω) → (a : ℝ) → MindState (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg))
  (hg : ∀ (caseArg : Cases) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : Cases) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg)))
  (f :
    (caseArg : Cases) →
      (a : CoordinateIndex (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg)) →
        (a : (J caseArg)) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : Cases) → NNReal) (b Q : (caseArg : Cases) → (a : CoordinateIndex (Fin (N caseArg)) (n caseArg)
    (T caseArg) (Λ caseArg)) → ℝ)
  {L entering mode comparison epsilon : (caseArg : Cases) → ℝ} (_hL : ∀ (caseArg : Cases), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : Cases), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : Cases), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : Cases), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg)), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg)), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : Cases) (c : CoordinateIndex (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg)) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : Cases) → Set Ω) (_hcapm : ∀ (caseArg : Cases), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : Cases), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg)),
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
      (c : CoordinateIndex (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg)),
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
      MindState (Fin (N caseArg)) (n caseArg) (T caseArg) (Λ caseArg))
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
  (K : (caseArg : Cases) → ℕ) (guardMod scoreMod : (caseArg : Cases)
    → (a : Fin (N caseArg)) → ℝ)
  (_hgm : ∀ (caseArg : Cases) (j : Fin (N caseArg)), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Cases) (j : Fin (N caseArg)), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState (N caseArg) (n caseArg) (T caseArg) (Λ caseArg)) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin (N caseArg)),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState (N caseArg) (n caseArg) (T caseArg) (Λ caseArg)) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin (N caseArg)),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : Cases) → (a : Ω) → (a :
    ℕ) → Fin (N caseArg))
  (_htimes :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin (N caseArg)),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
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
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : Cases) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin (N caseArg)) (_a : j ≠ winner caseArg z
        k)
      (_eligible : 0 ≤ (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
        guardMod caseArg j * Transactions.transactionError (H caseArg) (L caseArg)
          (entering caseArg) ‖b caseArg‖ (mode caseArg) (comparison caseArg)),
      guardMod caseArg (winner caseArg z k) *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) ≤
          (((E caseArg).supportHistory z).reads.guards false)
            ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) ∧
        (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j +
            scoreMod caseArg j *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg) <
          (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ (winner caseArg z k) -
            scoreMod caseArg (winner caseArg z k) *
              Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b
                caseArg‖ (mode caseArg)
                (comparison caseArg))
  [Fintype Cases] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (_hμ : ∀ q, (E q).ground.μ = μ),
  ∃ good : Set Ω, MeasurableSet good ∧
    1-(∑ q, min 1 (epsilon q+∑ j, Transactions.bracketPrice (b q j) (Q q j))) ≤ μ.real good ∧
    (∀ z ∈ good, ∀ q, z ∈ cap q) ∧
    ∀ z ∈ good, ∀ q k, k ≤ K q →
      ∃ t ∈ Icc (lo q z k) (hi q z k),
        (E q).supportRecord (H q) false k z = (t,Sum.inl (winner q z k)) ∧
        0 ≤ ((E q).supportHistory z).reads.guards false
          (((E q).supportHistory z).realPath t) (winner q z k) := by
  intro Ω _ Cases N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies dominates _ μ _ hμ
  have single := fun q ↦ qualified_native_prefix (E q) (hH q) (y q) (hadapt q) (g q)
    (hg q) (v q) (defect q) (f q) (clearance q) (b q) (Q q) (hL q) (he q) (hm q) (hc q)
    (hQ q) (hb q) (hpos q) (cap q) (hcapm q) (hcap q) (budget q) (href q) (hrefdriver q)
    (hdefect q) (hstart q) (hmodes q) (hmode q) (hlip q) (hclose q) (hyphys q) false (K q)
    (guardMod q) (scoreMod q) (hgm q) (hsm q) (guardLip q) (scoreLip q) (lo q) (hi q)
    (winner q) (htimes q) (hreleases q) (before q) (qualifies q) (dominates q)
  choose good hmeas hsub hmass hevents using single
  refine ⟨⋂ q, good q,MeasurableSet.iInter hmeas,?_,?_,?_⟩
  · have hh := (awareness_frechet μ good hmeas).1
    have hb : (∑ q, (1-min 1 (epsilon q+∑ j, Transactions.bracketPrice (b q j) (Q q j)))) ≤
        ∑ q, μ.real (good q) := by
      apply Finset.sum_le_sum
      intro q _
      simpa only [hμ q] using hmass q
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hb
    linarith
  · intro z hz q
    exact hsub q (mem_iInter.mp hz q)
  · intro z hz q k hk
    obtain ⟨t,ht,hev⟩ := hevents q z (mem_iInter.mp hz q) k hk
    refine ⟨t,ht,hev,?_⟩
    have hnat := ((E q).support_record_event_iff (H q) false k z t (winner q z k)).mp hev
    exact ((((E q).supportHistory z).native (H q) false).search k).attained t (winner q z k) hnat |>.2.2

end
end MindFormal.ContractPerformance
