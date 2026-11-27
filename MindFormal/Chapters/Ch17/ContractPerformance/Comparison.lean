import MindFormal.Chapters.Ch17.ContractPerformance.Population
import MindFormal.Chapters.Ch15.ContractPresentation.Support
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.ContractPerformance
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
universe u_1 u_2 u_3 u_4 u_5
local instance comparisonGroundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- Both complete presentation families share a finite joint certificate.
/-- Presentation helps (`help=true`) or obstructs (`help=false`) every required
role under its complete opposed reference margins, with unchanged implemented
primary return functions. All native prefixes and qualified final acts are
proved on one joint event. This is not restricted to constant loading. -/
theorem presentation_comparison :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] (Role : Type u_5) [Fintype Role]
  (N n : Role → ℕ) (T : Role → Type u_2) (Λ : Role → Type u_3) (J : Role → Type u_4)
  [_inst_1 : ∀ r, Fintype (T r)] [_inst_2 : ∀ r, Fintype (Λ r)]
  [_inst_3 : ∀ r, Fintype (J r)]
  (E : (caseArg : Bool × Role) → StateExperiment Ω (N caseArg.2) (n caseArg.2)
    (T caseArg.2) (Λ caseArg.2) (J caseArg.2))
  {H : (caseArg : (Bool × Role)) → NNReal} (_hH : ∀ (caseArg : (Bool × Role)), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : (Bool × Role)) → (a : Ω) → C(NNReal, MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)))
  (_hadapt : ∀ (caseArg : (Bool × Role)), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : (Bool × Role)) → (a : Ω) → (a : ℝ) → MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2))
  (hg : ∀ (caseArg : (Bool × Role)) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : (Bool × Role)) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)))
  (f :
    (caseArg : (Bool × Role)) →
      (a : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) →
        (a : (J caseArg.2)) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × Role)) → NNReal) (b Q : (caseArg : (Bool × Role)) → (a : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2)
    (T caseArg.2) (Λ caseArg.2)) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × Role)) → ℝ} (_hL : ∀ (caseArg : (Bool × Role)), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : (Bool × Role)), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool × Role)), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : (Bool × Role)), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × Role)) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : (Bool × Role)) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : (Bool × Role)) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : (Bool × Role)) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × Role)), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × Role)), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
      MindState (Fin (N caseArg.2)) (n caseArg.2) (T caseArg.2) (Λ caseArg.2))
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
    ∀ (caseArg : (Bool × Role)),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : (Bool × Role)) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (K : (caseArg : (Bool × Role)) → ℕ) (guardMod scoreMod : (caseArg : (Bool × Role))
    → (a : Fin (N caseArg.2)) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × Role)) (j : Fin (N caseArg.2)), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × Role)) (j : Fin (N caseArg.2)), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState (N caseArg.2) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin (N caseArg.2)),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState (N caseArg.2) (n caseArg.2) (T caseArg.2) (Λ caseArg.2)) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin (N caseArg.2)),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × Role)) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : (Bool × Role)) → (a : Ω) → (a :
    ℕ) → Fin (N caseArg.2))
  (_htimes :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin (N caseArg.2)),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × Role)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a : t ∈ Set.Icc (lo caseArg z k) (hi caseArg z k)) (j : Fin (N caseArg.2)) (_a : j ≠ winner caseArg z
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
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (_hμ : ∀ q, (E q).ground.μ = μ)
  (_material : ∀ r t hist ω,
    (E (false,r)).mind.drift.reward ((E (false,r)).world.world t hist ω) =
      (E (true,r)).mind.drift.reward ((E (true,r)).world.world t hist ω))
  (intended other : (r : Role) → Fin (N r)) (_distinct : ∀ r, intended r ≠ other r)
  (help : Bool)
  (_labels : ∀ arm r z, z ∈ cap (arm,r) → winner (arm,r) z (K (arm,r)) =
    if arm=help then intended r else other r),
  (∀ r t hist ω,
    (E (false,r)).mind.drift.reward ((E (false,r)).world.world t hist ω) =
      (E (true,r)).mind.drift.reward ((E (true,r)).world.world t hist ω)) ∧
  ∃ good : Set Ω, MeasurableSet good ∧
    1-(∑ q, min 1 (epsilon q+∑ j, Transactions.bracketPrice (b q j) (Q q j))) ≤ μ.real good ∧
    (∀ z ∈ good, ∀ q k, k ≤ K q →
      ∃ t ∈ Icc (lo q z k) (hi q z k),
        (E q).supportRecord (H q) false k z = (t,Sum.inl (winner q z k)) ∧
        0 ≤ ((E q).supportHistory z).reads.guards false
          (((E q).supportHistory z).realPath t) (winner q z k)) ∧
    (∀ z ∈ good, ∀ r,
      ((E (help,r)).supportRecord (H (help,r)) false (K (help,r)) z).2=Sum.inl (intended r) ∧
      ((E (!help,r)).supportRecord (H (!help,r)) false (K (!help,r)) z).2=Sum.inl (other r) ∧
      ((E (!help,r)).supportRecord (H (!help,r)) false (K (!help,r)) z).2≠Sum.inl (intended r)) := by
  intro Ω _ Role _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies dominates μ _ hμ material intended other distinct help labels
  obtain ⟨good,hmass,hprob,hcaps,he⟩ := @heterogeneous_native_performance Ω _ (Bool × Role)
    (fun q ↦ N q.2) (fun q ↦ n q.2) (fun q ↦ T q.2) (fun q ↦ Λ q.2) (fun q ↦ J q.2)
    _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon
    hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip
    hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases
    before qualifies dominates _ μ _ hμ
  refine ⟨material,good,hmass,hprob,he,?_⟩
  intro z hz r
  obtain ⟨t,_,ht,_⟩ := he z hz (help,r) (K (help,r)) le_rfl
  obtain ⟨s,_,hs,_⟩ := he z hz (!help,r) (K (!help,r)) le_rfl
  rw [labels help r z (hcaps z hz _),ite_eq_left rfl] at ht
  have hn : (!help) ≠ help := by cases help <;> decide
  rw [labels (!help) r z (hcaps z hz _),ite_eq_right hn] at hs
  refine ⟨by rw [ht],by rw [hs],?_⟩
  rw [hs]
  exact fun h ↦ distinct r (Sum.inl.inj h).symm

end
end MindFormal.ContractPerformance
