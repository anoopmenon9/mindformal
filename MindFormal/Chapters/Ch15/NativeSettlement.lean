import MindFormal.Chapters.Ch15.FamilyReads
import MindFormal.Chapters.Ch15.SettlementAccounting
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal
universe u_1 u_2 u_3 u_4 u_5
attribute [local instance] Classical.propDecidable

local instance nativeSettlement_probability {Ω T Λ J : Type*} [MeasurableSpace Ω] {N n : ℕ}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

/-- Evaluate the declared causal settlement read on the existing participants'
native records. No new record, experiment or joint solver is introduced. -/
def nativeSettlement {Ω Agent T Λ J : Type*} [MeasurableSpace Ω] {N n P : ℕ}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : Bool × Agent → StateExperiment Ω N n T Λ J)
    (H : Bool × Agent → ℝ≥0) (c : Bool × Agent → Bool)
    (settlement : (Agent → ℕ → ActionSlot (Fin N)) → Fin P ⊕ Unit) (arm : Bool) (ω : Ω) :
    Fin P ⊕ Unit := settlement (fun agent k ↦ (E (arm,agent)).supportRecord (H (arm,agent)) (c (arm,agent)) k ω)

set_option maxHeartbeats 2000000 in
-- Elaborating the full dependent participant/reference/window family needs this budget.
/-- Complete finite-protocol price direction: reference equations, full moving
coefficient comparisons and native windows derive all participants' marks.
The declared finite continuation is checked on every trace in those windows;
conditional price accounting retains unmatched agreement and all failures. -/
theorem native_settlement_direction :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (Agent : Type u_5) [Fintype Agent] (E : (caseArg : (Bool × Agent)) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : (Bool × Agent)) → NNReal} (_hH : ∀ (caseArg : (Bool × Agent)), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : (Bool × Agent)) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : (Bool × Agent)), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
  (g : (caseArg : (Bool × Agent)) → (a : Ω) → (a : ℝ) → MindState (Fin N) n T Λ)
  (hg : ∀ (caseArg : (Bool × Agent)) (z : Ω), IntervalIntegrable (g caseArg z) MeasureTheory.volume 0 ↑(H
    caseArg))
  (v defect : (caseArg : (Bool × Agent)) → (a : Ω) → C(↑(HorizonTime ↑(H caseArg)), MindState (Fin N) n T Λ))
  (f :
    (caseArg : (Bool × Agent)) →
      (a : CoordinateIndex (Fin N) n T Λ) →
        (a : J) →
          ↥(MeasureTheory.Lp ℝ 2
              (ItoFiltration.predMeasure (E caseArg).ground.filtration (E caseArg).ground.μ (E
                caseArg).horizon)))
  (clearance : (caseArg : (Bool × Agent)) → NNReal) (b Q : (caseArg : (Bool × Agent)) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
  {L entering mode comparison epsilon : (caseArg : (Bool × Agent)) → ℝ} (_hL : ∀ (caseArg : (Bool × Agent)), 0 ≤ L
    caseArg)
  (_he : ∀ (caseArg : (Bool × Agent)), 0 ≤ entering caseArg) (_hm : ∀ (caseArg : (Bool × Agent)), 0 ≤ mode caseArg)
  (_hc : ∀ (caseArg : (Bool × Agent)), 0 ≤ comparison caseArg)
  (_hQ : ∀ (caseArg : (Bool × Agent)) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ Q caseArg c)
  (_hb : ∀ (caseArg : (Bool × Agent)) (c : CoordinateIndex (Fin N) n T Λ), 0 ≤ b caseArg c)
  (_hpos : ∀ (caseArg : (Bool × Agent)) (c : CoordinateIndex (Fin N) n T Λ) (_a : Q caseArg c ≠ 0), 0 < b
    caseArg c)
  (cap : (caseArg : (Bool × Agent)) → Set Ω) (_hcapm : ∀ (caseArg : (Bool × Agent)), MeasurableSet (cap caseArg))
  (_hcap : ∀ (caseArg : (Bool × Agent)), 1 - epsilon caseArg ≤ (E caseArg).ground.μ.real (cap caseArg))
  (_budget :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (c : CoordinateIndex (Fin N) n T Λ),
      Transactions.comparisonBracket (E caseArg) (Transactions.coordinateRead c) (f caseArg c)
          (Transactions.comparisonExit (E caseArg) (y caseArg) (clearance caseArg)) (H caseArg) z ≤
        ENNReal.ofReal (Q caseArg c))
  (_href :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg),
      reflectedForcing (NNReal.coe_nonneg (H caseArg)) mindFloor (g caseArg z) (hg caseArg z) ((y
        caseArg z) 0)
          (v caseArg z) =
        Transactions.referenceRestriction (H caseArg) (y caseArg z))
  (_hrefdriver :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg)))
      (c : CoordinateIndex (Fin N) n T Λ),
      (v caseArg z) t c =
        ItoFiltration.itoVecCont (E caseArg).ground.brownian (E caseArg).horizon (f caseArg c) ⟨↑t,
          t.property.left⟩ z +
          (defect caseArg z) t c)
  (_hdefect :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
      ‖(defect caseArg z) t‖ ≤ comparison caseArg)
  (_hstart :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg),
      ‖↑((E caseArg).supportHistory z).start - (y caseArg z) 0‖ ≤ entering caseArg)
  (_hmodes :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg),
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
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))),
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
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ↑(HorizonTime ↑(H caseArg))) (x :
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
    ∀ (caseArg : (Bool × Agent)),
      Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖ (mode
        caseArg)
          (comparison caseArg) <
        ↑(clearance caseArg))
  (hyphys : ∀ (caseArg : (Bool × Agent)) (z : Ω) (t : NNReal), PhysicalMindState ((y caseArg z) t))
  (c : (caseArg : (Bool × Agent)) → Bool) (K : (caseArg : (Bool × Agent)) → ℕ) (guardMod scoreMod : (caseArg : (Bool × Agent))
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : (Bool × Agent)) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : (Bool × Agent)) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.guards (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores (c caseArg)) x j -
            (((E caseArg).supportHistory z).reads.scores (c caseArg))
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : (Bool × Agent)) → (a : Ω) → (a : ℕ) → ℝ) (winner : (caseArg : (Bool × Agent)) → (a : Ω) → (a :
    ℕ) → Fin N)
  (_htimes :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause (c caseArg)) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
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
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg (winner caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (winner caseArg z k))
  (_dominates :
    ∀ (caseArg : (Bool × Agent)) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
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
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (_common_ground : ∀ q, (E q).ground.μ=μ) {P : ℕ} (price : Fin P → ℝ)
  (settlement : (Agent → ℕ → ActionSlot (Fin N)) → Fin P ⊕ Unit)
  (reference : Bool → Ω → Fin P ⊕ Unit)
  (_route_checked : ∀ arm ω, (∀ agent, ω ∈ cap (arm,agent)) →
    ∀ records : Agent → ℕ → ActionSlot (Fin N),
      (∀ agent k, k ≤ K (arm,agent) → ∃ t ∈ Icc (lo (arm,agent) ω k) (hi (arm,agent) ω k),
        records agent k=(t,Sum.inl (winner (arm,agent) ω k))) →
      settlement records=reference arm ω)
  (_positive :
    let δ := ∑ q, min 1 (epsilon q+∑ j, bracketPrice (b q j) (Q q j))
    ∀ arm, (P:ℝ)*δ < ∑ j, μ.real {ω | reference arm ω=Sum.inl j})
  (_direction :
    let δ := ∑ q, min 1 (epsilon q+∑ j, bracketPrice (b q j) (Q q j))
    let qr := fun arm j ↦ μ.real {ω | reference arm ω=Sum.inl j}
    let mr := fun arm ↦ (∑ j,price j*qr arm j)/(∑ j,qr arm j)
    let error := fun arm ↦ (∑ j,|price j-mr arm|)*δ/((∑ j,qr arm j)-(P:ℝ)*δ)
    error false+error true < mr true-mr false),
    let actual := nativeSettlement E H c settlement
    let q := fun arm j ↦ μ.real {ω | actual arm ω=Sum.inl j}
    let G := fun arm ↦ ∑ j,q arm j
    let m := fun arm ↦ (∑ j,price j*q arm j)/G arm
    let δ := ∑ q, min 1 (epsilon q+∑ j, bracketPrice (b q j) (Q q j))
    (∃ good : Set Ω, MeasurableSet good ∧ 1-δ ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ arm, actual arm ω=reference arm ω) ∧
    (∀ arm j, |q arm j-μ.real {ω | reference arm ω=Sum.inl j}| ≤ δ) ∧
    (∀ arm, 0 < G arm) ∧ m false < m true ∧
    m true-m false=(∑ j,(price j-m false)*(q true j-q false j))/G true := by
  intro Ω _ N n T Λ J _ _ _ Agent _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner
    htimes hreleases before qualifies dominates μ _ common_ground P price settlement reference route_checked positive direction
  have family := @family_full_native_prefix Ω _ N n T Λ J _ _ _ (Bool × Agent) E H hH y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates
  choose good hgm hgc hmass records using family
  have hmass' (q : Bool × Agent) :
      1-min 1 (epsilon q+∑ j,bracketPrice (b q j) (Q q j)) ≤ μ.real (good q) := by
    simpa [common_ground q] using hmass q
  let allGood := ⋂ q,good q
  have hmAll : MeasurableSet allGood := MeasurableSet.iInter hgm
  have bad (q : Bool × Agent) : μ.real (good q)ᶜ ≤ min 1 (epsilon q+∑ j,bracketPrice (b q j) (Q q j)) := by
    have hh := probReal_add_probReal_compl (μ := μ) (hgm q)
    linarith [hmass' q]
  have massAll : 1-(∑ q,min 1 (epsilon q+∑ j,bracketPrice (b q j) (Q q j))) ≤ μ.real allGood := by
    have hh := probReal_add_probReal_compl (μ := μ) hmAll
    have he : allGoodᶜ=⋃ q,(good q)ᶜ := by simp [allGood]
    rw [he] at hh
    have hb := (measureReal_iUnion_fintype_le (μ := μ) (fun q ↦ (good q)ᶜ)).trans
      (Finset.sum_le_sum (fun q _ ↦ bad q))
    linarith
  have same (ω : Ω) (hω : ω ∈ allGood) (arm : Bool) :
      nativeSettlement E H c settlement arm ω=reference arm ω := by
    apply route_checked arm ω (fun agent ↦ hgc (arm,agent) (mem_iInter.mp hω _))
    intro agent k hk
    exact records (arm,agent) ω (mem_iInter.mp hω _) k hk
  dsimp only at positive direction ⊢
  have errors (arm : Bool) (j : Fin P) := event_error_on_good μ
    {ω | nativeSettlement E H c settlement arm ω=Sum.inl j}
    {ω | reference arm ω=Sum.inl j} allGood hmAll massAll (fun ω hω ↦ by
      simp only [mem_ofPred_eq,same ω hω arm])
  have means (arm : Bool) := settlement_mean_error price
    (fun j ↦ μ.real {ω | nativeSettlement E H c settlement arm ω=Sum.inl j})
    (fun j ↦ μ.real {ω | reference arm ω=Sum.inl j}) _ (errors arm) (positive arm)
  dsimp only at means
  refine ⟨⟨allGood,hmAll,massAll,same⟩,errors,fun arm ↦ (means arm).1,?_,?_⟩
  · have low := (abs_le.mp (means false).2).2
    have high := (abs_le.mp (means true).2).1
    linarith
  · exact settlement_accounting price _ (fun arm ↦ (means arm).1)

end
end MindFormal.Transactions
