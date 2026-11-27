import MindFormal.Chapters.Ch17.AllocationMeans
import MindFormal.Chapters.Ch17.AllocationMenus
import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.AllocationComparisons
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators ENNReal
universe u_1 u_2 u_3 u_4 u_5
local instance groundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- The complete dependent reference and native prefix need this elaboration budget.
/-- veto mean from the source complete monetary menu,
with every native prefix and both full error bills. The queried comparison
winner is computed; actual allocations and their mean direction are proved. -/
theorem veto_mean :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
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
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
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
  (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (share : Fin N → ℝ) (Gamma acceptance : Ω → Fin N → ℝ) (scale : ℝ)
  (prior : Bool → Ω → ℕ → Fin N) [_nonempty : Nonempty (Fin N)]
  (_htimes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k))
  (prefixScore : Bool → Ω → ℕ → Fin N → ℝ)
  (offset : Bool → Ω → ℝ → ℝ) (valueError : Bool → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        ((fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j + (fun (_ : Bool) ↦ (1 : ℝ)) q * (fun (q : Bool) z k a ↦ if k = K q then scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a else prefixScore q z k a) q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ (fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k),
      (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j - (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      (fun (_ : Bool) ↦ (1 : ℝ)) q * ((fun (q : Bool) z k a ↦ if k = K q then scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a else prefixScore q z k a) q z k ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k) q z k) - (fun (q : Bool) z k a ↦ if k = K q then scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a else prefixScore q z k a) q z k j))
  (_range : ∀ a, share a ∈ Set.Icc 0 1)
  (_injective : Function.Injective share)
  (_matched : (E true).ground.μ = (E false).ground.μ)
  (_hread : ∀ q : Bool, Measurable (fun z ↦ Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a)))
  (_scale : 0 < scale)
  (_acceptance : ∀ z a, acceptance z a ∈ Set.Icc 0 1)
  (_ordered : ∀ z a b, share a < share b → acceptance z a ≤ acceptance z b)
  (_unique : ∀ z a, a ≠ Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b) →
    scale*(1-share a)+Gamma z a <
      scale*(1-share (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b))) +
        Gamma z (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b)))
  (profiles : Set Ω) (_hprofiles : MeasurableSet profiles) (delta : ℝ)
  (_menuGap : ∀ a b, share a < share b → delta ≤ share b-share a)
  (_cross : ∀ z ∈ profiles, ∃ a,
    scale*(1-share (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b)))*
        (1-acceptance z (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b))) -
      scale*(1-share a)*(1-acceptance z a) >
    (scale*(1-share (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b)))+
      Gamma z (Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b))) -
      (scale*(1-share a)+Gamma z a))
  (_mass : 1 * ((fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) false + (fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) true) < delta*(E false).ground.μ.real profiles),
  (∀ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) false z ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) true z) ∧
  (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E false).supportRecord (H false) false (K false) z).2)
      ∂(E false).ground.μ) <
    (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E true).supportRecord (H true) false (K true) z).2)
      ∂(E true).ground.μ) := by
  intro Ω _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi share Gamma acceptance scale prior _
    htimes hreleases before qualifies windowGuard prefixScore offset valueError calibration advantage
    range injective matched hread scalePositive acceptanceRange ordered unique profiles hprofiles delta menuGap cross mass
  have means := @AllocationNative.affine_mean Ω _ N n T Λ J _ _ _ Bool E H hH
    y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb
    hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys
    K guardMod scoreMod hgm hsm guardLip scoreLip lo hi (fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a) else prior q z k)
    htimes hreleases before qualifies
    windowGuard (fun _ _ _ _ ↦ 0) (fun (q : Bool) z k a ↦ if k = K q then scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a else prefixScore q z k a) offset (fun _ ↦ 1) valueError calibration advantage
    (fun _ ↦ Sum.elim share (fun _ ↦ 0)) 1 (by norm_num)
    (by intro q a; cases a with
        | inl a => exact range a
        | inr a => norm_num) (by
      intro q
      simpa using hread q)
  have early := means false
  have late := means true
  simp only [↓reduceIte, Sum.elim_inl] at early late
  have pointwise : ∀ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) false z ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) true z := by
    intro z
    let D := fun a ↦ scale*(1-share a)+Gamma z a
    let penalty := fun a ↦ scale*(1-share a)*(1-acceptance z a)
    let d := Quantal.winner D
    let u := Quantal.winner (fun a ↦ D a-penalty a)
    have hscore : (fun a ↦ D a-penalty a) =
        (fun a ↦ scale*(1-share a)*acceptance z a+Gamma z a) := by
      funext a; dsimp [D, penalty]; ring
    have answer := AllocationMenus.veto_order share D penalty d u (unique z)
      (Quantal.winner_max _) (by
        intro a b hab
        exact AllocationMenus.rejection_penalty scalePositive.le hab.le (range b).2
          (by linarith [(acceptanceRange z b).2]) (ordered z a b hab))
    simpa [d, u, hscore, D] using answer
  have displaced : ∀ z ∈ profiles, delta ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) true z - (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) false z := by
    intro z hz
    obtain ⟨a, crossing⟩ := cross z hz
    let d := Quantal.winner (fun b ↦ scale*(1-share b)+Gamma z b)
    let u := Quantal.winner (fun b ↦ scale*(1-share b)*acceptance z b+Gamma z b)
    have hne : u ≠ d := by
      intro equal
      have hm := Quantal.winner_max
        (fun b ↦ scale*(1-share b)*acceptance z b+Gamma z b) a
      change scale*(1-share a)*acceptance z a+Gamma z a ≤
        scale*(1-share u)*acceptance z u+Gamma z u at hm
      rw [equal] at hm
      dsimp [d] at hm
      nlinarith
    have ord : share d ≤ share u := by simpa [d, u] using pointwise z
    have lt : share d < share u := lt_of_le_of_ne ord (fun eq ↦ hne (injective eq.symm))
    simpa [d, u] using menuGap d u lt
  have integrable (q : Bool) : Integrable ((fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) q) (E false).ground.μ := by
    apply MinorizedInvariant.bounded_integrable (E false).ground.μ
      (C := 1) ((measurable_of_finite share).comp (hread q))
    intro z
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (range _).1]
    exact (range _).2
  have gap := MessageRecords.profile_gap (E false).ground.μ
    ((fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) false) ((fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) true)
    (integrable false) (integrable true)
    profiles hprofiles delta pointwise displaced
  have margin : 1 * ((fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) false + (fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) true) < (∫ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) true z ∂(E false).ground.μ) - (∫ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ scale*(1-share a)*(if q then acceptance z a else 1)+Gamma z a))) false z ∂(E false).ground.μ) := lt_of_lt_of_le mass gap
  refine ⟨pointwise, ?_⟩
  rw [matched] at late
  rw [matched]
  have ha := abs_le.mp early
  have hb := abs_le.mp late
  simp only [↓reduceIte] at margin
  linarith [ha.1, ha.2, hb.1, hb.2]

set_option maxHeartbeats 2000000 in
-- The complete dependent reference and native prefix need this elaboration budget.
/-- private cost decline from the source complete monetary menu,
with every native prefix and both full error bills. The queried comparison
winner is computed; actual allocations and their mean direction are proved. -/
theorem private_cost_decline :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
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
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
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
  (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (share : Fin N → ℝ) (Gamma : Ω → Fin N → ℝ) (scale initial retention : ℝ) (trial : ℕ)
  (prior : Bool → Ω → ℕ → Fin N) [_nonempty : Nonempty (Fin N)]
  (_htimes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k))
  (prefixScore : Bool → Ω → ℕ → Fin N → ℝ)
  (offset : Bool → Ω → ℝ → ℝ) (valueError : Bool → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        ((fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j + (fun (_ : Bool) ↦ (1 : ℝ)) q * (fun (q : Bool) z k a ↦ if k = K q then Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a else prefixScore q z k a) q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ (fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k),
      (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j - (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      (fun (_ : Bool) ↦ (1 : ℝ)) q * ((fun (q : Bool) z k a ↦ if k = K q then Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a else prefixScore q z k a) q z k ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k) q z k) - (fun (q : Bool) z k a ↦ if k = K q then Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a else prefixScore q z k a) q z k j))
  (_range : ∀ a, share a ∈ Set.Icc 0 20)
  (_injective : Function.Injective share)
  (_matched : (E true).ground.μ = (E false).ground.μ)
  (_hread : ∀ q : Bool, Measurable (fun z ↦ Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a)))
  (_initial : initial < (3/5 : ℝ)*scale) (_retention0 : 0 < retention) (_retention1 : retention < 1)
  (profiles : Set Ω) (_hprofiles : MeasurableSet profiles) (delta : ℝ)
  (_menuGap : ∀ a b, share a < share b → delta ≤ share b-share a)
  (_cross : ∀ z ∈ profiles, ∃ a,
    Gamma z (Quantal.winner (fun b ↦ Gamma z b -
      ((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^trial)*share b)) -
      ((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^(trial+1))*
        share (Quantal.winner (fun b ↦ Gamma z b -
          ((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^trial)*share b)) <
    Gamma z a-((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^(trial+1))*share a)
  (_mass : 20 * ((fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) false + (fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) true) < delta*(E false).ground.μ.real profiles),
  (∀ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) true z ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) false z) ∧
  (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E true).supportRecord (H true) false (K true) z).2)
      ∂(E true).ground.μ) <
    (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E false).supportRecord (H false) false (K false) z).2)
      ∂(E false).ground.μ) := by
  intro Ω _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi share Gamma scale initial retention trial prior _
    htimes hreleases before qualifies windowGuard prefixScore offset valueError calibration advantage
    range injective matched hread initialBound retention0 retention1 profiles hprofiles delta menuGap cross mass
  have means := @AllocationNative.affine_mean Ω _ N n T Λ J _ _ _ Bool E H hH
    y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb
    hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys
    K guardMod scoreMod hgm hsm guardLip scoreLip lo hi (fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a) else prior q z k)
    htimes hreleases before qualifies
    windowGuard (fun _ _ _ _ ↦ 0) (fun (q : Bool) z k a ↦ if k = K q then Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a else prefixScore q z k a) offset (fun _ ↦ 1) valueError calibration advantage
    (fun _ ↦ Sum.elim share (fun _ ↦ 0)) 20 (by norm_num)
    (by intro q a; cases a with
        | inl a => exact range a
        | inr a => norm_num) (by
      intro q
      simpa using hread q)
  have early := means false
  have late := means true
  simp only [↓reduceIte, Sum.elim_inl] at early late
  have pointwise : ∀ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) true z ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) false z := by
    intro z
    have rise := AllocationMenus.cost_slope_rises initialBound retention0 retention1 trial
    exact AllocationMenus.cost_order share (Gamma z) rise _ _
      (Quantal.winner_max _) (Quantal.winner_max _)
  have displaced : ∀ z ∈ profiles, delta ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) false z - (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) true z := by
    intro z hz
    obtain ⟨a, crossing⟩ := cross z hz
    let early := Quantal.winner (fun b ↦ Gamma z b -
      ((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^trial)*share b)
    let late := Quantal.winner (fun b ↦ Gamma z b -
      ((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^(trial+1))*share b)
    have hne : late ≠ early := by
      intro equal
      have hm := Quantal.winner_max (fun b ↦ Gamma z b -
        ((3/5 : ℝ)*scale-((3/5 : ℝ)*scale-initial)*retention^(trial+1))*share b) a
      change _ ≤ Gamma z late-_*share late at hm
      rw [equal] at hm
      exact not_lt_of_ge hm crossing
    have ord : share late ≤ share early := by simpa [early, late] using pointwise z
    have lt : share late < share early := lt_of_le_of_ne ord (fun eq ↦ hne (injective eq))
    simpa [early, late] using menuGap late early lt
  have integrable (q : Bool) : Integrable ((fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) q) (E false).ground.μ := by
    apply MinorizedInvariant.bounded_integrable (E false).ground.μ
      (C := 20) ((measurable_of_finite share).comp (hread q))
    intro z
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (range _).1]
    exact (range _).2
  have gap := MessageRecords.profile_gap (E false).ground.μ
    ((fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) true) ((fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) false)
    (integrable true) (integrable false)
    profiles hprofiles delta pointwise displaced
  have margin : 20 * ((fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) false + (fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) true) < (∫ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) false z ∂(E false).ground.μ) - (∫ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ Gamma z a - ((3/5 : ℝ)*scale - ((3/5 : ℝ)*scale-initial)*retention^(if q then trial+1 else trial))*share a))) true z ∂(E false).ground.μ) := lt_of_lt_of_le mass gap
  refine ⟨pointwise, ?_⟩
  rw [matched] at late
  rw [matched]
  have ha := abs_le.mp early
  have hb := abs_le.mp late
  simp only [↓reduceIte] at margin
  linarith [ha.1, ha.2, hb.1, hb.2]

set_option maxHeartbeats 2000000 in
-- The complete dependent reference and native prefix need this elaboration budget.
/-- sanction recovery from the source complete monetary menu,
with every native prefix and both full error bills. The queried comparison
winner is computed; actual allocations and their mean direction are proved. -/
theorem sanction_recovery :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) →
    StateExperiment Ω N n T Λ J)
  {H : (caseArg : Bool) → NNReal} (_hH : ∀ (caseArg : Bool), H caseArg ≤ (E caseArg).horizon)
  (y : (caseArg : Bool) → (a : Ω) → C(NNReal, MindState (Fin N) n T Λ))
  (_hadapt : ∀ (caseArg : Bool), MeasureTheory.StronglyAdapted (E caseArg).ground.filtration fun t
    z => (y caseArg z) t)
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
  (clearance : (caseArg : Bool) → NNReal) (b Q : (caseArg : Bool) → (a : CoordinateIndex (Fin N) n
    T Λ) → ℝ)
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
  (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool)
    → (a : Fin N) → ℝ)
  (_hgm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ guardMod caseArg j)
  (_hsm : ∀ (caseArg : Bool) (j : Fin N), 0 ≤ scoreMod caseArg j)
  (_guardLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.guards false) x j -
            (((E caseArg).supportHistory z).reads.guards false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        guardMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (_scoreLip :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (t : ℝ) (_a : t ∈ Set.Icc 0 ↑(H caseArg))
      (x : PhysicalState N n T Λ) (_a : ‖↑x - (y caseArg z) t.toNNReal‖ ≤ ↑(clearance caseArg)) (j :
        Fin N),
      |(((E caseArg).supportHistory z).reads.scores false) x j -
            (((E caseArg).supportHistory z).reads.scores false)
              ⟨(y caseArg z) t.toNNReal, hyphys caseArg z t.toNNReal⟩ j| ≤
        scoreMod caseArg j * ‖↑x - (y caseArg z) t.toNNReal‖)
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ) (share : Fin N → ℝ) (Gamma loss ownCost : Ω → Fin N → ℝ)
  (scale bank retention : ℝ) (others : Ω → ℝ) (trial : ℕ)
  (prior : Bool → Ω → ℕ → Fin N) [_nonempty : Nonempty (Fin N)]
  (_htimes :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      0 ≤ lo caseArg z k ∧ lo caseArg z k ≤ hi caseArg z k ∧ hi caseArg z k ≤ ↑(H caseArg))
  (_hreleases :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      Transactions.windowRelease (hi caseArg z) (((E caseArg).supportHistory z).pause false) k
        ≤ hi caseArg z k)
  (_before :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg) (t : ℝ)
      (_a :
        t ∈
          Set.Ico (Transactions.windowRelease (lo caseArg z) (((E caseArg).supportHistory z).pause
            false) k)
            (lo caseArg z k))
      (j : Fin N),
      (((E caseArg).supportHistory z).reads.guards false) ⟨(y caseArg z) t.toNNReal, hyphys
        caseArg z t.toNNReal⟩
            j +
          guardMod caseArg j *
            Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
              (mode caseArg)
              (comparison caseArg) <
        0)
  (_qualifies :
    ∀ (caseArg : Bool) (z : Ω) (_a : z ∈ cap caseArg) (k : ℕ) (_a : k ≤ K caseArg),
      guardMod caseArg ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k))
  (prefixScore : Bool → Ω → ℕ → Fin N → ℝ)
  (offset : Bool → Ω → ℝ → ℝ) (valueError : Bool → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores false)
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        ((fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j + (fun (_ : Bool) ↦ (1 : ℝ)) q * (fun (q : Bool) z k a ↦ if k = K q then (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a) else prefixScore q z k a) q z k j + offset q z t)| ≤ valueError q)
  (_advantage : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ (fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k),
      (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t j - (fun (_ : Bool) (_ : Ω) (_ : ℝ) (_ : Fin N) ↦ (0 : ℝ)) q z t ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k) + 2*valueError q +
        (scoreMod q j + scoreMod q ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k)) *
          Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      (fun (_ : Bool) ↦ (1 : ℝ)) q * ((fun (q : Bool) z k a ↦ if k = K q then (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a) else prefixScore q z k a) q z k ((fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k) q z k) - (fun (q : Bool) z k a ↦ if k = K q then (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a) else prefixScore q z k a) q z k j))
  (_range : ∀ a, share a ∈ Set.Icc 0 20)
  (_injective : Function.Injective share)
  (_matched : (E true).ground.μ = (E false).ground.μ)
  (_hread : ∀ q : Bool, Measurable (fun z ↦ Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a))))
  (_scale : 0 < scale) (_bank : 0 ≤ bank) (_retention0 : 0 < retention) (_retention1 : retention < 1)
  (_sanction : ∀ z a b, share a < share b →
    (3/5 : ℝ)*(share b-share a) < (loss z a+ownCost z a)-(loss z b+ownCost z b))
  (profiles : Set Ω) (_hprofiles : MeasurableSet profiles) (delta : ℝ)
  (_menuGap : ∀ a b, share a < share b → delta ≤ share b-share a)
  (_cross : ∀ z ∈ profiles, ∃ a, (Gamma z (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))-bank*share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a))))+(1-retention^(trial+1))*(scale*(20-(3/5 : ℝ)*share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))+(2/5 : ℝ)*others z-(loss z (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))+ownCost z (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))))+bank*share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) < (Gamma z a-bank*share a)+(1-retention^(trial+1))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a))
  (_mass : 20 * ((fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) false + (fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) true) < delta*(E false).ground.μ.real profiles),
  (∀ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) false z ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) true z) ∧
  (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E false).supportRecord (H false) false (K false) z).2)
      ∂(E false).ground.μ) <
    (∫ z, (Sum.elim share (fun _ ↦ 0)) (((E true).supportRecord (H true) false (K true) z).2)
      ∂(E true).ground.μ) := by
  intro Ω _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm guardLip scoreLip lo hi share Gamma loss ownCost scale bank retention others trial prior _
    htimes hreleases before qualifies windowGuard prefixScore offset valueError calibration advantage
    range injective matched hread scalePositive bankNonnegative retention0 retention1 sanction profiles hprofiles delta menuGap cross mass
  have means := @AllocationNative.affine_mean Ω _ N n T Λ J _ _ _ Bool E H hH
    y hadapt g hg v defect f clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb
    hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys
    K guardMod scoreMod hgm hsm guardLip scoreLip lo hi (fun (q : Bool) z k ↦ if k = K q then Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) else prior q z k)
    htimes hreleases before qualifies
    windowGuard (fun _ _ _ _ ↦ 0) (fun (q : Bool) z k a ↦ if k = K q then (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a) else prefixScore q z k a) offset (fun _ ↦ 1) valueError calibration advantage
    (fun _ ↦ Sum.elim share (fun _ ↦ 0)) 20 (by norm_num)
    (by intro q a; cases a with
        | inl a => exact range a
        | inr a => norm_num) (by
      intro q
      simpa using hread q)
  have early := means false
  have late := means true
  simp only [↓reduceIte, Sum.elim_inl] at early late
  have pointwise : ∀ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) false z ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) true z := by
    intro z
    have rise : 1-retention^trial < 1-retention^(trial+1) := by
      rw [pow_succ]
      have hp := pow_pos retention0 trial
      nlinarith
    apply AllocationMenus.bonus_order share
      (fun a ↦ Gamma z a-bank*share a)
      (fun a ↦ scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)
      rise ?_ _ _ (Quantal.winner_max _) (Quantal.winner_max _)
    intro a b hab
    have hl := sanction z a b hab
    have money : 20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a) <
        20-(3/5 : ℝ)*share b+(2/5 : ℝ)*others z-(loss z b+ownCost z b) := by linarith
    have hm := mul_lt_mul_of_pos_left money scalePositive
    have hb := mul_le_mul_of_nonneg_left hab.le bankNonnegative
    linarith
  have displaced : ∀ z ∈ profiles, delta ≤ (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) true z - (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) false z := by
    intro z hz
    obtain ⟨a, crossing⟩ := cross z hz
    let early := Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a))
    let late := Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial+1))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a))
    have hne : late ≠ early := by
      intro equal
      have hm := Quantal.winner_max (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(trial+1))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)) a
      change _ ≤ (Gamma z late-bank*share late)+(1-retention^(trial+1))*(scale*(20-(3/5 : ℝ)*share late+(2/5 : ℝ)*others z-(loss z late+ownCost z late))+bank*share late) at hm
      rw [equal] at hm
      exact not_lt_of_ge hm crossing
    have ord : share early ≤ share late := by simpa [early, late] using pointwise z
    have lt : share early < share late := lt_of_le_of_ne ord (fun eq ↦ hne (injective eq.symm))
    simpa [early, late] using menuGap early late lt
  have integrable (q : Bool) : Integrable ((fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) q) (E false).ground.μ := by
    apply MinorizedInvariant.bounded_integrable (E false).ground.μ
      (C := 20) ((measurable_of_finite share).comp (hread q))
    intro z
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (range _).1]
    exact (range _).2
  have gap := MessageRecords.profile_gap (E false).ground.μ
    ((fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) false) ((fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) true)
    (integrable false) (integrable true)
    profiles hprofiles delta pointwise displaced
  have margin : 20 * ((fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) false + (fun q ↦ min 1 (epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j))) true) < (∫ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) true z ∂(E false).ground.μ) - (∫ z, (fun (q : Bool) z ↦ share (Quantal.winner (fun a ↦ (Gamma z a-bank*share a)+(1-retention^(if q then trial+1 else trial))*(scale*(20-(3/5 : ℝ)*share a+(2/5 : ℝ)*others z-(loss z a+ownCost z a))+bank*share a)))) false z ∂(E false).ground.μ) := lt_of_lt_of_le mass gap
  refine ⟨pointwise, ?_⟩
  rw [matched] at late
  rw [matched]
  have ha := abs_le.mp early
  have hb := abs_le.mp late
  simp only [↓reduceIte] at margin
  linarith [ha.1, ha.2, hb.1, hb.2]

end
end MindFormal.AllocationComparisons
