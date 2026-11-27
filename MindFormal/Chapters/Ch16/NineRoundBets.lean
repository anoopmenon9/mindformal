import MindFormal.Chapters.Ch16.NineRoundRead
import MindFormal.Chapters.Ch15.ConsequenceWindows
set_option linter.style.header false
namespace MindFormal.MarketLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open Transactions
universe u_1 u_2 u_3 u_4
local instance nineRoundBetsProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 2000000 in
-- Both dependent native prefixes are elaborated in a single comparison.
/-- Every first - nine - round choice is derived on the original continuing
histories. The complement pays the worst full - endowment difference. -/
theorem grouping_increases_native_bet :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
  (lower upper : Fin N) (bet : Fin N → ℝ) (W : ℝ)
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
  (K : (caseArg : Bool) → ℕ) (guardMod scoreMod : (caseArg : Bool) →
    (a : Fin N) → ℝ)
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
  (lo hi : (caseArg : Bool) → (a : Ω) → (a : ℕ) → ℝ)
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
      guardMod caseArg (if caseArg then upper else lower) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards false)
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            (if caseArg then upper else lower))
  (Ap Am pool scale : ℝ) (_hA : 0 < Ap) (_hP : 0 < pool) (_hs : 0 < scale)
  (_ratio : (5 / 4 : ℝ) < Am / Ap ∧ Am / Ap < (25 / 16 : ℝ))
  (_hW : 0 < W) (_bounds : ∀ j, 0 ≤ bet j ∧ bet j ≤ W)
  (_lower : bet lower = 0) (_upper : bet upper = W)
  (_nine : 8 ≤ K false ∧ 2 ≤ K true)
  (offset : Bool → Ω → ℕ → ℝ → ℝ)
  (_onWindow : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k),
    guardMod o (if o then upper else lower) *
      transactionError (H o) (L o) (entering o) ‖b o‖ (mode o) (comparison o) ≤
        ((E o).supportHistory z).reads.guards false
          ⟨y o z t.toNNReal, hyphys o z _⟩ (if o then upper else lower))
  (_calibrated : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k), ∀ j,
    ((E o).supportHistory z).reads.scores false ⟨y o z t.toNNReal, hyphys o z _⟩ j =
      offset o z k t + (fun o j ↦ scale * (if o then groupedAccount Ap Am pool (bet j)
      else singleAccount Ap Am pool (bet j))) o j)
  (_gap : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ j, j ≠ (if o then upper else lower) →
    (scoreMod o j + scoreMod o (if o then upper else lower)) *
      transactionError (H o) (L o) (entering o) ‖b o‖ (mode o) (comparison o) <
        (fun o j ↦ scale * (if o then groupedAccount Ap Am pool (bet j)
      else singleAccount Ap Am pool (bet j))) o (if o then upper else lower) - (fun o j ↦ scale *
        (if o then groupedAccount Ap Am pool (bet j)
      else singleAccount Ap Am pool (bet j))) o j)
  (_measure_match : (E true).ground.μ = (E false).ground.μ)
  (_small : (min 1 (epsilon true + ∑ j, bracketPrice (b true j) (Q true j))) +
    (min 1 (epsilon false + ∑ j, bracketPrice (b false j) (Q false j))) < 1 / 2),
  let failure := fun o ↦ min 1 (epsilon o + ∑ j, bracketPrice (b o j) (Q o j))
  StrictAnti (singleAccount Ap Am pool) ∧ StrictMono (groupedAccount Ap Am pool) ∧
  W * (1 - 2 * (failure true + failure false)) ≤
    ∫ z, nineRoundMean (E true) (H true) false 3 bet z -
      nineRoundMean (E false) (H false) false 1 bet z ∂(E false).ground.μ ∧
  0 < ∫ z, nineRoundMean (E true) (H true) false 3 bet z -
      nineRoundMean (E false) (H false) false 1 bet z ∂(E false).ground.μ := by
  intro Ω _ N n T Λ J _ _ _ E lower upper bet W H hH y hadapt g hg v defect f clearance b Q
    L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href
    hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys K guardMod scoreMod hgm hsm
    guardLip scoreLip lo hi htimes hreleases before qualifies Ap Am pool scale hA hP hs
    ratio hW bounds hlower hupper nine offset onWindow calibrated gap measure_match small
  let failure := fun o ↦ min 1 (epsilon o + ∑ j, bracketPrice (b o j) (Q o j))
  have prefixes (o : Bool) := consequence_native_prefix (E o) (hH o) (y o) (hadapt o)
    (g o) (hg o) (v o) (defect o) (f o) (clearance o) (b o) (Q o) (hL o) (he o) (hm o)
    (hc o) (hQ o) (hb o) (hpos o) (cap o) (hcapm o) (hcap o) (budget o) (href o)
    (hrefdriver o) (hdefect o) (hstart o) (hmodes o) (hmode o) (hlip o) (hclose o)
    (hyphys o) false (K o) (guardMod o) (scoreMod o) (hgm o) (hsm o) (guardLip o)
    (scoreLip o) (lo o) (hi o) (fun _ _ ↦ if o then upper else lower) (htimes o)
    (hreleases o) (before o) (qualifies o) (fun _ _ j ↦ (fun o j ↦ scale * (if o then
      groupedAccount Ap Am pool (bet j)
      else singleAccount Ap Am pool (bet j))) o j)
    (offset o) (onWindow o) (calibrated o) (gap o)
  choose good measurable inside mass marks using prefixes
  have probability : IsProbabilityMeasure (E false).ground.μ := (E false).ground.probability
  have := probability
  have bad (o : Bool) : (E false).ground.μ.real ((good o)ᶜ) ≤ failure o := by
    have hmass : 1 - failure o ≤ (E false).ground.μ.real (good o) := by
      cases o
      · exact mass false
      · rw [← measure_match]
        exact mass true
    have hcomp := probReal_add_probReal_compl
      (μ := (E false).ground.μ) (measurable o)
    linarith
  obtain ⟨joint, hjm, _, hj, hjmass⟩ := finite_certificate_event (E false).ground.μ (ε := 0)
    Set.univ MeasurableSet.univ (by simp) (fun o ↦ (good o)ᶜ) failure bad
    (Filter.Eventually.of_forall (fun _ ↦ True.intro))
  have hjmass' : 1 - (failure true + failure false) ≤ (E false).ground.μ.real joint := by
    have heq : (∑ o, failure o) = failure true + failure false := by simp [add_comm]
    rw [zero_add, heq, min_eq_right (by linarith [small])] at hjmass
    exact hjmass
  have hin (z : Ω) (hz : z ∈ joint) (o : Bool) : z ∈ good o := by
    simpa using (hj z hz).2 o
  have exact_bets (z : Ω) (hz : z ∈ joint) :
      nineRoundMean (E true) (H true) false 3 bet z -
        nineRoundMean (E false) (H false) false 1 bet z = W := by
    have hl := nine_round_constant (E true) (H true) false 3 bet upper z (by
      intro r
      obtain ⟨t, _, ht⟩ := marks true z (hin z hz true) (r.val / 3) (by omega)
      exact congrArg Prod.snd ht)
    have hh := nine_round_constant (E false) (H false) false 1 bet lower z (by
      intro r
      obtain ⟨t, _, ht⟩ := marks false z (hin z hz false) (r.val / 1) (by omega)
      exact congrArg Prod.snd ht)
    rw [hl, hh, hlower, hupper, sub_zero]
  have ih := nine_round_integrable (E false) (H false) false 1 bet hW.le bounds
    (E false).ground.μ
  have il := nine_round_integrable (E true) (H true) false 3 bet hW.le bounds
    (E false).ground.μ
  have expected := mean_bet_increase (E false).ground.μ _ joint hjm hW small hjmass'
    (il.sub ih) exact_bets (fun z ↦ by
      have l := nine_round_bounds (E true) (H true) false 3 bet hW.le bounds z
      have h := nine_round_bounds (E false) (H false) false 1 bet hW.le bounds z
      change -W ≤ nineRoundMean (E true) (H true) false 3 bet z -
        nineRoundMean (E false) (H false) false 1 bet z
      linarith)
  exact ⟨(lottery_account_slopes hA hP ratio).1,
    (lottery_account_slopes hA hP ratio).2, expected⟩

end
end MindFormal.MarketLearning
