import MindFormal.Chapters.Ch15.PairedNativeWrites
import MindFormal.Chapters.Ch13.ProspectRouting
set_option linter.style.header false
namespace MindFormal.MarketLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open Transactions
universe u_1 u_2 u_3 u_4
local instance dispositionProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

/-- The paid-price reference contributes a gain for a winner and an adverse
cost for a loser through the same two acquired prospect branches. -/
def realizationShift (Ap Am pool Dp Dm current paid : ℝ) : ℝ :=
  Prospect.branch Ap pool Dp (max (current - paid) 0) -
    Prospect.branch Am pool Dm (max (paid - current) 0)

theorem realization_signs {Ap Am pool Dp Dm current paid : ℝ}
    (hAp : 0 < Ap) (hAm : 0 < Am) (hpool : 0 < pool)
    (hDp : 0 ≤ Dp) (hDm : 0 ≤ Dm) :
    (paid < current → 0 < realizationShift Ap Am pool Dp Dm current paid) ∧
    (current < paid → realizationShift Ap Am pool Dp Dm current paid < 0) := by
  constructor
  · intro h
    unfold realizationShift
    rw [max_eq_left (sub_nonneg.mpr h.le), max_eq_right (by linarith)]
    simp only [Prospect.branch, mul_zero, zero_div, sub_zero]
    exact div_pos (mul_pos hAp (sub_pos.mpr h))
      (add_pos_of_pos_of_nonneg hpool (mul_nonneg hDp (sub_nonneg.mpr h.le)))
  · intro h
    unfold realizationShift
    rw [max_eq_right (by linarith), max_eq_left (sub_nonneg.mpr h.le)]
    simp only [Prospect.branch, mul_zero, zero_div, zero_sub]
    exact neg_neg_of_pos (div_pos (mul_pos hAm (sub_pos.mpr h))
      (add_pos_of_pos_of_nonneg hpool (mul_nonneg hDm (sub_nonneg.mpr h.le))))

set_option maxHeartbeats 2000000 in
-- The two complete dependent prefix controls need this elaboration budget.
/-- The purchase - price reference is routed to the sell act through the
acquired gain / loss reads. Complete native switching mass exceeds the two
derived race bills before actual winner sales can exceed loser sales. -/
theorem disposition_native_sales :
∀ {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4}
  [_inst_1 : Fintype T]
  [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] (E : (caseArg : Bool) → StateExperiment Ω N n T Λ J)
  (sale : Fin N)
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
  (current paid : Bool → Ω → ℕ → ℝ) (baseline : Ω → ℕ → Fin N → ℝ)
  (Ap Am pool Dp Dm : ℝ) (_hAp : 0 < Ap) (_hAm : 0 < Am) (_hpool : 0 < pool)
  (_hDp : 0 ≤ Dp) (_hDm : 0 ≤ Dm)
  (_winnerCoding : ∀ z ∈ cap true, ∀ k ≤ K true, paid true z k < current true z k)
  (_loserCoding : ∀ z ∈ cap false, ∀ k ≤ K false, current false z k < paid false z k)
  (offset : Bool → Ω → ℕ → ℝ → ℝ)
  (_onWindow : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k),
    guardMod o (winner o z k) * transactionError (H o) (L o) (entering o) ‖b o‖
      (mode o) (comparison o) ≤ ((E o).supportHistory z).reads.guards (c o)
        ⟨y o z t.toNNReal, hyphys o z _⟩ (winner o z k))
  (_calibrated : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ t ∈ Icc (lo o z k) (hi o z k), ∀ j,
    ((E o).supportHistory z).reads.scores (c o) ⟨y o z t.toNNReal, hyphys o z _⟩ j =
      offset o z k t + (fun o z k j ↦ baseline z k j + if j = sale then
    Prospect.branch Ap pool Dp (max (current o z k - paid o z k) 0) -
      Prospect.branch Am pool Dm (max (paid o z k - current o z k) 0) else 0) o z k j)
  (_gap : ∀ o z, z ∈ cap o → ∀ k ≤ K o, ∀ j, j ≠ winner o z k →
    (scoreMod o j + scoreMod o (winner o z k)) *
      transactionError (H o) (L o) (entering o) ‖b o‖ (mode o) (comparison o) <
        (fun o z k j ↦ baseline z k j + if j = sale then
    Prospect.branch Ap pool Dp (max (current o z k - paid o z k) 0) -
      Prospect.branch Am pool Dm (max (paid o z k - current o z k) 0) else 0) o z k (winner o z
        k) - (fun o z k j ↦ baseline z k j + if j = sale then
    Prospect.branch Ap pool Dp (max (current o z k - paid o z k) 0) -
      Prospect.branch Am pool Dm (max (paid o z k - current o z k) 0) else 0) o z k j)
  (_measure_match : (E true).ground.μ = (E false).ground.μ),
  (∀ z ∈ cap true, ∀ k ≤ K true,
    0 < realizationShift Ap Am pool Dp Dm (current true z k) (paid true z k)) ∧
  (∀ z ∈ cap false, ∀ k ≤ K false,
    realizationShift Ap Am pool Dp Dm (current false z k) (paid false z k) < 0) ∧
  let probability := fun o ↦ (E o).ground.μ.real
    {z | ((E o).supportRecord (H o) (c o) (K o) z).2 = Sum.inl sale}
  let reference := fun o ↦ (E o).ground.μ.real {z | winner o z (K o) = sale}
  let failure := fun o ↦ min 1 (epsilon o + ∑ j, bracketPrice (b o j) (Q o j))
  (∀ o, |probability o - reference o| ≤ failure o) ∧
  |(probability true - probability false) - (reference true - reference false)| ≤
    failure true + failure false ∧
  (failure true + failure false < reference true - reference false →
    probability false < probability true ∧ 0 < (E false).ground.μ.real {z |
      ((E true).supportRecord (H true) (c true) (K true) z).2 = Sum.inl sale ∧
      ((E false).supportRecord (H false) (c false) (K false) z).2 ≠ Sum.inl sale}) := by
  intro Ω _ N n T Λ J _ _ _ E sale H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison
    epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart hmodes hmode
    hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases
    before qualifies current paid baseline Ap Am pool Dp Dm hAp hAm hpool hDp hDm
    winnerCoding loserCoding offset
    onWindow calibrated gap measure_match
  refine ⟨fun z hz k hk ↦ (realization_signs hAp hAm hpool hDp hDm).1
    (winnerCoding z hz k hk), fun z hz k hk ↦
      (realization_signs hAp hAm hpool hDp hDm).2 (loserCoding z hz k hk), ?_⟩
  have h := @paired_full_native_writes Ω _ N n T Λ J _ _ _ E H hH y hadapt g hg v defect f
    clearance b Q L entering mode comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget
    href hrefdriver hdefect hstart hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm
    guardLip scoreLip lo hi winner htimes hreleases before qualifies ?_ (fun _ _ ↦ 0)
    sale sale measure_match
  · exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro o z hz k hk t ht j hj
    refine ⟨onWindow o z hz k hk t ht, ?_⟩
    rw [calibrated o z hz k hk t ht j, calibrated o z hz k hk t ht (winner o z k)]
    have hh := gap o z hz k hk j hj
    linarith

end
end MindFormal.MarketLearning
