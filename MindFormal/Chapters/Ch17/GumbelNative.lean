import MindFormal.Chapters.Ch17.GumbelGaps
import MindFormal.Chapters.Ch15.FamilyReads
import MindFormal.Chapters.Ch17.RecordMeans
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.GumbelNative
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators ENNReal
universe u_1 u_2 u_3 u_4 u_5
local instance groundProbability {Ω : Type u_1} [MeasurableSpace Ω] {N n : ℕ}
    {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) : IsProbabilityMeasure E.ground.μ := E.ground.probability

set_option maxHeartbeats 3000000 in
-- Elaboration includes the full dependent native prefix and the pair-strip transfer.
/-- The entry's separately calibrated independent Gumbel score law gives the
logit comparison and exact native total-variation allowance. All native
prefixes and the sharp unordered-pair strip bill are derived here. -/
theorem logit_native :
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
  (lo hi : (caseArg : Cases) → (a : Ω) → (a : ℕ) → ℝ) (baseScore : Cases → Fin N → ℝ) (errors : Cases → Ω → Fin N → ℝ)
  (prior : Cases → Ω → ℕ → Fin N) [_nonempty : Nonempty (Fin N)]
  (scale scoreError : Cases → ℝ) (_scale : ∀ q, 0 < scale q)
  (_scoreError : ∀ q, 0 ≤ scoreError q)
  (_errorMeas : ∀ q, Measurable (errors q))
  (_errorLaw : ∀ q, (E q).ground.μ.map (errors q) =
    Measure.pi (fun _ : Fin N ↦ GumbelComparison.gumbel (scale q)))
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
      guardMod caseArg ((fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) caseArg z k) *
          Transactions.transactionError (↑(H caseArg)) (L caseArg) (entering caseArg) ‖b caseArg‖
            (mode caseArg)
            (comparison caseArg) ≤
        (((E caseArg).supportHistory z).reads.guards (c caseArg))
          ⟨(y caseArg z) (hi caseArg z k).toNNReal, hyphys caseArg z (hi caseArg z k).toNNReal⟩
            ((fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) caseArg z k))
  (_windowGuard :
    ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)),
      guardMod q ((fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) q z k) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      (((E q).supportHistory z).reads.guards (c q))
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ ((fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) q z k))
  (prefixScore : Cases → Ω → ℕ → Fin N → ℝ)
  (offset : Cases → Ω → ℝ → ℝ) (valueError : Cases → ℝ)
  (_calibration : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j,
      |(((E q).supportHistory z).reads.scores (c q))
        ⟨(y q z) t.toNNReal, hyphys q z t.toNNReal⟩ j -
        ((if k = K q then baseScore q j+errors q z j else prefixScore q z k j) +
          offset q z t)| ≤ valueError q)
  (_prefixMargin : ∀ q z (_hz : z ∈ cap q) k (_hk : k ≤ K q) (_prior : k ≠ K q) t
      (_ht : t ∈ Set.Icc (lo q z k) (hi q z k)) j (_hj : j ≠ prior q z k),
      2*valueError q + (scoreMod q j + scoreMod q (prior q z k)) *
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) <
      prefixScore q z k (prior q z k)-prefixScore q z k j)
  (_scoreBudget : ∀ q j l,
      2*valueError q + (scoreMod q j+scoreMod q l)*
        Transactions.transactionError (H q) (L q) (entering q) ‖b q‖ (mode q) (comparison q) ≤
      2*scoreError q),
  ∀ q,
    (∀ i, (E q).ground.μ.real {z | Quantal.winner (fun a ↦ baseScore q a+errors q z a) = i} =
      Real.exp (baseScore q i/scale q)/(∑ j, Real.exp (baseScore q j/scale q))) ∧
    sSup {r : ℝ | ∃ A : Set (Fin N ⊕ Unit), MeasurableSet A ∧ r =
      |((E q).ground.μ.map (fun z ↦ ((E q).supportRecord (H q) (c q) (K q) z).2)).real A -
        ((E q).ground.μ.map (fun z ↦ Sum.inl (Quantal.winner (fun a ↦ baseScore q a+errors q z a)) :
          Ω → Fin N ⊕ Unit)).real A|} ≤
      epsilon q + ∑ j, Transactions.bracketPrice (b q j) (Q q j) +
        ((N : ℝ)*((N : ℝ)-1)/2)*(scoreError q/scale q) := by
  intro Ω _ N n T Λ J _ _ _ Cases E H hH y hadapt g hg v defect f clearance b Q L entering mode
    comparison epsilon hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect hstart
    hmodes hmode hlip hclose hyphys c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi
    baseScore errors prior _ scale scoreError scalePos scoreErrorPos errorMeas errorLaw
    htimes hreleases before qualifies windowGuard prefixScore offset valueError calibration
    prefixMargin scoreBudget
  let danger := fun q ↦ {z | GumbelComparison.nearTie (baseScore q) (errors q z) (scoreError q)}
  let price := fun q ↦ ((N : ℝ)*((N : ℝ)-1)/2)*(scoreError q/scale q)
  have dangerMeas (q) : MeasurableSet (danger q) :=
    (GumbelComparison.nearTie_measurable (baseScore q) (scoreError q)).preimage (errorMeas q)
  have dangerMass (q) : (E q).ground.μ.real (danger q) ≤ price q := by
    have hp := GumbelComparison.nearTie_probability (scalePos q) (scoreErrorPos q) (baseScore q)
    simp only [Fintype.card_fin] at hp
    rw [← errorLaw q, Measure.real, Measure.map_apply (errorMeas q)
      (GumbelComparison.nearTie_measurable (baseScore q) (scoreError q))] at hp
    exact hp
  have cutMass (q) : 1-(epsilon q+price q) ≤ (E q).ground.μ.real (cap q \ danger q) := by
    have hd := le_measureReal_sdiff (μ := (E q).ground.μ) (s₁ := cap q) (s₂ := danger q)
    linarith [hcap q, dangerMass q]
  have records := @Transactions.family_full_native_prefix Ω _ N n T Λ J _ _ _ Cases E H hH
    y hadapt g hg v defect f clearance b Q L entering mode comparison
    (fun q ↦ epsilon q+price q) hL he hm hc hQ hb hpos
    (fun q ↦ cap q \ danger q) (fun q ↦ (hcapm q).diff (dangerMeas q)) cutMass
    (fun q z hz ↦ budget q z hz.1) (fun q z hz ↦ href q z hz.1)
    (fun q z hz ↦ hrefdriver q z hz.1) (fun q z hz ↦ hdefect q z hz.1)
    (fun q z hz ↦ hstart q z hz.1) (fun q z hz ↦ hmodes q z hz.1)
    (fun q z hz ↦ hmode q z hz.1) (fun q z hz ↦ hlip q z hz.1)
    hclose hyphys c K guardMod scoreMod hgm hsm
    (fun q z hz ↦ guardLip q z hz.1) (fun q z hz ↦ scoreLip q z hz.1)
    lo hi (fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) (fun q z hz ↦ htimes q z hz.1) (fun q z hz ↦ hreleases q z hz.1)
    (fun q z hz ↦ before q z hz.1) (fun q z hz ↦ qualifies q z hz.1) (by
      intro q z hz k hk t ht j hj
      refine ⟨windowGuard q z hz.1 k hk t ht, ?_⟩
      have hw := abs_le.mp (calibration q z hz.1 k hk t ht ((fun q z k ↦ if k = K q then Quantal.winner (fun a ↦ baseScore q a+errors q z a) else prior q z k) q z k))
      have hjc := abs_le.mp (calibration q z hz.1 k hk t ht j)
      by_cases hquery : k = K q
      · subst k
        simp only [↓reduceIte] at hw hj
        have gap := GumbelComparison.strict_gap hz.2 j hj
        have bill := scoreBudget q j (Quantal.winner (fun a ↦ baseScore q a+errors q z a))
        simp only [↓reduceIte] at hw hjc ⊢
        linarith [hw.1, hjc.2]
      · have bill := prefixMargin q z hz.1 k hk hquery t ht j (by simpa only [hquery, ite_false] using hj)
        simp only [hquery, ite_false] at hw hjc ⊢
        linarith [hw.1, hjc.2])
  intro q
  constructor
  · intro i
    have hm : MeasurableSet {e : Fin N → ℝ | Quantal.winner (fun a ↦ baseScore q a+e a) = i} :=
      (Quantal.winner_measurable (baseScore q)) (measurableSet_singleton i)
    have hp := GumbelComparison.logit_finite (scalePos q) (baseScore q) i
    unfold Quantal.response at hp
    rw [← errorLaw q, Measure.real, Measure.map_apply (errorMeas q) hm] at hp
    exact hp
  · obtain ⟨good,hgood,_hsub,mass,same⟩ := records q
    let native := fun z ↦ ((E q).supportRecord (H q) (c q) (K q) z).2
    let comparisonLabel : Ω → Fin N ⊕ Unit := fun z ↦
      Sum.inl (Quantal.winner (fun a ↦ baseScore q a+errors q z a))
    have hn : Measurable native := ((E q).support_record_measurable (H q) (c q) (K q)).snd
    have hr : Measurable comparisonLabel := measurable_inl.comp
      ((Quantal.winner_measurable (baseScore q)).comp (errorMeas q))
    have eventBound (A : Set (Fin N ⊕ Unit)) (hA : MeasurableSet A) :
        |((E q).ground.μ.map native).real A-((E q).ground.μ.map comparisonLabel).real A| ≤
          epsilon q+∑ j, Transactions.bracketPrice (b q j) (Q q j)+price q := by
      rw [Measure.real, Measure.map_apply hn hA, Measure.real, Measure.map_apply hr hA]
      apply Transactions.event_error_on_good (E q).ground.μ _ _ good hgood
      · have hh := min_le_right 1 (epsilon q+price q+∑ j, Transactions.bracketPrice (b q j) (Q q j))
        linarith
      · intro z hz
        obtain ⟨t,_ht,heq⟩ := same z hz (K q) le_rfl
        have heq' := congrArg Prod.snd heq
        simp only [↓reduceIte] at heq'
        change native z ∈ A ↔ comparisonLabel z ∈ A
        change native z = comparisonLabel z at heq'
        rw [heq']
    apply csSup_le
    · exact ⟨0,∅,MeasurableSet.empty,by simp⟩
    · rintro r ⟨A,hA,rfl⟩
      exact eventBound A hA

end
end MindFormal.GumbelNative
