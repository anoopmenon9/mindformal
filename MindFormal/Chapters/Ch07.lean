import MindFormal.Chapters.Ch07.CompletePracticeCounts
import MindFormal.Chapters.Ch07.DevaluationComparison
import MindFormal.Chapters.Ch07.DevaluationCounts
import MindFormal.Chapters.Ch07.EvaluatedPractice
import MindFormal.Chapters.Ch07.ExtinctionAcquisition
import MindFormal.Chapters.Ch07.ExtinctionCases
import MindFormal.Chapters.Ch07.ExtinctionWriter
import MindFormal.Chapters.Ch07.FinitePracticePower
import MindFormal.Chapters.Ch07.HeldPracticeRace
import MindFormal.Chapters.Ch07.LogarithmicPractice
import MindFormal.Chapters.Ch07.NativePractice
import MindFormal.Chapters.Ch07.PracticeCorners
import MindFormal.Chapters.Ch07.PracticeCounts
import MindFormal.Chapters.Ch07.PracticeMedian
import MindFormal.Chapters.Ch07.PracticeOpen
import MindFormal.Chapters.Ch07.PracticeRoutes
import MindFormal.Chapters.Ch07.PracticeSequence
import MindFormal.Chapters.Ch07.PracticeThresholds
import MindFormal.Chapters.Ch07.ResponseRecovery
import MindFormal.Chapters.Ch07.SavingsRead
import MindFormal.Chapters.Ch07.SavingsTransfer
import MindFormal.Chapters.Ch07.SequenceRead
import MindFormal.Chapters.Ch07.SpacingTransfer
import MindFormal.Chapters.Ch07.SpacingTwoRates
import MindFormal.Chapters.Ch07.SpacingPeak
import MindFormal.Chapters.Ch07.SpacingReadCurve
import MindFormal.Chapters.Ch07.SpacingSpectrum
import MindFormal.Chapters.Ch07.SpacingConvolution
import MindFormal.Chapters.Ch07.NeutralComparison
import MindFormal.Chapters.Ch07.SpacingRead
import MindFormal.Chapters.Ch07.RecallCrossover
import MindFormal.Chapters.Ch07.ClauseProofs
import MindFormal.Chapters.Ch07.RecallControl
import MindFormal.Chapters.Ch07.Landscape
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch07.PairingHistory
import MindFormal.Chapters.Ch07.OrderedHistory
import MindFormal.Chapters.Ch07.RateSpectra
import MindFormal.Chapters.Ch07.CouplingReads
import MindFormal.Chapters.Ch07.ReadComparisons
import MindFormal.Chapters.Ch07.RecallSeparation
import MindFormal.Chapters.Ch07.FrontierNoise
import MindFormal.Chapters.Ch07.LogRetention
import MindFormal.Chapters.Ch07.BlockRows
import MindFormal.Chapters.Ch07.ActRace
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 7's statements: every theorem tagged for a chapter 7 entry (RC1 to RC5, in
`proofs/connections_recall_1897.md`; 12.27 to 12.30, in `derivations/09-learning.md`), with its
reading (its docstring) and its tag. A theorem
about noise applies its general form (`…_general`, for any case of noise meeting the interface)
at constant noise. The general forms, and the definitions and lemmas the clause theorems use,
are in `Chapters/Ch07/ClauseProofs`.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-! ### RC1 -/

/-- RC1 clause 1 ((RC1.1)-(RC1.2)); ORDER O19. Admission-and-adapter: experiment (its drift: gain
M, presence c, binding β, trace rates λ) and a verified continuing reference R of its drift on
horizon H, the history's input and native mode its own, every writer, trace and native event
continuing. Own conditions: a receiver i and a time 0 ≤ t ≤ H. Supplied step: none. Conclusion:
(RC1.1) every II drift of receiver i's incoming row is 𝐝_k−(𝖫W_i)_k, with the row loss
𝖫=M{(1−β)𝒞x^T+βx_iId} (`rowLoss`) and forcing 𝐝=M𝒞{(1−β)e_i+βx_i} (`rowForcing`); (RC1.2) the
row's backward propagator U to t, the chronological exponential of −𝖫 with
U(z)=Id−∫_z^tU(s)𝖫(s)ds on [0,t] (`mmul`, `idm`), exists, is continuous, and is the only array
continuous on [0,t] solving that equation, and the reference row (`row`) is
W_i(t)=U(0)W_i(0)+∫_0^tU(z)𝐝(z)dz (`mvec`): the forward link (the target's row at the cue) and
the reverse link (the cue's row at the target) are both given by the one history, with no
symmetry premise; and every trace is r_j(λ,t)=e^{-λt}r_j(λ,0)+λ∫_0^te^{-λ(t−z)}x_j(z)dz. -/
@[clause "12.19" 1]
theorem result_RC1_clause_1 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    (∀ s k, assembledDrift experiment.data.toPhysicalBrownianData.data (R.input s) (R.mode s)
        (R.path.IccExtend H.coe_nonneg s) (.inl (i, k)) =
      R.rowForcing i s k - mvec (R.rowLoss i s) (R.row i s) k) ∧
    (∃ U : ℝ → Fin N → Fin N → ℝ, Continuous U ∧
      (∀ z ∈ Icc 0 t, ∀ a c, U z a c = idm a c - ∫ s in z..t, mmul (U s) (R.rowLoss i s) a c) ∧
      (∀ U' : ℝ → Fin N → Fin N → ℝ, ContinuousOn U' (Icc 0 t) →
        (∀ z ∈ Icc 0 t, ∀ a c,
          U' z a c = idm a c - ∫ s in z..t, mmul (U' s) (R.rowLoss i s) a c) →
        ∀ z ∈ Icc 0 t, U' z = U z) ∧
      ∀ k, R.row i t k =
        mvec (U 0) (R.row i 0) k + ∫ z in (0:ℝ)..t, mvec (U z) (R.rowForcing i z) k) ∧
    (∀ (j : Fin N) (l : Λ), mindTrace (R.path.IccExtend H.coe_nonneg t) j l =
      Real.exp (-experiment.data.toPhysicalBrownianData.data.rate l * t) *
          mindTrace (R.path.IccExtend H.coe_nonneg 0) j l +
        experiment.data.toPhysicalBrownianData.data.rate l * ∫ z in (0:ℝ)..t,
          Real.exp (-experiment.data.toPhysicalBrownianData.data.rate l * (t - z)) *
            mindActivity (R.path.IccExtend H.coe_nonneg z) j) :=
  result_RC1_clause_1_general experiment.toNoise R i ht0 htH

/-- RC1 clause 2 (RC1.2a); ORDER O19. Admission-and-adapter: experiment and a verified continuing
reference R on horizon H. Own conditions: a receiver i and a time 0 ≤ t ≤ H. Supplied step: none.
Conclusion: with the row's unique backward propagator U to t (clause 1), each directed
coordinate's reference change Δ^refW_ik(t)=W_ik(t)−W_ik(0) is exactly
[(U(0)−Id)W_i(0)+∫_0^tU(z)𝐝(z)dz]_k, and the link gains net reference strength, keeps it or loses
it exactly as that number is positive, zero or negative. -/
@[clause "12.19" 2]
theorem result_RC1_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    ∃ U : ℝ → Fin N → Fin N → ℝ, Continuous U ∧
      (∀ z ∈ Icc 0 t, ∀ a c, U z a c = idm a c - ∫ s in z..t, mmul (U s) (R.rowLoss i s) a c) ∧
      (∀ U' : ℝ → Fin N → Fin N → ℝ, ContinuousOn U' (Icc 0 t) →
        (∀ z ∈ Icc 0 t, ∀ a c,
          U' z a c = idm a c - ∫ s in z..t, mmul (U' s) (R.rowLoss i s) a c) →
        ∀ z ∈ Icc 0 t, U' z = U z) ∧
      ∀ k, (let Δ := mvec (fun a c ↦ U 0 a c - idm a c) (R.row i 0) k +
          ∫ z in (0:ℝ)..t, mvec (U z) (R.rowForcing i z) k
        R.row i t k - R.row i 0 k = Δ ∧ (R.row i 0 k < R.row i t k ↔ 0 < Δ) ∧
          (R.row i t k = R.row i 0 k ↔ Δ = 0) ∧ (R.row i t k < R.row i 0 k ↔ Δ < 0)) :=
  result_RC1_clause_2_general experiment.toNoise R i ht0 htH

/-- RC1 clause 7 (RC1.6); ORDER O19. Admission-and-adapter: two families of admitted experiments
on one probability space, E k (the history with k pairings) and F d (the delay d), each with its
own instance, ground, world and start. Own conditions: the target i; each experiment's probe
window [a k, b k] or [ad d, bd d]; bounds L k ≤ p_k ≤ U k and Ld d ≤ p(d) ≤ Ud d on the recall
probabilities (`recallProbability`: the chance that i reaches its experiment's awareness level in
the window, onset included), for instance RC1.4's; a criterion π and a successful delay d0.
Supplied step: none. Conclusion: with N_* the first count whose probability is at least π and d_*
the first delay at or after d0 whose probability is below π (`firstCount`, `firstDelay`: infima,
infinite when the set is empty), inf{k : U_k ≥ π} ≤ N_* ≤ inf{k : L_k ≥ π} and inf{d ≥ d0 : L(d)
< π} ≤ d_* ≤ inf{d ≥ d0 : U(d) < π}; no monotonicity of the probability in count or delay is
used, and the failure set need not be an interval. -/
@[clause "12.19" 7]
theorem result_RC1_clause_7 (E : ℕ → AdmittedExperiment Ω N n T Λ J)
    (F : ℝ → AdmittedExperiment Ω N n T Λ J) (i : Fin N) (a b : ℕ → ℝ) (ad bd : ℝ → ℝ)
    (L U : ℕ → ℝ) (Ld Ud : ℝ → ℝ) (π d0 : ℝ)
    (bounds : ∀ k, L k ≤ recallProbability (E k).data.toPhysicalBrownianData i (a k) (b k) ∧
      recallProbability (E k).data.toPhysicalBrownianData i (a k) (b k) ≤ U k)
    (boundsd : ∀ dl,
      Ld dl ≤ recallProbability (F dl).data.toPhysicalBrownianData i (ad dl) (bd dl) ∧
      recallProbability (F dl).data.toPhysicalBrownianData i (ad dl) (bd dl) ≤ Ud dl) :
    let p := fun k ↦ recallProbability (E k).data.toPhysicalBrownianData i (a k) (b k)
    let pd := fun dl ↦ recallProbability (F dl).data.toPhysicalBrownianData i (ad dl) (bd dl)
    firstCount (fun k ↦ π ≤ U k) ≤ firstCount (fun k ↦ π ≤ p k) ∧
    firstCount (fun k ↦ π ≤ p k) ≤ firstCount (fun k ↦ π ≤ L k) ∧
    firstDelay d0 (fun dl ↦ Ld dl < π) ≤ firstDelay d0 (fun dl ↦ pd dl < π) ∧
    firstDelay d0 (fun dl ↦ pd dl < π) ≤ firstDelay d0 (fun dl ↦ Ud dl < π) :=
  first_bounds _ L U _ Ld Ud π d0 bounds boundsd

/-! ### RC2 -/

/-- RC2 clause 1 (paragraph 1: three causes of a failed return, the entering-activity cause
exhibited); ORDER O19. Admission-and-adapter: a completed Brownian ground G of eight sources;
nothing else. Two control members built from data and admitted by kernel-decided checks
(`controlExperiment` on `recallEarly_facts` and `recallLate_facts`; the data in
`Example/RecallEarlyCertificate` and `Example/RecallLateCertificate`): RC1's neutral two-content
family with c ≡ 0 and zero residue, the target 0 and the cue 1, one trace (λ = 1), ψ = [z]₊,
D(u,q,v) = u + q, M = 1, β = 1/2, σ = ν = 1, g = 1/100, Y = O = x with bars two and three, eight
independent innovations of one positive size; every relation starts at zero, activities and
traces at 1/100, values at zero; a joint presentation of input four for 1/2, a blank (1/8 in the
early member, 1/2 in the late one), then a cue-only probe of input one for 1/8; awareness level
133/1000. Each member's own reference is enclosed by a certificate the kernel checks and carried
to the actual run by the corridor at error 10⁻⁵, with no native focus. Supplied step: none.
Conclusion: a falling support with the load fixed, or a growing load with a fixed positive
support, lowers the share (the first two causes); in both members' references every relation, the
tested link included, is zero at every time (`control_relations_zero`), and at every probe time
before its end the target's competing load is σ+ψ(1) = 2 in both; yet on an event of probability
at least 99/100 the early member's target reaches awareness at its probe's onset 5/8, while on an
event of probability at least 99/100 the late member's target stays below awareness throughout
its probe [1,9/8]: the changed entering activity alone turns recall into failure, with the tested
link and the load unchanged. The members' amplitude is their constant loading, so each run is that
member on its own noise. The recall-failure statements of the other causes are
result_RC2_clause_1_thresholds and result_RC2_clause_1_actual. -/
@[clause "12.20" 1]
theorem result_RC2_clause_1 (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    (∀ {X1 X2 G1 G2 : ℝ}, 0 ≤ X1 → 0 ≤ X2 → 0 < G1 → 0 < G2 →
      (X2 < X1 → G2 = G1 → X2 / (X2 + G2) < X1 / (X1 + G1)) ∧
      (0 < X1 → X2 = X1 → G1 < G2 → X2 / (X2 + G2) < X1 / (X1 + G1))) ∧
    (∀ t ∈ Icc 0 (recallEarlyRational.horizon recallEarly_facts.wellPosed : ℝ), ∀ i j,
      mindRelation ((recallEarlyRational.reference recallEarly_facts.admissible
        recallEarly_facts.wellPosed).path.IccExtend
          (recallEarlyRational.horizon recallEarly_facts.wellPosed).coe_nonneg t) i j = 0) ∧
    (∀ t ∈ Icc 0 (recallLateRational.horizon recallLate_facts.wellPosed : ℝ), ∀ i j,
      mindRelation ((recallLateRational.reference recallLate_facts.admissible
        recallLate_facts.wellPosed).path.IccExtend
          (recallLateRational.horizon recallLate_facts.wellPosed).coe_nonneg t) i j = 0) ∧
    (∀ s ∈ Ico ((5/8 : ℚ) : ℝ) (((5/8 : ℚ) : ℝ) + 1/8),
      (recallEarlyRational.reference recallEarly_facts.admissible
        recallEarly_facts.wellPosed).rest 0 s = 2) ∧
    (∀ s ∈ Ico ((1 : ℚ) : ℝ) (((1 : ℚ) : ℝ) + 1/8),
      (recallLateRational.reference recallLate_facts.admissible
        recallLate_facts.wellPosed).rest 0 s = 2) ∧
    (∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (controlExperiment recallEarly_facts G hG).data.toPhysicalBrownianData
      S.reads.awarenessBar ≤ mindActivity ((S.globalData z).state (5/8)) 0) ∧
    (∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (controlExperiment recallLate_facts G hG).data.toPhysicalBrownianData
      ∀ s ∈ Icc (1 : ℝ) (9/8),
        mindActivity ((S.globalData z).state s) 0 < S.reads.awarenessBar) :=
  ⟨fun hX1 hX2 hG1 hG2 ↦ share_two_causes hX1 hX2 hG1 hG2, control_relations_zero recallEarly_facts,
    control_relations_zero recallLate_facts, control_probe_load recallEarly_facts (by decide),
    control_probe_load recallLate_facts (by decide), recallEarly_witness G hG,
    recallLate_witness G hG⟩

omit [Fintype J] in
/-- RC2 clause 1 (paragraph 1's causes, by paragraph 3's held-target test); ORDER O22. Every part
moving. Admission-free: any instance I of the equations (ν, σ, g > 0 by `ActivityParameters`) and
any verified continuing references of its drift, every writer, trace, value and native event
continuing. Supplied step: none; noise-free. Conclusion. (i) On a probe [p,p+ℓ] (p ≥ 0, ℓ > 0, p+ℓ ≤
H) on which the target's complete support X and load G (`useful`, `rest`) are constant, with
entering activity x < α: the reference reaches α in the probe exactly when the need
(α-e^{-νℓ}x)/(1-e^{-νℓ}) (`probeNeed`) is at most c=X/(X+G)-g; exactly when the load is at most
X(1-g-need)/(g+need); exactly when g+need < 1 and the support is at least G(g+need)/(1-g-need);
exactly when c > α and the duration is at least ν⁻¹log((c-x)/(c-α)); and exactly when the entering
activity is at least α-(c-α)(e^{νℓ}-1). (ii) The need exceeds α and falls strictly as the probe
lengthens or the entering activity rises (x < α); the share rises strictly with the support at a
positive load and falls strictly with the load at a positive support. So with the other three held,
a falling support, a growing load, a shorter probe or a lower entering activity turns recall into
failure exactly when it crosses its threshold. (iii) For any two references and probes [p1,p1+ℓ1],
[p2,p2+ℓ2] with ℓ2 ≤ ℓ1, a second entering activity at most the first and a second share at most the
first at every elapsed time, the second probe margin is at most the first: the same or a smaller
support never recovers recall through a lower entering activity or a shorter probe. -/
@[clause "12.20" 1]
theorem result_RC2_clause_1_thresholds (I : EquationInstance N n T Λ J) {H : ℝ≥0} :
    (∀ (R : LearningReference I.drift H) (i : Fin N) {p ℓ X G α : ℝ}, 0 ≤ p → 0 < ℓ →
      p + ℓ ≤ H → (∀ s ∈ Ioc p (p + ℓ), R.useful i s = X ∧ R.rest i s = G) →
      mindActivity (R.path.IccExtend H.coe_nonneg p) i < α →
      let ν := I.drift.activity.ν
      let g := I.drift.activity.g
      let x := mindActivity (R.path.IccExtend H.coe_nonneg p) i
      let need := probeNeed ν α x ℓ
      let c := X / (X + G) - g
      ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔ need ≤ c) ∧
      (need ≤ c ↔ G ≤ X * (1 - g - need) / (g + need)) ∧
      (need ≤ c ↔ g + need < 1 ∧ G * (g + need) / (1 - g - need) ≤ X) ∧
      (need ≤ c ↔ α < c ∧ ν⁻¹ * Real.log ((c - x) / (c - α)) ≤ ℓ) ∧
      (need ≤ c ↔ α - (c - α) * (Real.exp (ν * ℓ) - 1) ≤ x)) ∧
    (∀ α x : ℝ, x < α →
      (∀ ℓ, 0 < ℓ → α < probeNeed I.drift.activity.ν α x ℓ) ∧
      (∀ ℓ1 ℓ2, 0 < ℓ1 → ℓ1 < ℓ2 →
        probeNeed I.drift.activity.ν α x ℓ2 < probeNeed I.drift.activity.ν α x ℓ1) ∧
      (∀ ℓ x', 0 < ℓ → x' < x →
        probeNeed I.drift.activity.ν α x ℓ < probeNeed I.drift.activity.ν α x' ℓ)) ∧
    (∀ {X1 X2 G1 G2 : ℝ}, 0 ≤ X1 → 0 ≤ X2 → 0 < G1 → 0 < G2 →
      (X2 < X1 → G2 = G1 → X2 / (X2 + G2) < X1 / (X1 + G1)) ∧
      (0 < X1 → X2 = X1 → G1 < G2 → X2 / (X2 + G2) < X1 / (X1 + G1))) ∧
    (∀ (R1 R2 : LearningReference I.drift H) (i : Fin N) {α p1 p2 ℓ1 ℓ2 : ℝ}, 0 ≤ p1 → 0 ≤ p2 →
      0 ≤ ℓ2 → ℓ2 ≤ ℓ1 → p1 + ℓ1 ≤ H → p2 + ℓ2 ≤ H →
      mindActivity (R2.path.IccExtend H.coe_nonneg p2) i ≤
        mindActivity (R1.path.IccExtend H.coe_nonneg p1) i →
      (∀ u ∈ Icc 0 ℓ2, R2.useful i (p2 + u) / (R2.useful i (p2 + u) + R2.rest i (p2 + u)) ≤
        R1.useful i (p1 + u) / (R1.useful i (p1 + u) + R1.rest i (p1 + u))) →
      R2.probeMargin i α p2 ℓ2 ≤ R1.probeMargin i α p1 ℓ1) := by
  refine ⟨fun R i p ℓ X G α hp hℓ hpℓ hconst hentry ↦ ?_,
    fun α x hx ↦ probeNeed_order I.drift.activity.ν_pos hx,
    fun hX1 hX2 hG1 hG2 ↦ share_two_causes hX1 hX2 hG1 hG2,
    fun R1 R2 i α p1 p2 ℓ1 ℓ2 hp1 hp2 hℓ2 h12 hH1 hH2 he hs ↦
      R1.probeMargin_mono R2 i hp1 hp2 hℓ2 h12 hH1 hH2 he hs⟩
  intro ν g x need c
  have hX : 0 ≤ X := by
    rw [← (hconst (p + ℓ) ⟨by linarith, le_rfl⟩).1]; exact R.useful_nonneg i _
  have hG : 0 < G := by
    rw [← (hconst (p + ℓ) ⟨by linarith, le_rfl⟩).2]; exact R.rest_pos i _
  have hx : 0 ≤ x := (R.physical _).1 i
  exact ⟨R.constant_probe i hp hℓ hpℓ hconst hentry,
    probe_thresholds I.drift.activity.ν_pos hℓ hx hentry hX hG I.drift.activity.g_pos⟩

/-- RC2 clause 1 (the causes on the actual run, RC1.9's margins); ORDER O22. Every part moving.
Admission-and-adapter: two admitted applications C1, C2 (the two conditions) for any cases of noise
meeting the interface, each with a continuing-learning reference and its corridor control (errors
E1, E2, failures ε1, ε2). Own conditions: the target i, the level α, probes [p1,p1+ℓ1] and
[p2,p2+ℓ2] within the horizons. Supplied step: none. Conclusion: if every preparation's reference
probe margin exceeds E1 in the first and is below -E2 in the second (as when a falling support, a
growing load, a shorter probe or a lower entering activity crosses its threshold by more than the
allowances), the first's actual activity reaches α in its probe on its whole corridor event, so with
probability at least 1-ε1, and the second's stays below α throughout its probe on its event, so it
reaches α with probability at most ε2. -/
@[clause "12.20" 1]
theorem result_RC2_clause_1_actual {Ω' : Type*} [MeasurableSpace Ω']
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    {𝒩' : NoiseCase Ω' (CoordinateIndex (Fin N) n T Λ) J}
    (C1 : NoiseLearning Ω N n T Λ J 𝒩) (C2 : NoiseLearning Ω' N n T Λ J 𝒩') (i : Fin N)
    {α p1 ℓ1 p2 ℓ2 : ℝ} (hp1 : 0 ≤ p1) (hℓ1 : 0 ≤ ℓ1) (hH1 : p1 + ℓ1 ≤ C1.horizon)
    (hp2 : 0 ≤ p2) (hℓ2 : 0 ≤ ℓ2) (hH2 : p2 + ℓ2 ≤ C2.horizon)
    (m1 : ∀ z ∈ C1.run.good, C1.control.error < (C1.reference z).probeMargin i α p1 ℓ1)
    (m2 : ∀ z ∈ C2.run.good, (C2.reference z).probeMargin i α p2 ℓ2 < -C2.control.error) :
    let hit1 := {z | ∃ τ ∈ Icc 0 ℓ1, α ≤ C1.run.coordinate z (.inr (.inl i)) (p1 + τ)}
    let hit2 := {z | ∃ τ ∈ Icc 0 ℓ2, α ≤ C2.run.coordinate z (.inr (.inl i)) (p2 + τ)}
    C1.run.good ⊆ hit1 ∧ 1 - C1.control.failure ≤ C1.experiment.data.μ.real hit1 ∧
    hit2 ⊆ C2.run.goodᶜ ∧ C2.experiment.data.μ.real hit2 ≤ C2.control.failure :=
  let h1 := (result_RC2_clause_5_live_general C1 i hp1 hℓ1 hH1).1 m1
  let h2 := (result_RC2_clause_5_live_general C2 i hp2 hℓ2 hH2).2 m2
  ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- RC2 clause 2 (RC2.1); ORDER O19, restated O22 on actual noisy states. Every part moving.
Admission-and-adapter: two experiments E1, E2 of one admitted mind (E2's instance is E1's; the two
delay conditions) for any cases of noise meeting the interface. Own conditions: the target i; for
the references, two verified continuing references R1, R2 of the mind's drift and probe times t1,
t2; for the actual run, realizations z1 of E1 and z2 of E2 and times s1, s2 ≥ 0. Supplied step:
none. Conclusion, on the references and, pathwise, on the actual noisy states: with X^k the target's
complete transformed support (`useful`, `runUseful`), G^k the floor plus every competitor's
transformed input (`rest`, `runRest`) and Δ the second share X/(X+G) less the first,
Δ=(G¹ΔX-X¹ΔG)/((X¹+G¹)(X²+G²)), X¹=0 included; Δ is positive, zero or negative exactly as G¹ΔX-X¹ΔG
is; a weakly larger share gives a weakly larger complete target [share-g]₊ (`target`, `runTarget`);
and two shares both at most g give two zero targets, so a strict share change can leave the target
unchanged. -/
@[clause "12.20" 2]
theorem result_RC2_clause_2 {Ω' : Type*} [MeasurableSpace Ω']
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    {𝒩' : NoiseCase Ω' (CoordinateIndex (Fin N) n T Λ) J}
    (E1 : NoiseExperiment Ω N n T Λ J 𝒩) (E2 : NoiseExperiment Ω' N n T Λ J 𝒩')
    (hmind : E2.mind = E1.mind) {H : ℝ≥0} (R1 R2 : LearningReference E1.mind.drift H) (i : Fin N)
    (t1 t2 : ℝ) (z1 : Ω) (z2 : Ω') (s1 s2 : ℝ) :
    (let g := E1.mind.drift.activity.g
     let X1 := R1.useful i t1
     let X2 := R2.useful i t2
     let G1 := R1.rest i t1
     let G2 := R2.rest i t2
     let Δ := X2 / (X2 + G2) - X1 / (X1 + G1)
     let num := G1 * (X2 - X1) - X1 * (G2 - G1)
     Δ = num / ((X1 + G1) * (X2 + G2)) ∧ (0 < Δ ↔ 0 < num) ∧ (Δ = 0 ↔ num = 0) ∧
     (Δ < 0 ↔ num < 0) ∧
     (X1 / (X1 + G1) ≤ X2 / (X2 + G2) → R1.target i t1 ≤ R2.target i t2) ∧
     (X1 / (X1 + G1) ≤ g → X2 / (X2 + G2) ≤ g → R1.target i t1 = 0 ∧ R2.target i t2 = 0)) ∧
    (let P1 := E1.data.toPhysicalNoiseData.globalData z1
     let P2 := E2.data.toPhysicalNoiseData.globalData z2
     let g := E1.mind.drift.activity.g
     let X1 := runUseful P1 i s1
     let X2 := runUseful P2 i s2
     let G1 := runRest P1 i s1
     let G2 := runRest P2 i s2
     let Δ := X2 / (X2 + G2) - X1 / (X1 + G1)
     let num := G1 * (X2 - X1) - X1 * (G2 - G1)
     Δ = num / ((X1 + G1) * (X2 + G2)) ∧ (0 < Δ ↔ 0 < num) ∧ (Δ = 0 ↔ num = 0) ∧
     (Δ < 0 ↔ num < 0) ∧
     (X1 / (X1 + G1) ≤ X2 / (X2 + G2) → runTarget P1 i s1 ≤ runTarget P2 i s2) ∧
     (X1 / (X1 + G1) ≤ g → X2 / (X2 + G2) ≤ g →
       runTarget P1 i s1 = 0 ∧ runTarget P2 i s2 = 0)) := by
  refine ⟨result_RC2_clause_2_general E1 R1 R2 i t1 t2, ?_⟩
  have hg : (E2.data.toPhysicalNoiseData.globalData z2).data.activity.g =
      (E1.data.toPhysicalNoiseData.globalData z1).data.activity.g := by
    change E2.mind.drift.activity.g = E1.mind.drift.activity.g
    rw [hmind]
  exact run_share_separation _ _ hg i s1 s2

/-- RC2 clause 3 (RC2.2 and the entering-activity term); ORDER O19, restated O22 on actual noisy
states. Every part moving. Admission-and-adapter: two experiments E1, E2 of one admitted mind (the
two delay conditions) for any cases of noise meeting the interface. Own conditions: the target i,
the cue c; for the references, R1, R2, probe onsets p1, p2 ≥ 0 and an elapsed time τ ≥ 0 with p1+τ,
p2+τ ≤ H; for the actual run, realizations z1, z2, times s1, s2, actual probe onsets q1, q2 ≥ 0 and
an elapsed time σ ≥ 0. Supplied step: none. Conclusion, on the references and, pathwise, on the
actual noisy states: the raw-input change is exactly x¹_cΔW_ic (the tested link) plus the rest
W²_icΔx_c+Δe_i+Δ𝓡_i+Σ_{j≠c}(x¹_jΔW_ij+W²_ijΔx_j); each support is ψ of its raw input, and their
change is q times the tested-link term plus q times the rest for a divided difference q ≥ 0 of ψ,
zero when the raw inputs coincide, so the omitted support contribution is exactly q times the rest
and vanishes when the rest does (matching the other support suffices). The reference activities
differ by e^{-ντ} times the entering difference plus ν times the difference of the complete targets'
convolutions; the actual activities differ by e^{-νσ} times the entering difference, ν times the
difference of the actual complete targets' convolutions, and the differences of the exponentially
filtered increments of the target's own innovations and floor pushes (`expFilter`): a two-part
account must also match the entering activity, and for probability the innovations. -/
@[clause "12.20" 3]
theorem result_RC2_clause_3 {Ω' : Type*} [MeasurableSpace Ω']
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    {𝒩' : NoiseCase Ω' (CoordinateIndex (Fin N) n T Λ) J}
    (E1 : NoiseExperiment Ω N n T Λ J 𝒩) (E2 : NoiseExperiment Ω' N n T Λ J 𝒩')
    (hmind : E2.mind = E1.mind) {H : ℝ≥0} (R1 R2 : LearningReference E1.mind.drift H)
    (i c : Fin N) {p1 p2 τ : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hτ : 0 ≤ τ) (h1 : p1 + τ ≤ H)
    (h2 : p2 + τ ≤ H) (z1 : Ω) (z2 : Ω') (s1 s2 : ℝ) {q1 q2 σ : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hσ : 0 ≤ σ) :
    (let d := E1.mind.drift
     let s1 := R1.path.IccExtend H.coe_nonneg (p1 + τ)
     let s2 := R2.path.IccExtend H.coe_nonneg (p2 + τ)
     let e1 := fun j ↦ d.drive (R1.input (p1 + τ) j) (R1.mode (p1 + τ) j) (mindValue s1 j)
     let e2 := fun j ↦ d.drive (R2.input (p2 + τ) j) (R2.mode (p2 + τ) j) (mindValue s2 j)
     let r1 := fun j ↦ d.residue (mindTrace s1 j)
     let r2 := fun j ↦ d.residue (mindTrace s2 j)
     let I1 := rawInput e1 r1 (mindRelation s1) (mindActivity s1) i
     let I2 := rawInput e2 r2 (mindRelation s2) (mindActivity s2) i
     let link := mindActivity s1 c * (mindRelation s2 i c - mindRelation s1 i c)
     let rest := mindRelation s2 i c * (mindActivity s2 c - mindActivity s1 c) + (e2 i - e1 i) +
       (r2 i - r1 i) + ∑ j ∈ Finset.univ.erase c, (mindActivity s1 j *
         (mindRelation s2 i j - mindRelation s1 i j) + mindRelation s2 i j *
           (mindActivity s2 j - mindActivity s1 j))
     let ν := d.activity.ν
     let a1 := fun u ↦ mindActivity (R1.path.IccExtend H.coe_nonneg (p1 + u)) i
     let a2 := fun u ↦ mindActivity (R2.path.IccExtend H.coe_nonneg (p2 + u)) i
     I2 - I1 = link + rest ∧
     R1.useful i (p1 + τ) = d.transform.ψ I1 ∧ R2.useful i (p2 + τ) = d.transform.ψ I2 ∧
     (∃ q : ℝ, 0 ≤ q ∧ R2.useful i (p2 + τ) - R1.useful i (p1 + τ) = q * link + q * rest ∧
       (I1 = I2 → R2.useful i (p2 + τ) - R1.useful i (p1 + τ) = 0)) ∧
     a2 τ - a1 τ = Real.exp (-ν * τ) * (a2 0 - a1 0) +
       ν * ((∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) * R2.target i (p2 + u)) -
         ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) * R1.target i (p1 + u))) ∧
    (let P1 := E1.data.toPhysicalNoiseData.globalData z1
     let P2 := E2.data.toPhysicalNoiseData.globalData z2
     let d := E1.mind.drift
     let x1 := P1.state s1
     let x2 := P2.state s2
     let e1 := fun j ↦ d.drive (P1.input s1 j) (P1.pulse s1 j) (mindValue x1 j)
     let e2 := fun j ↦ d.drive (P2.input s2 j) (P2.pulse s2 j) (mindValue x2 j)
     let r1 := fun j ↦ d.residue (mindTrace x1 j)
     let r2 := fun j ↦ d.residue (mindTrace x2 j)
     let I1 := rawInput e1 r1 (mindRelation x1) (mindActivity x1) i
     let I2 := rawInput e2 r2 (mindRelation x2) (mindActivity x2) i
     let link := mindActivity x1 c * (mindRelation x2 i c - mindRelation x1 i c)
     let rest := mindRelation x2 i c * (mindActivity x2 c - mindActivity x1 c) + (e2 i - e1 i) +
       (r2 i - r1 i) + ∑ j ∈ Finset.univ.erase c, (mindActivity x1 j *
         (mindRelation x2 i j - mindRelation x1 i j) + mindRelation x2 i j *
           (mindActivity x2 j - mindActivity x1 j))
     let ν := d.activity.ν
     I2 - I1 = link + rest ∧
     runUseful P1 i s1 = d.transform.ψ I1 ∧ runUseful P2 i s2 = d.transform.ψ I2 ∧
     (∃ q : ℝ, 0 ≤ q ∧ runUseful P2 i s2 - runUseful P1 i s1 = q * link + q * rest ∧
       (I1 = I2 → runUseful P2 i s2 - runUseful P1 i s1 = 0)) ∧
     mindActivity (P2.state (q2 + σ)) i - mindActivity (P1.state (q1 + σ)) i =
       Real.exp (-ν * σ) * (mindActivity (P2.state q2) i - mindActivity (P1.state q1) i) +
       ν * ((∫ u in (0:ℝ)..σ, Real.exp (-ν * (σ - u)) * runTarget P2 i (q2 + u)) -
         ∫ u in (0:ℝ)..σ, Real.exp (-ν * (σ - u)) * runTarget P1 i (q1 + u)) +
       (expFilter ν (fun u ↦ P2.driver u.toNNReal (.inr (.inl i))) q2 σ -
         expFilter ν (fun u ↦ P1.driver u.toNNReal (.inr (.inl i))) q1 σ) +
       (expFilter ν (fun u ↦ P2.realPush u i) q2 σ -
         expFilter ν (fun u ↦ P1.realPush u i) q1 σ)) := by
  refine ⟨result_RC2_clause_3_general E1 R1 R2 i c hp1 hp2 hτ h1 h2, ?_⟩
  have hd : (E2.data.toPhysicalNoiseData.globalData z2).data =
      (E1.data.toPhysicalNoiseData.globalData z1).data := by
    change E2.mind.drift = E1.mind.drift
    rw [hmind]
  obtain ⟨a, b, c', d'⟩ := run_raw_input_split _ _ hd i c s1 s2
  exact ⟨a, b, c', d', run_activity_difference _ _ hd i hq1 hq2 hσ⟩

/-- RC2 clause 4 (RC2.3); ORDER O19. Own conditions: four matched probabilities p_ab of a scalar
comparison, the first index selecting the support path and the second the load path, each from
condition one or two (11.11's reflected passage values, or any reals). Supplied step: none.
Conclusion: the symmetric allocation Δsupport=((p21−p11)+(p22−p12))/2 and
Δload=((p12−p11)+(p22−p21))/2 sums to p22−p11; each is its one-factor change plus half the
interaction I=p22−p21−p12+p11; changing support first puts I wholly on load
(p22−p21=(p12−p11)+I), changing load first wholly on support (p22−p12=(p21−p11)+I), and each
order also sums to p22−p11. -/
@[clause "12.20" 4]
theorem result_RC2_clause_4 (p11 p12 p21 p22 : ℝ) :
    let Δs := ((p21 - p11) + (p22 - p12)) / 2
    let Δl := ((p12 - p11) + (p22 - p21)) / 2
    let I := p22 - p21 - p12 + p11
    p22 - p11 = Δs + Δl ∧ Δs = (p21 - p11) + I / 2 ∧ Δl = (p12 - p11) + I / 2 ∧
    p22 - p21 = (p12 - p11) + I ∧ p22 - p12 = (p21 - p11) + I ∧
    p22 - p11 = (p21 - p11) + (p22 - p21) ∧ p22 - p11 = (p12 - p11) + (p22 - p12) :=
  allocation_identities p11 p12 p21 p22

/-- RC2 clause 5 (RC2.4); ORDER O19. Admission-and-adapter: experiment (its rate ν and gate g)
and a verified continuing reference R carried from the delay through the probe, every writer,
trace and native event continuing. Own conditions: the target i, the awareness level α, the probe
onset p ≥ 0 and its duration ℓ ≥ 0 with p+ℓ ≤ H. Supplied step: none. Conclusion: throughout the
probe the reference activity is e^{-ντ}x̄(p)+ν∫_0^τe^{-ν(τ−u)}[X/(X+G)−g]₊(p+u)du with the
complete support X and load G (`useful`, `rest`); and the reference reaches α in [p,p+ℓ], onset
included, exactly when the probe margin 𝒥_hit, the largest reference activity over the probe less
α (`probeMargin`), is nonnegative: a margin that turns nonnegative is recovery without a new
pair. -/
@[clause "12.20" 5]
theorem result_RC2_clause_5 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N) {α p ℓ : ℝ}
    (hp : 0 ≤ p) (hℓ : 0 ≤ ℓ) (hpℓ : p + ℓ ≤ H) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    (∀ τ ∈ Icc 0 ℓ, mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
      Real.exp (-ν * τ) * mindActivity (R.path.IccExtend H.coe_nonneg p) i +
      ν * ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) *
        max (R.useful i (p + u) / (R.useful i (p + u) + R.rest i (p + u)) - g) 0) ∧
    ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔
      0 ≤ R.probeMargin i α p ℓ) :=
  result_RC2_clause_5_general experiment.toNoise R i hp hℓ hpℓ

/-- RC2 clause 5 (RC2.4 with RC1's margins, RC1.9); ORDER O19. Admission-and-adapter: C, an
admitted application with a continuing-learning reference and its corridor control (error E,
failure ε). Own conditions: the target i, the level α, the probe onset p ≥ 0 and its duration ℓ ≥
0 with p+ℓ ≤ H. Supplied step: none. Conclusion: if every preparation's reference probe margin
exceeds E on the corridor's event, the actual activity reaches α in the probe on that whole
event, so with probability at least 1−ε; if every margin is below −E there, the actual activity
stays below α throughout the probe on the event, so it reaches α with probability at most ε. -/
@[clause "12.20" 5]
theorem result_RC2_clause_5_live (C : AdmittedLearning Ω N n T Λ J) (i : Fin N)
    {α p ℓ : ℝ} (hp : 0 ≤ p) (hℓ : 0 ≤ ℓ) (hpℓ : p + ℓ ≤ C.horizon) :
    let hit := {z | ∃ τ ∈ Icc 0 ℓ, α ≤ C.run.coordinate z (.inr (.inl i)) (p + τ)}
    ((∀ z ∈ C.run.good, C.control.error < (C.reference z).probeMargin i α p ℓ) →
      (C.run.good ⊆ hit ∧ 1 - C.control.failure ≤ C.experiment.data.μ.real hit)) ∧
    ((∀ z ∈ C.run.good, (C.reference z).probeMargin i α p ℓ < -C.control.error) →
      (hit ⊆ C.run.goodᶜ ∧ C.experiment.data.μ.real hit ≤ C.control.failure)) :=
  result_RC2_clause_5_live_general C.toNoise i hp hℓ hpℓ

/-- RC2 clause 7 (RC2.5); ORDER O19. Admission-and-adapter: experiment (rate ν, gate g) and a
verified continuing reference R. Own conditions, the conditional comparison's premises: the
target i, a probe [p,p+ℓ] (p ≥ 0, ℓ > 0, p+ℓ ≤ H) on which the complete support is a fixed X_* >
0 and the complete load a fixed G, and an entering activity x_* below α. Supplied step: none.
Conclusion: 𝒯^need=(α−e^{-νℓ}x_*)/(1−e^{-νℓ}) is positive, and when g+𝒯^need < 1 the reference
reaches α in the probe exactly when G ≤ G_*=X_*(1−g−𝒯^need)/(g+𝒯^need): the fixed-target solution
of I, paying the activity-build time. -/
@[clause "12.20" 7]
theorem result_RC2_clause_7 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {p ℓ Xs Gc α : ℝ} (hp : 0 ≤ p) (hℓ : 0 < ℓ) (hpℓ : p + ℓ ≤ H) (hXs : 0 < Xs)
    (hconst : ∀ s ∈ Ioc p (p + ℓ), R.useful i s = Xs ∧ R.rest i s = Gc)
    (hentry : mindActivity (R.path.IccExtend H.coe_nonneg p) i < α) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    let xs := mindActivity (R.path.IccExtend H.coe_nonneg p) i
    let need := (α - Real.exp (-ν * ℓ) * xs) / (1 - Real.exp (-ν * ℓ))
    let Gs := Xs * (1 - g - need) / (g + need)
    0 < need ∧
    (g + need < 1 →
      ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔ Gc ≤ Gs)) :=
  result_RC2_clause_7_general experiment.toNoise R i hp hℓ hpℓ hXs hconst hentry

/-- RC2 clause 7 (RC2.5, the recovery delay); ORDER O19. Own conditions: a load at delay d of
G_∞+G_0e^{-λd} with G_0 > 0 and a selected trace rate λ > 0, and the tolerable load G_* of the
conditional comparison. Supplied step: none. Conclusion: if G_∞ < G_* < G_∞+G_0 the load is at
most G_* exactly from d_recover=λ^{-1}log(G_0/(G_*−G_∞)) on; if G_* ≥ G_∞+G_0 it is so at every
delay d ≥ 0, recovery being immediate; if G_* ≤ G_∞ it exceeds G_* at every delay, so no finite
delay suffices. -/
@[clause "12.20" 7]
theorem result_RC2_clause_7_delay {Ginf G0 Gs lam : ℝ} (hG0 : 0 < G0) (hlam : 0 < lam) :
    (Ginf < Gs → Gs < Ginf + G0 → ∀ dl : ℝ,
      (Ginf + G0 * Real.exp (-lam * dl) ≤ Gs ↔ lam⁻¹ * Real.log (G0 / (Gs - Ginf)) ≤ dl)) ∧
    (Ginf + G0 ≤ Gs → ∀ dl : ℝ, 0 ≤ dl → Ginf + G0 * Real.exp (-lam * dl) ≤ Gs) ∧
    (Gs ≤ Ginf → ∀ dl : ℝ, Gs < Ginf + G0 * Real.exp (-lam * dl)) :=
  recovery_delay hG0 hlam

/-! ### RC3 -/

/-- RC3 clause 1 (RC3.1); ORDER O19. Admission-and-adapter: experiment (binding β, gain M) and
two verified continuing references R1, R2 of its drift (one or two histories), every writer,
trace, value and native event continuing. Own conditions, the matched-exposure premises: a return
edge (i,j) in R1 on [0,t1] and an edge (i',j') to an otherwise equally predicted receiver in R2
on [0,t2], each starting at zero, each with sender presence the same constant 𝒞_* > 0 and
receiver error e−Σ_lWx_l zero throughout its interval, and equal receiver exposures ℓ_dose=∫Mx_i
(`exposure`). Supplied step: none. Conclusion: both edges have the same written weight
𝒞_*(1−e^{-βℓ}); the return's written fraction ℒ=1−e^{-βℓ} and the other's unwritten fraction
𝒰=e^{-βℓ} sum to one; for 0 ≤ w < 𝒞_*, W_ret ≥ w exactly when βℓ ≥ −log(1−w/𝒞_*) and W_pred ≤ w
exactly when βℓ ≤ −log(1−w/𝒞_*); so a required return w_* and a permitted leakage d_* with 0 ≤
d_* < w_* < 𝒞_* are never met together. -/
theorem result_RC3_clause_1 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R1 R2 : LearningReference experiment.data.toPhysicalBrownianData.data H)
    (i j i' j' : Fin N) (Cs : ℝ) {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht1H : t1 ≤ H) (ht2 : 0 ≤ t2)
    (ht2H : t2 ≤ H)
    (start1 : mindRelation (R1.path.IccExtend H.coe_nonneg 0) i j = 0)
    (start2 : mindRelation (R2.path.IccExtend H.coe_nonneg 0) i' j' = 0)
    (pres1 : ∀ s ∈ Icc 0 t1, experiment.data.toPhysicalBrownianData.data.presence
      (mindTrace (R1.path.IccExtend H.coe_nonneg s) j) = Cs)
    (pres2 : ∀ s ∈ Icc 0 t2, experiment.data.toPhysicalBrownianData.data.presence
      (mindTrace (R2.path.IccExtend H.coe_nonneg s) j') = Cs)
    (err1 : ∀ s ∈ Icc 0 t1, experiment.data.toPhysicalBrownianData.data.drive (R1.input s i)
      (R1.mode s i) (mindValue (R1.path.IccExtend H.coe_nonneg s) i) -
        ∑ l, mindRelation (R1.path.IccExtend H.coe_nonneg s) i l *
          mindActivity (R1.path.IccExtend H.coe_nonneg s) l = 0)
    (err2 : ∀ s ∈ Icc 0 t2, experiment.data.toPhysicalBrownianData.data.drive (R2.input s i')
      (R2.mode s i') (mindValue (R2.path.IccExtend H.coe_nonneg s) i') -
        ∑ l, mindRelation (R2.path.IccExtend H.coe_nonneg s) i' l *
          mindActivity (R2.path.IccExtend H.coe_nonneg s) l = 0)
    (dose : R1.exposure i t1 = R2.exposure i' t2) (hCs : 0 < Cs) :
    let β := experiment.data.toPhysicalBrownianData.data.β
    let Wret := mindRelation (R1.path.IccExtend H.coe_nonneg t1) i j
    let Wpred := mindRelation (R2.path.IccExtend H.coe_nonneg t2) i' j'
    let ℓ := R1.exposure i t1
    Wret = Wpred ∧ Wret = Cs * (1 - Real.exp (-(β * ℓ))) ∧
    Wret / Cs = 1 - Real.exp (-(β * ℓ)) ∧ 1 - Wpred / Cs = Real.exp (-(β * ℓ)) ∧
    Wret / Cs + (1 - Wpred / Cs) = 1 ∧
    (∀ w, 0 ≤ w → w < Cs → (w ≤ Wret ↔ -Real.log (1 - w / Cs) ≤ β * ℓ)) ∧
    (∀ w, 0 ≤ w → w < Cs → (Wpred ≤ w ↔ β * ℓ ≤ -Real.log (1 - w / Cs))) ∧
    (∀ ws ds, 0 ≤ ds → ds < ws → ws < Cs → ¬ (ws ≤ Wret ∧ Wpred ≤ ds)) :=
  result_RC3_clause_1_general experiment.toNoise R1 R2 i j i' j' Cs ht1 ht1H ht2 ht2H start1
    start2 pres1 pres2 err1 err2 dose hCs

/-- RC3 clause 2 (RC3.2); ORDER O19. Admission-and-adapter: experiment (its binding β in (0,1)).
Own conditions, the held-pattern evaluation: a receiver gain M_* > 0 and activity x_* > 0, the
sender presences 𝒞 and activities x (columns), and an exposure duration ℓ_exp > 0. Supplied step:
none. Conclusion: the row loss 𝖫=M_*{(1−β)𝒞x^T+βx_*Id} (`rowLoss`) acts on columns orthogonal to
x at the transverse rate βM_*x_* and on 𝒞 at M_*((1−β)𝒥_*+βx_*), 𝒥_*=Σ𝒞_jx_j, the difference
(1−β)M_*𝒥_*; the written fraction ℒ=1−e^{-βM_*x_*ℓ_exp} lies in (0,1−e^{-M_*x_*ℓ_exp}),
β=−log(1−ℒ)/(M_*x_*ℓ_exp), and for 𝒥_* ≠ 0 the divided rate difference is
1+log(1−ℒ)/(M_*x_*ℓ_exp); every fraction in that interval is written by exactly one binding
fraction in (0,1); at the comparison endpoint β=0 a zero-error edge receives no write, at β=1 the
write does not depend on the error, and the unwritten fraction there, e^{-M_*x_*ℓ_exp}, is
positive at finite exposure. -/
theorem result_RC3_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) {M xi ℓ : ℝ}
    (Cv x : Fin N → ℝ) (hM : 0 < M) (hx : 0 < xi) (hℓ : 0 < ℓ) :
    let β := experiment.data.toPhysicalBrownianData.data.β
    let Js := ∑ l, Cv l * x l
    let L := 1 - Real.exp (-(β * (M * xi * ℓ)))
    (∀ v, ∑ l, x l * v l = 0 → rowLoss M β xi Cv x v = (M * β * xi) • v) ∧
    rowLoss M β xi Cv x Cv = (M * ((1 - β) * Js + β * xi)) • Cv ∧
    M * ((1 - β) * Js + β * xi) - M * β * xi = (1 - β) * M * Js ∧
    0 < L ∧ L < 1 - Real.exp (-(M * xi * ℓ)) ∧
    β = -Real.log (1 - L) / (M * xi * ℓ) ∧
    (Js ≠ 0 → ((M * ((1 - β) * Js + β * xi) - M * β * xi) / (M * Js) =
      1 + Real.log (1 - L) / (M * xi * ℓ))) ∧
    (∀ L', 0 < L' → L' < 1 - Real.exp (-(M * xi * ℓ)) →
      ∃! β' : ℝ, 0 < β' ∧ β' < 1 ∧ L' = 1 - Real.exp (-(β' * (M * xi * ℓ)))) ∧
    (∀ (C' x' W' : ℝ), writerFactor 0 C' x' 0 W' = 0) ∧
    (∀ (C' x' W' E E' : ℝ), writerFactor 1 C' x' E W' = writerFactor 1 C' x' E' W') ∧
    0 < Real.exp (-(M * xi * ℓ)) :=
  result_RC3_clause_2_general experiment.toNoise Cv x hM hx hℓ

/-- RC3 clause 3 (RC3.3); ORDER O19. Admission-and-adapter: experiment, a verified continuing
reference R of its drift on horizon H, and a realization z of its constructed run. Own
conditions: an edge (i,j), any constant 𝒞_*, and a time 0 ≤ t ≤ H. Supplied step: none.
Conclusion: on the reference, with ℓ the receiver exposure ∫Mx_i,
W(t)=e^{-βℓ(t)}W(0)+𝒞_*(1−e^{-βℓ(t)})+e^{-βℓ(t)}∫_0^te^{βℓ}M{(1−β)c_jℰ_i+βx_i(c_j−𝒞_*)}
(`departure`), every write kept; on the actual run the same identity with the run's own gain,
presence, error and exposure, plus e^{-βℓ(t)}(e^{βℓ(t)}ξ(t)−∫_0^te^{βℓ}βMx_iξ), the
integration-by-parts value of the adapted stochastic convolution ∫e^{βℓ}dξ of the relation's own
innovation ξ (ξ(0)=0). -/
theorem result_RC3_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i j : Fin N) (Cs : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) (z : Ω) :
    let d := experiment.data.toPhysicalBrownianData.data
    (mindRelation (R.path.IccExtend H.coe_nonneg t) i j =
      Real.exp (-(d.β * R.exposure i t)) * mindRelation (R.path.IccExtend H.coe_nonneg 0) i j +
      Cs * (1 - Real.exp (-(d.β * R.exposure i t))) +
      Real.exp (-(d.β * R.exposure i t)) * ∫ s in (0:ℝ)..t,
        Real.exp (d.β * R.exposure i s) * R.departure i j Cs s) ∧
    (let G := experiment.data.toPhysicalBrownianData.globalData z
     let β := G.data.β
     let ℓ := fun s ↦ ∫ u in (0:ℝ)..s, actualGain G u * mindActivity (G.state u) i
     let dep := fun s ↦ actualGain G s * ((1 - β) * actualPresence G j s * actualError G i s +
       β * mindActivity (G.state s) i * (actualPresence G j s - Cs))
     let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inl (i, j))
     mindRelation (G.state t) i j =
      Real.exp (-(β * ℓ t)) * mindRelation (G.state 0) i j + Cs * (1 - Real.exp (-(β * ℓ t))) +
      Real.exp (-(β * ℓ t)) * (∫ s in (0:ℝ)..t, Real.exp (β * ℓ s) * dep s) +
      Real.exp (-(β * ℓ t)) * (Real.exp (β * ℓ t) * ξ t -
        ∫ s in (0:ℝ)..t, Real.exp (β * ℓ s) * (β * (actualGain G s * mindActivity (G.state s) i)) *
          ξ s)) :=
  result_RC3_clause_3_general experiment.toNoise R i j Cs ht0 htH z

/-- RC3 clause 4 (paragraph 4, finite noise: the full-state alternative, RC1.9); ORDER O19, restated
O22 for any case of noise. Every part moving. Admission-and-adapter: C, an admitted application for
any case of noise meeting the interface, with a continuing-learning reference and its corridor
control (error E, failure ε). Own conditions: two edges (i,j) and (i',j'), a time t in [0,H] at
which every preparation's two reference weights are equal (the matched frontier of clause 1), and
thresholds w_* and d_* with w_*-d_* > 2E. Supplied step: none. Conclusion: on the corridor's event
the actual weights never have W_ij(t) ≥ w_* and W_i'j'(t) ≤ d_* together, so that joint event has
probability at most ε. The realized-dose alternative is result_RC3_clause_4_dose. -/
theorem result_RC3_clause_4 {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (C : NoiseLearning Ω N n T Λ J 𝒩) (i j i' j' : Fin N)
    {t : ℝ} (ht : t ∈ Icc 0 (C.horizon : ℝ)) {ws ds : ℝ}
    (matched : ∀ z ∈ C.run.good, C.run.refCoordinate z (.inl (i, j)) t =
      C.run.refCoordinate z (.inl (i', j')) t)
    (gap : 2 * C.control.error < ws - ds) :
    (∀ z ∈ C.run.good, ¬ (ws ≤ C.run.coordinate z (.inl (i, j)) t ∧
      C.run.coordinate z (.inl (i', j')) t ≤ ds)) ∧
    C.experiment.data.μ.real {z | ws ≤ C.run.coordinate z (.inl (i, j)) t ∧
      C.run.coordinate z (.inl (i', j')) t ≤ ds} ≤ C.control.failure :=
  result_RC3_clause_4_general C i j i' j' ht matched gap

/-- RC3 clause 4 (paragraph 4, finite noise: the realized-dose alternative and the
stopped-convolution bound); ORDER O22. Every part moving. Admission-and-adapter: an experiment E for
any case of noise meeting the interface, its constructed run P on each realization. Own conditions:
relations (i,j) and (i',j'), a constant 𝒞_*, times t, t' in [0,H], dose levels Q1, Q2 ≥ 0,
allowances z1, z2 > 0 and d1, d2, thresholds w_*, d_* with w_*-d_* > d1+d2+z1+z2; for the
probability statements, the scope of the stopped-convolution bound: each relation's innovation ξ is
a martingale of the run's filtration, square integrable at H, with E[ξ(H)²] at most V (its
integrated innovation variance), as every stochastic integral of the amplitude is
(result_RC3_clause_4_cases: the constant case with V=‖𝒜_ij‖²H, and the state-dependent case).
Supplied step: none. Conclusion. (i) Pathwise, a relation starting at zero is 𝒞_*(1-e^{-βℓ_dose(t)})
plus its signed remainder e^{-βℓ}∫e^{βℓ}M{(1-β)c_jℰ_i+βx_i(c_j-𝒞_*)} (`runSigned`, every write kept,
taken on the full path) plus its stochastic remainder e^{-βℓ}∫_0^te^{βℓ}dξ (`runConvolution`, its
integration-by-parts value); and when βℓ_dose(t) ≤ Q and the innovation stays within b on [0,t], the
stochastic remainder is at most (2-e^{-Q})b. (ii) Two edges starting at zero with matched realized
doses βℓ_i(t)=βℓ_i'(t') whose signed remainders are within d1, d2 and stochastic remainders within
z1, z2 never meet W_ij(t) ≥ w_* and W_i'j'(t') ≤ d_* together. (iii) The chance that at some t ≤ H
with βℓ_dose(t) ≤ Q the stochastic remainder exceeds z in absolute value is at most (2-e^{-Q})²V/z²
≤ 4e^{2Q}V/z². (iv) Hence the chance of the joint event (both start at zero, doses matched and below
Q1, Q2, signed remainders within d1, d2, and both thresholds met) is at most
(2-e^{-Q1})²V1/z1²+(2-e^{-Q2})²V2/z2². -/
theorem result_RC3_clause_4_dose {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (E : NoiseExperiment Ω N n T Λ J 𝒩) (i j i' j' : Fin N) (Cs : ℝ) (H : ℝ≥0) :
    (∀ z t, 0 ≤ t →
      let P := E.data.toPhysicalNoiseData.globalData z
      (mindRelation (P.state 0) i j = 0 →
        mindRelation (P.state t) i j = Cs * (1 - Real.exp (-(P.data.β * runDose P i t))) +
          runSigned P i j Cs t + runConvolution P i j t) ∧
      (∀ b Q, P.data.β * runDose P i t ≤ Q →
        (∀ s ∈ Icc 0 t, |P.driver s.toNNReal (.inl (i, j))| ≤ b) →
        |runConvolution P i j t| ≤ (2 - Real.exp (-Q)) * b)) ∧
    (∀ z {t t' d1 d2 z1 z2 ws ds : ℝ}, 0 ≤ t → 0 ≤ t' →
      let P := E.data.toPhysicalNoiseData.globalData z
      mindRelation (P.state 0) i j = 0 → mindRelation (P.state 0) i' j' = 0 →
      P.data.β * runDose P i t = P.data.β * runDose P i' t' →
      |runSigned P i j Cs t| ≤ d1 → |runSigned P i' j' Cs t'| ≤ d2 →
      |runConvolution P i j t| ≤ z1 → |runConvolution P i' j' t'| ≤ z2 →
      d1 + d2 + z1 + z2 < ws - ds →
      ¬ (ws ≤ mindRelation (P.state t) i j ∧ mindRelation (P.state t') i' j' ≤ ds)) ∧
    (∀ {Q V z : ℝ}, 0 ≤ Q → 0 < z →
      Martingale (fun t ω ↦ E.data.toPhysicalNoiseData.driver.path t ω (.inl (i, j)))
        E.data.toPhysicalNoiseData.filtration E.data.toPhysicalNoiseData.μ →
      MemLp (fun ω ↦ E.data.toPhysicalNoiseData.driver.path H ω (.inl (i, j))) 2
        E.data.toPhysicalNoiseData.μ →
      ∫ ω, E.data.toPhysicalNoiseData.driver.path H ω (.inl (i, j)) ^ 2
        ∂E.data.toPhysicalNoiseData.μ ≤ V →
      E.data.toPhysicalNoiseData.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
          (E.data.toPhysicalNoiseData.globalData ω).data.β *
            runDose (E.data.toPhysicalNoiseData.globalData ω) i t ≤ Q ∧
          z < |runConvolution (E.data.toPhysicalNoiseData.globalData ω) i j t|} ≤
        (2 - Real.exp (-Q)) ^ 2 * V / z ^ 2 ∧
      (2 - Real.exp (-Q)) ^ 2 * V / z ^ 2 ≤ 4 * Real.exp (2 * Q) * V / z ^ 2) ∧
    (∀ {t t' Q1 Q2 V1 V2 z1 z2 d1 d2 ws ds : ℝ}, t ∈ Icc (0:ℝ) H → t' ∈ Icc (0:ℝ) H → 0 ≤ Q1 →
      0 ≤ Q2 → 0 < z1 → 0 < z2 →
      Martingale (fun t ω ↦ E.data.toPhysicalNoiseData.driver.path t ω (.inl (i, j)))
        E.data.toPhysicalNoiseData.filtration E.data.toPhysicalNoiseData.μ →
      Martingale (fun t ω ↦ E.data.toPhysicalNoiseData.driver.path t ω (.inl (i', j')))
        E.data.toPhysicalNoiseData.filtration E.data.toPhysicalNoiseData.μ →
      MemLp (fun ω ↦ E.data.toPhysicalNoiseData.driver.path H ω (.inl (i, j))) 2
        E.data.toPhysicalNoiseData.μ →
      MemLp (fun ω ↦ E.data.toPhysicalNoiseData.driver.path H ω (.inl (i', j'))) 2
        E.data.toPhysicalNoiseData.μ →
      ∫ ω, E.data.toPhysicalNoiseData.driver.path H ω (.inl (i, j)) ^ 2
        ∂E.data.toPhysicalNoiseData.μ ≤ V1 →
      ∫ ω, E.data.toPhysicalNoiseData.driver.path H ω (.inl (i', j')) ^ 2
        ∂E.data.toPhysicalNoiseData.μ ≤ V2 →
      d1 + d2 + z1 + z2 < ws - ds →
      E.data.toPhysicalNoiseData.μ.real {ω |
        let P := E.data.toPhysicalNoiseData.globalData ω
        mindRelation (P.state 0) i j = 0 ∧ mindRelation (P.state 0) i' j' = 0 ∧
        P.data.β * runDose P i t = P.data.β * runDose P i' t' ∧
        P.data.β * runDose P i t ≤ Q1 ∧ P.data.β * runDose P i' t' ≤ Q2 ∧
        |runSigned P i j Cs t| ≤ d1 ∧ |runSigned P i' j' Cs t'| ≤ d2 ∧
        ws ≤ mindRelation (P.state t) i j ∧ mindRelation (P.state t') i' j' ≤ ds} ≤
        (2 - Real.exp (-Q1)) ^ 2 * V1 / z1 ^ 2 + (2 - Real.exp (-Q2)) ^ 2 * V2 / z2 ^ 2) :=
  ⟨fun z _ ht ↦ ⟨fun h0 ↦ run_frontier_split E z i j Cs ht h0,
      fun _ _ hQ hb ↦ runConvolution_bound E z i j ht hQ hb⟩,
    fun z _ _ _ _ _ _ _ _ ht ht' s1 s2 hdose hd1 hd2 hz1 hz2 gap ↦
      matched_dose_incompatible E z i j i' j' Cs ht ht' s1 s2 hdose hd1 hd2 hz1 hz2 gap,
    fun hQ hz hM hL hV ↦ stopped_convolution_bound E i j H hQ hz hM hL hV,
    fun ht ht' hQ1 hQ2 hz1 hz2 hM1 hM2 hL1 hL2 hV1 hV2 gap ↦
      matched_dose_probability E i j i' j' Cs H ht ht' hQ1 hQ2 hz1 hz2 hM1 hM2 hL1 hL2 hV1 hV2 gap⟩

/-- RC3 clause 4 (paragraph 4: the stopped-convolution bound's premise in the two built cases of
noise); ORDER O22. Admission-and-adapter: any admitted experiment E whose amplitude is a constant
matrix 𝒜 (the constant case: the run is that mind on its own noise), and any state-dependent noise S
(the case whose driver integrates the amplitude read at the state). Own conditions: a relation
(i,j), a horizon H, Q ≥ 0, z > 0. Supplied step: none. Conclusion: in the constant case the relation
innovation Σ_k𝒜_{ij,k}B^k is a martingale, square integrable, with E[ξ(H)²]=‖𝒜_ij‖²H, so the chance
that the stochastic remainder exceeds z at some t ≤ H with βℓ_dose(t) ≤ Q is at most
(2-e^{-Q})²‖𝒜_ij‖²H/z² ≤ 4e^{2Q}‖𝒜_ij‖²H/z²; in the state-dependent case every coordinate of the
driver is a martingale of the case's filtration, square integrable at every time, so the bound holds
with V its integrated variance. -/
theorem result_RC3_clause_4_cases (E : AdmittedExperiment Ω N n T Λ J) (i j : Fin N)
    (H : ℝ≥0) {Q z : ℝ} (hQ : 0 ≤ Q) (hz : 0 < z) :
    (E.toNoise.data.toPhysicalNoiseData.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
        (E.toNoise.data.toPhysicalNoiseData.globalData ω).data.β *
          runDose (E.toNoise.data.toPhysicalNoiseData.globalData ω) i t ≤ Q ∧
        z < |runConvolution (E.toNoise.data.toPhysicalNoiseData.globalData ω) i j t|} ≤
      (2 - Real.exp (-Q)) ^ 2 * (loadNormSq (E.constant.matrix (.inl (i, j))) * H) / z ^ 2 ∧
    (2 - Real.exp (-Q)) ^ 2 * (loadNormSq (E.constant.matrix (.inl (i, j))) * H) / z ^ 2 ≤
      4 * Real.exp (2 * Q) * (loadNormSq (E.constant.matrix (.inl (i, j))) * H) / z ^ 2) ∧
    (∀ (μ : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
      (S : ItoFiltration.StateNoise μ ℱ (CoordinateIndex (Fin N) n T Λ) J),
      Martingale (fun t ω ↦ S.driverPath t ω (.inl (i, j))) ℱ μ ∧
      ∀ H', MemLp (fun ω ↦ S.driverPath H' ω (.inl (i, j))) 2 μ) :=
  ⟨constant_stopped_convolution E i j H hQ hz, fun _ _ S ↦ stateDriver_martingale S _⟩

/-! ### RC4 -/

/-- RC4 clause 1 (paragraph 2: closure and zero circulation); ORDER O19. Own conditions: a family
b_ρ of average writes of the k learned coordinates (the complete II-III write averaged under each
specified preparation or time ρ, a nonempty index), each continuous on an open connected domain
U, and a metric 𝖦 (any invertible linear map, the symmetric positive definite case included).
Supplied step: none. Conclusion: there is one landscape V with b_ρ=-𝖦∇V on U for every ρ
(`IsLandscape`) exactly when the family is a single function b̄ of the learned state on U
(closure: no residual dependence on the preparation or time) and the metric-weighted write
-𝖦⁻¹b̄·dZ (`writeForm`) integrates to zero around every closed polygon in U (`PolygonIn`); and
then the write integrates to zero around every closed piecewise smooth curve in U
(`PieceSmoothIn`). -/
@[clause "12.22" 1]
theorem result_RC4_clause_1 {k : ℕ} {ι : Type*} [Nonempty ι]
    (G : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (bfam : ι → (Fin k → ℝ) → (Fin k → ℝ))
    (U : Set (Fin k → ℝ)) (hU : IsOpen U) (hUc : IsConnected U)
    (hb : ∀ ρ, ContinuousOn (bfam ρ) U) :
    ((∃ V, ∀ ρ, IsLandscape G (bfam ρ) U V) ↔
      ∃ bbar : (Fin k → ℝ) → (Fin k → ℝ), (∀ ρ, ∀ Z ∈ U, bfam ρ Z = bbar Z) ∧
        ∀ a (γ : Path a a), PolygonIn U γ → ∫ᶜ x in γ, writeForm G bbar x = 0) ∧
    (∀ V, (∀ ρ, IsLandscape G (bfam ρ) U V) → ∀ ρ a (γ : Path a a),
      PieceSmoothIn (writeForm G (bfam ρ)) U γ → ∫ᶜ x in γ, writeForm G (bfam ρ) x = 0) :=
  landscape_iff_closure_circulation G bfam U hU hUc hb

/-- RC4 clause 6 (paragraph 3: a gradient for each lesson); ORDER O19. Own conditions: two
lessons, each relaxing a weight toward its own rest w_k at rate γ_k for a duration ℓ_k
(`relaxLesson`, the scalar affine comparison), from a start W0. Supplied step: none. Conclusion:
each lesson's flow w+(W−w)e^{-γt} solves Ẇ=−γ(W−w), the descent of the potential γ(W−w)²/2; the
contrast of lesson 1 then 2 against 2 then 1 is (1−e^{-γ1ℓ1})(1−e^{-γ2ℓ2})(w2−w1); and with
γ_kℓ_k > 0 and distinct rests the two orders end at different weights, so a gradient for each
lesson does not make their order immaterial. -/
@[clause "12.22" 6]
theorem result_RC4_clause_6 (γ1 γ2 ℓ1 ℓ2 w1 w2 W0 : ℝ) :
    (∀ γ w W t, HasDerivAt (fun s ↦ relaxLesson γ w s W) (-γ * (relaxLesson γ w t W - w)) t) ∧
    (∀ γ w W : ℝ, HasDerivAt (fun V : ℝ ↦ γ * (V - w) ^ 2 / 2) (γ * (W - w)) W) ∧
    relaxLesson γ2 w2 ℓ2 (relaxLesson γ1 w1 ℓ1 W0) -
        relaxLesson γ1 w1 ℓ1 (relaxLesson γ2 w2 ℓ2 W0) =
      (1 - Real.exp (-γ1 * ℓ1)) * (1 - Real.exp (-γ2 * ℓ2)) * (w2 - w1) ∧
    (0 < γ1 * ℓ1 → 0 < γ2 * ℓ2 → w1 ≠ w2 →
      relaxLesson γ2 w2 ℓ2 (relaxLesson γ1 w1 ℓ1 W0) ≠
        relaxLesson γ1 w1 ℓ1 (relaxLesson γ2 w2 ℓ2 W0)) :=
  relax_order γ1 γ2 ℓ1 ℓ2 w1 w2 W0

/-- RC4 clause 3 (paragraph 2, a common diagonal metric); ORDER O19. Own conditions: an average
write b of the k learned coordinates (any specified average of the complete II-III write, its
dependence on the experienced pattern distribution included), differentiable at every point of an
open domain U, and a positive diagonal metric γ for which b is a landscape on U
(`DiagonalLandscape`: a potential V differentiable on U with b_j=-γ_j∂_jV). Supplied step: none.
Conclusion: at every state of U, γ_ℓ∂_ℓb_j=γ_j∂_jb_ℓ (`partialWrite`); the two cross derivatives
vanish together; where nonzero their ratio ∂_ℓb_j/∂_jb_ℓ is the same positive γ_j/γ_ℓ at every
state; and around every cycle of nonzero cross derivatives, at any states of U, the product of
the ratios is one. A common diagonal metric therefore requires state-independent reciprocal
ratios, identical zero sets and cycle consistency. -/
@[clause "12.22" 3]
theorem result_RC4_clause_3 {k : ℕ} (b : (Fin k → ℝ) → (Fin k → ℝ)) (γ : Fin k → ℝ)
    (U : Set (Fin k → ℝ)) (hU : IsOpen U) (hb : ∀ Z ∈ U, DifferentiableAt ℝ b Z)
    (hγ : ∀ j, 0 < γ j) (hL : DiagonalLandscape b γ U) :
    (∀ Z ∈ U, ∀ j l, γ l * partialWrite b Z j l = γ j * partialWrite b Z l j) ∧
    (∀ Z ∈ U, ∀ j l, (partialWrite b Z j l = 0 ↔ partialWrite b Z l j = 0)) ∧
    (∀ Z ∈ U, ∀ j l, partialWrite b Z l j ≠ 0 →
      partialWrite b Z j l / partialWrite b Z l j = γ j / γ l ∧ 0 < γ j / γ l) ∧
    (∀ (c : ℕ → Fin k) (m : ℕ) (Zs : ℕ → Fin k → ℝ), c m = c 0 → (∀ a < m, Zs a ∈ U) →
      (∀ a < m, partialWrite b (Zs a) (c (a + 1)) (c a) ≠ 0) →
      ∏ a ∈ Finset.range m, (partialWrite b (Zs a) (c a) (c (a + 1)) /
        partialWrite b (Zs a) (c (a + 1)) (c a)) = 1) :=
  diagonal_landscape_ratios b γ U hU hb hγ hL

/-- RC4 clause 5 (RC4.4); ORDER O19. Own conditions: a named constant-pattern affine comparison
of the full learned vector in a complete normed space E, two lessons Ż=𝖧_jZ+𝐝_j (every II and III
term included in 𝖧_j and 𝐝_j), with augmented generators 𝖩_j(Z,c)=(𝖧_jZ+c𝐝_j,0) on E×ℝ
(`augmented`) and lesson endpoints pr e^{ℓ𝖩_j}(Z,1) (`affineLesson`). Supplied step: none.
Conclusion: each endpoint path solves its lesson from its start and is the only differentiable
solution that does; lesson 1 then 2 less 2 then 1 is exactly
pr[e^{ℓ2𝖩2}e^{ℓ1𝖩1}-e^{ℓ1𝖩1}e^{ℓ2𝖩2}](Z0,1) at every start and duration; it vanishes at every
start for given durations exactly when the two augmented exponentials commute (the affine maps
commute); and it vanishes for every pair of positive durations exactly when [𝖩2,𝖩1]=0. -/
@[clause "12.22" 5]
theorem result_RC4_clause_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (H1 H2 : E →L[ℝ] E) (d1 d2 : E) :
    (∀ (Hm : E →L[ℝ] E) (dv Z0 : E) (t : ℝ), HasDerivAt (fun u ↦ affineLesson Hm dv u Z0)
      (Hm (affineLesson Hm dv t Z0) + dv) t ∧ affineLesson Hm dv 0 Z0 = Z0) ∧
    (∀ (Hm : E →L[ℝ] E) (dv Z0 : E) (Z : ℝ → E), (∀ t, HasDerivAt Z (Hm (Z t) + dv) t) →
      Z 0 = Z0 → Z = fun t ↦ affineLesson Hm dv t Z0) ∧
    (let J1 := augmented H1 d1
     let J2 := augmented H2 d2
     (∀ ℓ1 ℓ2 Z0, affineLesson H2 d2 ℓ2 (affineLesson H1 d1 ℓ1 Z0) -
        affineLesson H1 d1 ℓ1 (affineLesson H2 d2 ℓ2 Z0) =
      ((NormedSpace.exp (ℓ2 • J2) * NormedSpace.exp (ℓ1 • J1) -
        NormedSpace.exp (ℓ1 • J1) * NormedSpace.exp (ℓ2 • J2)) (Z0, 1)).1) ∧
     (∀ ℓ1 ℓ2, (∀ Z0, affineLesson H2 d2 ℓ2 (affineLesson H1 d1 ℓ1 Z0) =
        affineLesson H1 d1 ℓ1 (affineLesson H2 d2 ℓ2 Z0)) ↔
      NormedSpace.exp (ℓ2 • J2) * NormedSpace.exp (ℓ1 • J1) =
        NormedSpace.exp (ℓ1 • J1) * NormedSpace.exp (ℓ2 • J2)) ∧
     ((∀ ℓ1 ℓ2 : ℝ, 0 < ℓ1 → 0 < ℓ2 →
      NormedSpace.exp (ℓ2 • J2) * NormedSpace.exp (ℓ1 • J1) =
        NormedSpace.exp (ℓ1 • J1) * NormedSpace.exp (ℓ2 • J2)) ↔ J2 * J1 = J1 * J2)) :=
  ⟨fun Hm dv Z0 t ↦ affineLesson_hasDerivAt Hm dv Z0 t,
    fun Hm dv Z0 Z hZ h0 ↦ affineLesson_unique Hm dv Z0 Z hZ h0, affine_order_contrast H1 H2 d1 d2⟩

/-! ### RC5 -/

/-- RC5 clause 1 (RC5.1); ORDER O19. Admission-and-adapter: experiment (its gain M>0, presence c,
binding β in (0,1)) and a verified continuing reference R of its drift on horizon H, every
writer, trace and native event continuing, its time origin the start of cue-only practice (its
start the acquired state). Own conditions: the omitted partner i, the cue j and a time 0 ≤ t ≤ H.
Supplied step: none. Conclusion: with the reference's own loss rate l_ij=M[(1−β)c_jx_j+βx_i]
(`linkLoss`), forcing H_ij=Mc_j[(1−β)(e_i−𝔟_i^{¬j})+βx_i] (`linkForcing`; 𝔟_i^{¬j} the prediction
from every other sender, e_i the drive at the reference's own input and native mode) and
integrated loss 𝒬_ij=∫_0l_ij (`linkDose`), W(t)=e^{-𝒬(t)}[W(0)+∫_0^te^{𝒬}H] and
W(t)−W(0)=e^{-𝒬(t)}∫_0^te^{𝒬}(H−lW(0)): the route wears down, holds or grows exactly as that
complete weighted write is negative, zero or positive. -/
@[clause "12.23" 1]
theorem result_RC5_clause_1 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i j : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let net := ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) *
      (R.linkForcing i j s - R.linkLoss i j s * W 0)
    W t = Real.exp (-R.linkDose i j t) * (W 0 +
        ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkForcing i j s) ∧
    W t - W 0 = Real.exp (-R.linkDose i j t) * net ∧
    (W t < W 0 ↔ net < 0) ∧ (W t = W 0 ↔ net = 0) ∧ (W 0 < W t ↔ 0 < net) :=
  result_RC5_clause_1_general experiment.toNoise R i j ht0 htH

/-- RC5 clause 2 (RC5.2); ORDER O19. Admission-and-adapter: experiment (gain M>0) and a verified
continuing reference R on horizon H. Own conditions: the relation (i,j) and an interval [a,b]
with 0 ≤ a ≤ b ≤ H. Supplied step: none. Conclusion: with the brace
𝔡_ij=(1−β)c_jℰ_i+βx_i(c_j−W_ij) at the reference's own state, input and native mode
(`linkBrace`), for almost every s in (a,b) the relation has derivative M(s)𝔡_ij(s) with M(s) > 0,
its rise, hold or fall exactly 𝔡's sign; the relation is nondecreasing on [a,b] exactly when 𝔡 ≥
0 almost everywhere there, nonincreasing exactly when 𝔡 ≤ 0 almost everywhere, and constant
exactly when 𝔡 = 0 almost everywhere. -/
@[clause "12.23" 2]
theorem result_RC5_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i j : Fin N) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    let d := experiment.data.toPhysicalBrownianData.data
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s)
      (R.path.IccExtend H.coe_nonneg s) a b|)
    let 𝔡 := fun s ↦ linkBrace d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) i j
    (∀ᵐ s, s ∈ Ioo a b → HasDerivAt W (m s * 𝔡 s) s ∧ 0 < m s ∧
      (0 < m s * 𝔡 s ↔ 0 < 𝔡 s) ∧ (m s * 𝔡 s = 0 ↔ 𝔡 s = 0) ∧ (m s * 𝔡 s < 0 ↔ 𝔡 s < 0)) ∧
    (MonotoneOn W (Icc a b) ↔ 0 ≤ᵐ[volume.restrict (Icc a b)] 𝔡) ∧
    (AntitoneOn W (Icc a b) ↔ 𝔡 ≤ᵐ[volume.restrict (Icc a b)] 0) ∧
    ((∀ s ∈ Icc a b, W s = W a) ↔ 𝔡 =ᵐ[volume.restrict (Icc a b)] 0) :=
  result_RC5_clause_2_general experiment.toNoise R i j ha hab hb

/-- RC5 clause 3 (RC5.3); ORDER O19. Admission-and-adapter: experiment (gain M>0, presence c ≥ 0,
binding β in (0,1)). Own conditions: any input u, focus q, physical state s (a reference's
current state included) and relation (i,j). Supplied step: none. Conclusion: with C=c(r_j),
x=x_i, E=e_i−Σ_lW_ilx_l and W=W_ij the II drift is M[(1−β)CE+βx(C−W)], M > 0; in the omission
regime C>0, x>0, E<0, 0<W<C the critical share β_crit=C(−E)/(C(−E)+x(C−W)) lies in (0,1) and the
drift is positive, zero or negative exactly as β exceeds, equals or falls below it; if W ≥ C and
E ≤ 0 the drift is at most zero, and negative when C>0 and E<0 or when x>0 and W>C; with C=0 it
is −βMxW and with x=0 it is M(1−β)CE. -/
@[clause "12.23" 3]
theorem result_RC5_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i j : Fin N) :
    let d := experiment.data.toPhysicalBrownianData.data
    let m := d.gain (fun a b ↦ |assembledResidual d u s a b|)
    let C := d.presence (mindTrace s j)
    let x := mindActivity s i
    let E := d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l
    let W := mindRelation s i j
    let βc := C * (-E) / (C * (-E) + x * (C - W))
    let D := assembledDrift d u q s (.inl (i, j))
    D = m * ((1 - d.β) * C * E + d.β * x * (C - W)) ∧ 0 < m ∧
    (0 < C → 0 < x → E < 0 → 0 < W → W < C →
      0 < βc ∧ βc < 1 ∧ (0 < D ↔ βc < d.β) ∧ (D = 0 ↔ d.β = βc) ∧ (D < 0 ↔ d.β < βc)) ∧
    (C ≤ W → E ≤ 0 → D ≤ 0 ∧ ((0 < C ∧ E < 0) ∨ (0 < x ∧ C < W) → D < 0)) ∧
    (C = 0 → D = -(d.β * m * x * W)) ∧
    (x = 0 → D = m * ((1 - d.β) * C * E)) :=
  result_RC5_clause_3_general experiment.toNoise u q s hs i j

/-- RC5 clause 6 (RC5.6); ORDER O19. Admission-and-adapter: experiment and a verified continuing
reference R on horizon H. Own conditions: a receiver i, a sender l and a time 0 ≤ t ≤ H. Supplied
step: none. Conclusion: with the sender's own loss, forcing and integrated loss (`linkLoss`,
`linkForcing`, `linkDose`), the reference relation is negative at t exactly when W(0)+∫_0^te^{𝒬}H
< 0; a coordinate that starts nonnegative and is negative at t has forcing that is not almost
everywhere nonnegative on [0,t]; if the prediction from every other sender is at most zero
throughout [0,t], a nonnegative coordinate stays nonnegative (the drive is nonnegative by
admission); and at any physical state with W_il=0 and positive sender presence the drift is the
forcing, negative exactly when 𝔟_i^{¬l} > e_i+βx_i/(1−β). -/
@[clause "12.23" 6]
theorem result_RC5_clause_6 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i l : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let d := experiment.data.toPhysicalBrownianData.data
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i l
    let num := W 0 + ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i l s) * R.linkForcing i l s
    (W t < 0 ↔ num < 0) ∧
    (0 ≤ W 0 → W t < 0 → ¬ (0 ≤ᵐ[volume.restrict (Icc 0 t)] R.linkForcing i l)) ∧
    ((∀ s ∈ Icc 0 t, ∑ k ∈ Finset.univ.erase l, mindRelation (R.path.IccExtend H.coe_nonneg s) i k *
        mindActivity (R.path.IccExtend H.coe_nonneg s) k ≤ 0) → 0 ≤ W 0 → 0 ≤ W t) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), PhysicalMindState s →
      mindRelation s i l = 0 → 0 < d.presence (mindTrace s l) →
      let 𝔟 := ∑ k ∈ Finset.univ.erase l, mindRelation s i k * mindActivity s k
      let e := d.drive (u i) (q i) (mindValue s i)
      assembledDrift d u q s (.inl (i, l)) =
          writerForcing d.β (d.gain (fun a b ↦ |assembledResidual d u s a b|))
            (d.presence (mindTrace s l)) e 𝔟 (mindActivity s i) ∧
        (assembledDrift d u q s (.inl (i, l)) < 0 ↔
          e + d.β * mindActivity s i / (1 - d.β) < 𝔟)) :=
  result_RC5_clause_6_general experiment.toNoise R i l ht0 htH

/-- RC5 clause 8 (RC5.8, the weight); ORDER O19, restated O22 for any case of noise. Every part
moving. Admission-and-adapter: an experiment for any case of noise meeting the interface and a
verified continuing reference R restarted at the end of cue-only practice (its start the
post-practice state, W_post=W(0)). Own conditions: the relation (i,j), a delay 0 ≤ t ≤ H and the
former weight W_acq. Supplied step: none. Conclusion: the weight is restored by t exactly when
e^{-𝒬(t)}[W_post+∫_0^te^{𝒬}H] ≥ W_acq; a lost weight (W_post < W_acq) is not restored when the net
delay write ∫_0^te^{𝒬}(H-lW_post) is nonpositive; and a coefficient balance H-lW_post that is zero
almost everywhere on [0,t] leaves W_post unchanged. Recall's own condition is RC2.4
(result_RC5_clause_8_recall) with RC1's probability criterion (result_RC5_clause_8_live). -/
@[clause "12.23" 8]
theorem result_RC5_clause_8 {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) (Wacq : ℝ) :
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let net := ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) *
      (R.linkForcing i j s - R.linkLoss i j s * W 0)
    (Wacq ≤ W t ↔ Wacq ≤ Real.exp (-R.linkDose i j t) *
      (W 0 + ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkForcing i j s)) ∧
    (net ≤ 0 → W 0 < Wacq → W t < Wacq) ∧
    ((fun s ↦ R.linkForcing i j s - R.linkLoss i j s * W 0) =ᵐ[volume.restrict (Icc 0 t)] 0 →
      W t = W 0) :=
  result_RC5_clause_8_general experiment R i j ht0 htH Wacq

/-- RC5 clause 8 (a later delay restores recall exactly under RC2.4); ORDER O19, restated O22 for
any case of noise. Every part moving. Admission-and-adapter: an experiment for any case of noise
meeting the interface and a verified continuing reference R carried from the end of practice through
the delay and the probe. Own conditions: the target i, the level α, the probe onset p ≥ 0 and its
duration ℓ ≥ 0 with p+ℓ ≤ H. Supplied step: none. Conclusion: the reference activity in the probe is
e^{-ντ}x̄(p)+ν∫_0^τe^{-ν(τ-u)}[X/(X+G)-g]₊(p+u)du, and the reference recalls in the probe exactly
when RC2.4's probe margin is nonnegative, a condition on support, load and entering activity
separate from the weight's own (RC5.8). -/
@[clause "12.23" 8]
theorem result_RC5_clause_8_recall {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N) {α p ℓ : ℝ}
    (hp : 0 ≤ p) (hℓ : 0 ≤ ℓ) (hpℓ : p + ℓ ≤ H) :
    let ν := experiment.data.toPhysicalNoiseData.data.activity.ν
    let g := experiment.data.toPhysicalNoiseData.data.activity.g
    (∀ τ ∈ Icc 0 ℓ, mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
      Real.exp (-ν * τ) * mindActivity (R.path.IccExtend H.coe_nonneg p) i +
      ν * ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) *
        max (R.useful i (p + u) / (R.useful i (p + u) + R.rest i (p + u)) - g) 0) ∧
    ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔
      0 ≤ R.probeMargin i α p ℓ) :=
  result_RC2_clause_5_general experiment R i hp hℓ hpℓ

/-- RC5 clause 8 (recall restored with RC1's probability criterion); ORDER O19, restated O22 for any
case of noise. Every part moving. Admission-and-adapter: a family of admitted applications C d, one
for each later delay d (each the complete endpoint of practice carried into that delay and the
probe), for any cases of noise meeting the interface, each with a continuing-learning reference and
its corridor control (error E_d, failure ε_d). Own conditions: the target i, the level α, the probe
[p d, p d+ℓ d] within each horizon, a criterion π, a set D of delays, and any bounds L d ≤ U d.
Supplied step: none. Conclusion: with 𝓕(d) the actual probability that the target reaches α in the
probe after delay d (the exact actual probability: the measure of that event on the run), recall is
restored at d at criterion π exactly when 𝓕(d) ≥ π; the corridor certifies 𝓕(d) ≥ 1-ε_d when every
preparation's RC2.4 margin exceeds E_d on its event, and 𝓕(d) ≤ ε_d when every margin is below -E_d;
with any certificates L d ≤ 𝓕(d) ≤ U d, L d ≥ π restores recall at d, and U d < π for every d in D
excludes recovery anywhere on D. -/
@[clause "12.23" 8]
theorem result_RC5_clause_8_live {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (C : ℝ → NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N) {α π : ℝ} (p ℓ L U : ℝ → ℝ)
    (D : Set ℝ) (hp : ∀ d, 0 ≤ p d) (hℓ : ∀ d, 0 ≤ ℓ d)
    (hpℓ : ∀ d, p d + ℓ d ≤ (C d).horizon) :
    let F := fun d ↦ (C d).experiment.data.μ.real
      {z | ∃ τ ∈ Icc 0 (ℓ d), α ≤ (C d).run.coordinate z (.inr (.inl i)) (p d + τ)}
    (∀ d, (∀ z ∈ (C d).run.good,
        (C d).control.error < ((C d).reference z).probeMargin i α (p d) (ℓ d)) →
      1 - (C d).control.failure ≤ F d) ∧
    (∀ d, (∀ z ∈ (C d).run.good,
        ((C d).reference z).probeMargin i α (p d) (ℓ d) < -(C d).control.error) →
      F d ≤ (C d).control.failure) ∧
    (∀ d, L d ≤ F d → π ≤ L d → π ≤ F d) ∧
    ((∀ d ∈ D, F d ≤ U d ∧ U d < π) → ∀ d ∈ D, ¬ π ≤ F d) := by
  intro F
  refine ⟨fun d hm ↦ ((result_RC2_clause_5_live_general (C d) i (hp d) (hℓ d) (hpℓ d)).1 hm).2,
    fun d hm ↦ ((result_RC2_clause_5_live_general (C d) i (hp d) (hℓ d) (hpℓ d)).2 hm).2,
    fun d hL hπ ↦ hπ.trans hL, fun h d hd hπ ↦ ?_⟩
  have := h d hd
  linarith [this.1, this.2]

/-- RC5 clause 9 (paragraph 2: awareness adds no write); ORDER O19. Admission-and-adapter:
experiment. Own conditions: any native reads (any awareness level in particular). Supplied step:
none. Conclusion: the instance with its reads replaced has the same complete drift of I-III and
D4, so with the same input and native mode every reference and its weights are unchanged by the
awareness level; at any state the II drift of every relation (i,j) depends on the native focus
only through the receiver's drive D(u_i,q_i,v_i), equal drives giving equal writes; and with no
input and no pulse on the receiver its drive is zero and its drift is
M[(1−β)c_j(−Σ_lW_ilx_l)+βx_i(c_j−W_ij)], the evoked activity still binding. -/
@[clause "12.23" 9]
theorem result_RC5_clause_9 (experiment : AdmittedExperiment Ω N n T Λ J)
    (reads : PhysicalNativeReads N n T) :
    let d := experiment.data.toPhysicalBrownianData.data
    ({ experiment.mind with reads := reads } : EquationInstance N n T Λ J).drift = d ∧
    (∀ (u q q' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N),
      d.drive (u i) (q i) (mindValue s i) = d.drive (u i) (q' i) (mindValue s i) →
      assembledDrift d u q s (.inl (i, j)) = assembledDrift d u q' s (.inl (i, j))) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N), u i = 0 → q i = 0 →
      assembledDrift d u q s (.inl (i, j)) = d.gain (fun a b ↦ |assembledResidual d u s a b|) *
        ((1 - d.β) * d.presence (mindTrace s j) * (-∑ l, mindRelation s i l * mindActivity s l) +
          d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j))) :=
  result_RC5_clause_9_general experiment.toNoise reads

/-! ### 12.27 -/

/-- 12.27 clause 1 ((RC7.1)–(RC7.2)); ORDER O21. Every part held, each a named hypothesis: gain
held (`gain_held`, M constant), value held (`value_held`, D(u,q,v)=u+q reads no value), attention
held (the comparison's mode is zero, `C.attention_held`), acts held (its input is the declared
schedule, `C.acts_held`). Admission: an admitted instance I. Own conditions: a cue c₀ and partner
i₀≠c₀, paragraph 1's presence c(r)=r(λ₀) (`hc`), a schedule P (N pairings of length L>0, gap ℓ ≥ 0,
delay d ≥ 0, paired activity x>0 and drive e>0) and the steady-pattern comparison C: II and D4
solved exactly along the prescribed activities (x on c₀,i₀ inside each pairing, zero elsewhere),
from zero traces, zero links among c₀,i₀ and zero links into i₀ or from senders other than c₀.
Supplied step: none; a noise-free comparison, not the actual run. Conclusion, with λ=λ₀,
γ_pair=e^{−λL}, γ_gap=e^{−λℓ}, Γ_pred=2M(1−β)x, Γ_bind=Mβx, Γ_in=M{(1−β)e+βx}: entering pairing
k<N (from k=0) the cue's and the partner's traces are r_in(k)=x(1−γ_pair)γ_gap(1−γ_cycle^k)/
(1−γ_cycle) and leaving it r_end(k)=x(1−γ_pair)(1−γ_cycle^{k+1})/(1−γ_cycle); the four links among
c₀,i₀ are equal throughout, equal to the composed pair maps W_k=Σ_{j<k}J_j∏_{j<h<k}G_h entering
pairing k and W_{k+1}=G_kW_k+J_k leaving it, with G_k=e^{−Γ₀L−Δ_k(1−γ_pair)} (`pairG`),
J_k=W_cap{1−G_k−Γ_bindG_kΦ_k} (`pairJ`), Γ₀=Γ_pred x+Γ_bind, Δ_k=Γ_pred(r_in(k)−x)/λ; at the test
entry H_prep=NL+(N−1)ℓ+d they equal W_N; and Φ_k=∫_0^Le^{Γ₀s+Δ_k(1−e^{−λs})}ds is the absolutely
convergent series e^{Δ_k}Σ_h(−Δ_k)^h/h!·𝓔(Γ₀−hλ,L). Both the prediction-error and the binding
subtraction are present. -/
@[clause "12.27" 1]
theorem result_12_27_clause_1 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    {c0 i0 : Fin N} (hci : c0 ≠ i0) {P : PairingSchedule} (C : PairingComparison I c0 i0 P)
    {M : ℝ} {l0 : Λ} (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) (hc : ∀ r, I.presence r = r l0) :
    let lam := I.rate l0
    let γp := Real.exp (-lam * P.L)
    let γg := Real.exp (-lam * P.gap)
    let Gp := 2 * M * (1 - I.β) * P.x
    let Gb := M * I.β * P.x
    let Gin := M * ((1 - I.β) * P.e + I.β * P.x)
    let G := fun h ↦ pairG lam Gp Gb P.x P.L (pairRin P.x γp γg h)
    let Jv := fun h ↦ pairJ lam Gp Gb Gin P.x P.L (pairRin P.x γp γg h)
    (∀ k, k < P.count →
      (∀ b, (b = c0 ∨ b = i0) → mindTrace (C.path (P.start k)) b l0 = pairRin P.x γp γg k ∧
        mindTrace (C.path (P.start k + P.L)) b l0 = pairRend P.x γp γg k) ∧
      (∀ a b, (a = c0 ∨ a = i0) → (b = c0 ∨ b = i0) →
        mindRelation (C.path (P.start k)) a b = pairCompose G Jv k ∧
        mindRelation (C.path (P.start k + P.L)) a b = pairCompose G Jv (k + 1))) ∧
    (∀ a b, (a = c0 ∨ a = i0) → (b = c0 ∨ b = i0) →
      mindRelation (C.path P.prep) a b = pairCompose G Jv P.count) ∧
    (∀ m, pairCompose G Jv (m + 1) = G m * pairCompose G Jv m + Jv m) ∧
    (∀ k, HasSum (fun h : ℕ ↦ Real.exp (Gp * (pairRin P.x γp γg k - P.x) / lam) *
      ((-(Gp * (pairRin P.x γp γg k - P.x) / lam)) ^ h / h.factorial) *
        expQuotient (Gp * P.x + Gb - h * lam) P.L)
      (pairPhi lam Gp Gb P.x P.L (pairRin P.x γp γg k))) := by
  intro lam γp γg Gp Gb Gin G Jv
  obtain ⟨hlam, hGp, hcyc⟩ := pairing_constants A gain_held P l0
  have hent := C.history_entering hci gain_held value_held hc hlam hGp hcyc
  refine ⟨fun k hk ↦ ⟨fun b hb ↦ ⟨(hent k hk).1 b hb, ?_⟩, fun a b ha hb ↦ ⟨(hent k hk).2 a b ha hb,
    ?_⟩⟩, (C.history_prep hci gain_held value_held hc hlam hGp hcyc).2, pairCompose_succ G Jv,
    fun k ↦ phi_series _ _ _ _ (A.rate_positive l0).le P.L_pos.le⟩
  · rw [C.pair_trace hk hb l0 ⟨by linarith [P.L_pos], le_rfl⟩, (hent k hk).1 b hb,
      add_sub_cancel_left, pairRend_eq hcyc]
  · rw [C.pairing_step hci gain_held value_held hc hlam hGp hk (hent k hk).1 (hent k hk).2 a b ha
      hb, pairCompose_succ]

/-- 12.27 clause 2 ((RC7.3)); ORDER O21. Every part held, as in clause 1 (`gain_held`,
`value_held`, `C.attention_held`, `C.acts_held`). Admission: an admitted instance I. Own conditions:
those of clause 1. Supplied step: none; noise-free comparison. Conclusion: every other link at the
cue is written: for each competitor j (j≠c₀,i₀) the difference W_jc₀−W_ji₀ keeps its brought value
and the sum decays with the accumulated presence, so at the test entry
W_jc₀=½W⁰_jc₀(1+e^{−Γ_predJ_r}) and W_ji₀=−½W⁰_jc₀(1−e^{−Γ_predJ_r}), neither kept nor erased,
where J_r=xNL+(1−γ_pair)/λ·[r_in^{(∞)}{N−(1−γ_cycle^N)/(1−γ_cycle)}−Nx] (`pairJr`) is the sum of the
pairings' presences xL+(r_in(k)−x)(1−γ_pair)/λ and x·J_r=∫_0^{H_prep}r_c₀(λ₀)·x(t)dt; every link
from a sender other than c₀,i₀ stays zero at every time, the competitors' traces stay zero, and the
test trace of the cue and the partner is r_end^{(N)}e^{−λd} (`pairRtest`, zero for N=0). -/
@[clause "12.27" 2]
theorem result_12_27_clause_2 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    {c0 i0 : Fin N} (hci : c0 ≠ i0) {P : PairingSchedule} (C : PairingComparison I c0 i0 P)
    {M : ℝ} {l0 : Λ} (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) (hc : ∀ r, I.presence r = r l0) :
    let lam := I.rate l0
    let γp := Real.exp (-lam * P.L)
    let γg := Real.exp (-lam * P.gap)
    let Γ := 2 * M * (1 - I.β) * P.x * pairJr P.x γp γg lam P.L P.count
    (∀ j, j ≠ c0 → j ≠ i0 →
      mindRelation (C.path P.prep) j c0 =
        mindRelation (C.path 0) j c0 / 2 * (1 + Real.exp (-Γ)) ∧
      mindRelation (C.path P.prep) j i0 =
        -(mindRelation (C.path 0) j c0 / 2 * (1 - Real.exp (-Γ)))) ∧
    pairJr P.x γp γg lam P.L P.count =
      ∑ k ∈ Finset.range P.count, (P.x * P.L + (pairRin P.x γp γg k - P.x) * (1 - γp) / lam) ∧
    ∫ w in (0:ℝ)..P.prep, mindTrace (C.path w) c0 l0 * P.level w =
      P.x * pairJr P.x γp γg lam P.L P.count ∧
    (∀ a k, k ≠ c0 → k ≠ i0 → ∀ t, 0 ≤ t → mindRelation (C.path t) a k = 0) ∧
    (∀ j, j ≠ c0 → j ≠ i0 → ∀ l t, 0 ≤ t → mindTrace (C.path t) j l = 0) ∧
    (∀ b, (b = c0 ∨ b = i0) →
      mindTrace (C.path P.prep) b l0 =
        pairRtest P.x γp γg P.count * Real.exp (-lam * P.delay)) := by
  intro lam γp γg Γ
  obtain ⟨hlam, hGp, hcyc⟩ := pairing_constants A gain_held P l0
  exact ⟨fun j h0 h1 ↦ C.competitor_links hci gain_held value_held hc hlam hGp hcyc h0 h1,
    pairJr_eq_sum hcyc P.count, C.presence_prep hci gain_held value_held hc hlam hGp hcyc,
    fun a k h0 h1 t ht ↦ C.idle_sender_link gain_held value_held hc h0 h1 a ht,
    fun j h0 h1 l t ht ↦ C.idle_trace h0 h1 l ht,
    (C.history_prep hci gain_held value_held hc hlam hGp hcyc).1⟩

/-- 12.27 clause 3 ((RC7.4)); ORDER O21. Every part held, as in clause 1. Admission: an admitted
instance I. Own conditions: those of clause 1, the residue 𝓡(r)=γ_Rr(λ₀) with γ_R ≥ 0 (`hres`), the
rectified transform ψ(z)=[z]₊ (`hψ`), and a held cue activity x_h with z_c=x_h+g ∈ [1/2,1−g).
Supplied step: none; noise-free. Conclusion: at the probe's entry (the comparison's state at H_prep
with the declared jump to x_h on the cue and zero elsewhere, `probeEntry`), with the cue alone
driven by e=z_c/(1−z_c)(σ+S_N+L_comp)−S_N and no pulse, where S_N=x_hW_N+γ_Rr_end^{(N)}e^{−λd} (W_N
the trained link of clause 1) and L_comp=x_hW⁰_Σ(1+e^{−Γ_predJ_r})/2 (W⁰_Σ=Σ_jW⁰_jc₀, clause 2): the
drive is nonnegative, the complete pool, cue, partner and every competitor included, is
𝒫*=(σ+S_N+L_comp)/(1−z_c), the cue's entering target is x_h, and the partner's is
𝒯_*=[(1−z_c)S_N/(σ+S_N+L_comp)−g]₊, explicit in N, L, ℓ, d and W⁰_Σ. -/
@[clause "12.27" 3]
theorem result_12_27_clause_3 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    {c0 i0 : Fin N} (hci : c0 ≠ i0) {P : PairingSchedule} (C : PairingComparison I c0 i0 P)
    {M γR : ℝ} {l0 : Λ} (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) (hc : ∀ r, I.presence r = r l0)
    (hres : ∀ r, I.residue r = γR * r l0) (hγR : 0 ≤ γR) (hψ : ∀ z, I.transform.ψ z = max z 0)
    {xh : ℝ} (hz1 : 1 / 2 ≤ xh + I.activity.g) (hz2 : xh + I.activity.g < 1 - I.activity.g) :
    let lam := I.rate l0
    let γp := Real.exp (-lam * P.L)
    let γg := Real.exp (-lam * P.gap)
    let WN := pairCompose (fun h ↦ pairG lam (2 * M * (1 - I.β) * P.x) (M * I.β * P.x) P.x P.L
        (pairRin P.x γp γg h)) (fun h ↦ pairJ lam (2 * M * (1 - I.β) * P.x) (M * I.β * P.x)
        (M * ((1 - I.β) * P.e + I.β * P.x)) P.x P.L (pairRin P.x γp γg h)) P.count
    let S := xh * WN + γR * (pairRtest P.x γp γg P.count * Real.exp (-lam * P.delay))
    let Γ := 2 * M * (1 - I.β) * P.x * pairJr P.x γp γg lam P.L P.count
    let Lc := xh * ((∑ j ∈ (Finset.univ.erase c0).erase i0, mindRelation (C.path 0) j c0) / 2 *
      (1 + Real.exp (-Γ)))
    let zc := xh + I.activity.g
    let e := zc / (1 - zc) * (I.activity.σ + S + Lc) - S
    let u : Fin N → ℝ := fun i ↦ if i = c0 then e else 0
    0 ≤ e ∧
    pool I.activity.σ (assembledInputs I.drift u 0 (C.probeEntry xh)) =
      (I.activity.σ + S + Lc) / (1 - zc) ∧
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u 0 (C.probeEntry xh)) c0
      = xh ∧
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u 0 (C.probeEntry xh)) i0
      = max ((1 - zc) * S / (I.activity.σ + S + Lc) - I.activity.g) 0 :=
  C.probe_target A hci gain_held value_held hc hres hγR hψ hz1 hz2

/-! ### 12.28 -/

omit [Fintype T] [Fintype J] in
/-- 12.28 clause 1 ((RC8.1)–(RC8.2)); ORDER O21. Every part held: attention held (the comparison's
mode is zero, `C.attention_held`), acts held (its input is a declared schedule, independent of
actions); gain and value enter neither D4 nor this statement. Admission-free: any instance I of the
equations (D4 is λ_l(x_i−r_il) whatever the coefficients). Own conditions: a held-activity
comparison C (its activities prescribed, its traces and relations solving D4 and II exactly along
them), a block [a,a+L] with a ≥ 0 on which content i's prescribed activity is the relaxing profile
x∞+(x⁰−x∞)e^{−ν(w−a)} (ν the instance's activity rate; a steady block has x⁰=x∞), and any trace rate
λ_l. Supplied step: none; noise-free. Conclusion: for every w ∈ [0,L],
r_il(a+w)=x∞+(r_il(a)−x∞)e^{−λ_lw}+λ_l(x⁰−x∞)𝓔_{λ_l,ν}(w), with 𝓔_{λ,ν}(w)=(e^{−νw}−e^{−λw})/(λ−ν),
and we^{−νw} at coincident rates λ_l=ν (`relaxE`); the block's endpoint is the next block's
entering trace, none reset, and a zero-length block is the identity. -/
@[clause "12.28" 1]
theorem result_12_28_clause_1 {I : EquationInstance N n T Λ J} (C : HeldComparison I)
    {a L x0 xinf : ℝ} (ha : 0 ≤ a) (i : Fin N) (l : Λ)
    (hx : ∀ w ∈ Ico a (a + L), C.activity w i =
      xinf + (x0 - xinf) * Real.exp (-I.activity.ν * (w - a))) {w : ℝ} (hw : w ∈ Icc 0 L) :
    mindTrace (C.path (a + w)) i l = xinf + (mindTrace (C.path a) i l - xinf) *
      Real.exp (-I.rate l * w) + I.rate l * (x0 - xinf) * relaxE (I.rate l) I.activity.ν w :=
  C.block_trace ha i l hx hw

omit [Fintype T] [Fintype J] in
/-- 12.28 clause 2 ((RC8.3)); ORDER O22. Every part held, each a named hypothesis: gain held
(`gain_held`, M constant), value held (`value_held`, D(u,q,v)=u+q), attention held (the comparison's
mode is zero, `C.attention_held`), acts held (its input a declared schedule); with paragraph 1's
linear presence c(r)=Σ_λγ_λr(λ) (`hc`). Own conditions: a held-activity comparison C; for the
history, K consecutive blocks [a_k,a_k+L_k), a_k=a₀+Σ_{h<k}L_h, a₀ ≥ 0, L_k ≥ 0, on each of which
every content's activity is the relaxing profile x∞_k+(x⁰_k-x∞_k)e^{-ν(w-a_k)} and the receiver's
input the constant e_k. Supplied step: none; noise-free. Conclusion. (i) For any block data
(`RowBlock`: M, β, ν, the receiver drive e, γ, the trace rates, x⁰, x∞, the entering traces r⁰) and
every receiver i (every row, the reverse and competing rows included), the evaluated matrices
K_{i,m}=[[-M(1-β)Σ_{h≤m}𝒞_hx_{m-h}^T-Mβx_{i,m}Id, M(1-β)e𝒞_m+MβΣ_{h≤m}x_{i,h}𝒞_{m-h}],[0,0]] (`gen`,
from (RC8.1)–(RC8.2)'s coefficients `actCoeff`, `traceCoeff`, coincident rates included) sum at
every w to the row's II coefficients along the block, with Σ_m‖K_{i,m}‖R^m finite for every R; the
propagator's coefficients V_0=Id, (k+1)V_{k+1}=Σ_{m≤k}K_mV_{k-m} (`propCoeff`) are the finite
composition sum Σ_jΣ_{p: Σp=k-j}K_{p_0}⋯K_{p_{j-1}}/Π_h(Σ_{l≥h}p_l+(j-h)) (`compTerm`, the latest
block first), and Σ_k‖V_k‖|L|^k converges at every L. (ii) Through the history, the augmented row
(W_i,1) at every block boundary a_k is the ordered product V^{(k-1)}(L_{k-1})⋯V^{(0)}(L_0) of the
blocks' evaluated propagators applied to (W_i(a₀),1), each block's entering traces the comparison's
traces at its start (clause 1 carries them). (iii) Block order matters: two steady blocks with the
same activities x (x_i > 0, x ≥ 0, traces at their activities), presence column (Σγ)x ≠ 0 with Σγ ≥
0, M > 0, 0 < β < 1, unequal receiver drives and positive lengths have noncommuting propagators. -/
@[clause "12.28" 2]
theorem result_12_28_clause_2 {I : EquationInstance N n T Λ J} (C : HeldComparison I) {M : ℝ}
    (gain_held : ∀ z, I.gain z = M) (value_held : ∀ u q v, I.drive u q v = u + q) {γ : Λ → ℝ}
    (hc : ∀ r, I.presence r = ∑ l, γ l * r l) :
    (∀ (B : RowBlock N Λ) (i : Fin N),
      (∀ w, HasSum (fun m ↦ w ^ m • B.gen i m)
        (augGen (fun j l ↦ -(B.M * (1 - B.β)) * (B.pres j w * B.act l w) -
            (if j = l then B.M * B.β * B.act i w else 0))
          (fun j ↦ B.M * (1 - B.β) * B.e * B.pres j w + B.M * B.β * (B.act i w * B.pres j w)))) ∧
      (∀ R, 0 ≤ R → Summable fun m ↦ ‖B.gen i m‖ * R ^ m) ∧
      (∀ k : ℕ, ((k : ℝ) + 1) • propCoeff (B.gen i) (k + 1) =
        ∑ m ∈ Finset.range (k + 1), B.gen i m * propCoeff (B.gen i) (k - m)) ∧
      (∀ k : ℕ, propCoeff (B.gen i) k = ∑ j ∈ Finset.range (k + 1),
        ∑ p ∈ Finset.Nat.antidiagonalTuple j (k - j), compTerm (B.gen i) p) ∧
      (∀ L, Summable fun k ↦ ‖propCoeff (B.gen i) k‖ * |L| ^ k)) ∧
    (∀ {a0 : ℝ}, 0 ≤ a0 → ∀ (K : ℕ) (L : ℕ → ℝ), (∀ k, 0 ≤ L k) → ∀ (x0 xinf : ℕ → Fin N → ℝ)
      (e : ℕ → ℝ) (i : Fin N),
      (∀ k < K, ∀ w ∈ Ico (a0 + ∑ h ∈ Finset.range k, L h) (a0 + ∑ h ∈ Finset.range k, L h + L k),
        ∀ j, C.activity w j = xinf k j + (x0 k j - xinf k j) *
          Real.exp (-I.activity.ν * (w - (a0 + ∑ h ∈ Finset.range k, L h)))) →
      (∀ k < K, ∀ w ∈ Ico (a0 + ∑ h ∈ Finset.range k, L h) (a0 + ∑ h ∈ Finset.range k, L h + L k),
        C.input w i = e k) →
      let a : ℕ → ℝ := fun k ↦ a0 + ∑ h ∈ Finset.range k, L h
      let blk : ℕ → RowBlock N Λ := fun k ↦ ⟨M, I.β, I.activity.ν, e k, γ, I.rate, x0 k, xinf k,
        fun j l ↦ mindTrace (C.path (a k)) j l⟩
      let V : ℕ → AugRow N →L[ℝ] AugRow N := fun k ↦
        powerSeriesFun (propCoeff ((blk k).gen i)) (L k)
      ∀ k ≤ K, ((fun j ↦ mindRelation (C.path (a k)) i j, 1) : AugRow N) =
        orderedProduct V k (fun j ↦ mindRelation (C.path a0) i j, 1)) ∧
    (∀ (B1 B2 : RowBlock N Λ) (i : Fin N) (x : Fin N → ℝ), B1.M = B2.M → B1.β = B2.β →
      B1.γ = B2.γ → B1.x0 = x → B1.xinf = x → (∀ j l, B1.r0 j l = x j) → B2.x0 = x →
      B2.xinf = x → (∀ j l, B2.r0 j l = x j) → 0 < B1.M → 0 < B1.β → B1.β < 1 → 0 < x i →
      (∀ j, 0 ≤ x j) → 0 ≤ ∑ l, B1.γ l → (fun j ↦ (∑ l, B1.γ l) * x j) ≠ 0 → B1.e ≠ B2.e →
      ∀ {L1 L2 : ℝ}, 0 < L1 → 0 < L2 →
      powerSeriesFun (propCoeff (B2.gen i)) L2 * powerSeriesFun (propCoeff (B1.gen i)) L1 ≠
        powerSeriesFun (propCoeff (B1.gen i)) L1 * powerSeriesFun (propCoeff (B2.gen i)) L2) :=
  ⟨fun B i ↦ ⟨B.gen_hasSum i, B.gen_summable i, propCoeff_succ (B.gen i),
      propCoeff_eq_compSum (B.gen i), propCoeff_summable (B.gen i) (B.gen_summable i)⟩,
    fun ha0 K L hL x0 xinf e i hx hu ↦ C.history_rows gain_held value_held hc ha0 K L hL x0 xinf
      e i hx hu,
    fun B1 B2 i x hM hβ hγ h1 h2 h3 h4 h5 h6 hM0 hβ0 hβ1 hxi hxn hγ0 hCv he _ _ hL1 hL2 ↦
      RowBlock.block_order B1 B2 i x hM hβ hγ h1 h2 h3 h4 h5 h6 hM0 hβ0 hβ1 hxi hxn hγ0 hCv he
        hL1 hL2⟩

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- 12.28 clause 4 ((RC8.6)–(RC8.8)); ORDER O21. Every part held; the probe holds every entering
target during the test. Admission: I's activity rate ν>0 (`ActivityParameters`). Own conditions: a
deadline H ≥ 0, the sought content's held target 𝒯 and entering activity x*, and a fixed cohort of
awareness thresholds independent of the reference: a fraction π₀ with α=0, a fraction π₁ with
support threshold Θ uniform on [Θ_lo,Θ_hi] and α=Γ₀[Θ/(Θ+𝒢₀)−g] (Γ₀>0, 𝒢₀>0,
Θ_hi>Θ_lo>g𝒢₀/(1−g)), the rest with a fixed α_∞. Supplied step: none; noise-free. Conclusion: I's
held-target profile x(t)=𝒯+(x*−𝒯)e^{−νt} solves I with that target, and reaches α by H exactly when
α ≤ m_*=max{x*,(1−Γ_H)x*+Γ_H𝒯}, Γ_H=1−e^{−νH}; the cohort's reference recall (each member aware
when its own α is reached by H, averaged over the fixed cohort, `cohortRecall`) is exactly
𝓕_α(m_*)=π₀1[m_*≥0]+π₁𝒰(m_*)+(1−π₀−π₁)1[m_*≥α_∞], 𝒰 inverting the support threshold with no implicit
solve (`thresholdF`); the sought target reads its support S against the complete other load
𝒢=σ+Σ_{j≠i}ψ(𝓘_j); and in the linear-read corner (H the calibration deadline, Γ₀=Γ_H, x*=0,
𝒢=𝒢₀, S ∈ [Θ_lo,Θ_hi], α_∞>Γ₀(1−g)) the target is S/(S+𝒢₀)−g>0 and the recall is
π₀+π₁(S−Θ_lo)/(Θ_hi−Θ_lo) (RC8.8). This is the reference recall, not the actual mean. -/
@[clause "12.28" 4]
theorem result_12_28_clause_4 (I : EquationInstance N n T Λ J) {H T0 x0 π0 π1 Γ0 G0 lo hi αinf : ℝ}
    (hH : 0 ≤ H) (hΓ0 : 0 < Γ0) (hG0 : 0 < G0)
    (hlo : I.activity.g * G0 / (1 - I.activity.g) < lo) (hlohi : lo < hi) :
    let ν := I.activity.ν
    let g := I.activity.g
    ReferenceEquation ν T0 (referenceActivity ν T0 x0) ∧
    (∀ α, (∃ t ∈ Icc 0 H, α ≤ referenceActivity ν T0 x0 t) ↔ α ≤ probeMax ν H T0 x0) ∧
    cohortRecall ν H T0 x0 π0 π1 Γ0 G0 g lo hi αinf =
      thresholdF π0 π1 Γ0 G0 g lo hi αinf (probeMax ν H T0 x0) ∧
    (∀ (Jv : Fin N → ℝ) (i : Fin N), normalizedTarget I.activity.σ g Jv i =
      max (Jv i / (Jv i + (I.activity.σ + ∑ j ∈ Finset.univ.erase i, Jv j)) - g) 0) ∧
    (0 < H → (1 - Real.exp (-ν * H)) * (1 - g) < αinf → ∀ S ∈ Icc lo hi,
      0 < S / (S + G0) - g ∧
      thresholdF π0 π1 (1 - Real.exp (-ν * H)) G0 g lo hi αinf
        (probeMax ν H (S / (S + G0) - g) 0) = π0 + π1 * ((S - lo) / (hi - lo))) := by
  intro ν g
  have hν := I.activity.ν_pos
  have hg := I.activity.g_pos
  have hg1 := I.activity.g_lt_one
  exact ⟨referenceActivity_solves ν T0 x0, fun α ↦ probe_reaches_iff hν hH,
    cohortRecall_eq hν hH hΓ0 hG0 hg hg1 hlo hlohi, fun Jv i ↦ target_other_load _ g Jv i,
    fun hH0 hαinf S hS ↦ linear_read_corner hν hH0 hG0 hg hg1 hlo hlohi hαinf hS⟩

/-- 12.28 clause 5 ((RC8.9)–(RC8.10)); ORDER O21. Every part held, each a named hypothesis: gain
held (`gain_held`, M constant), value held (`value_held`, D(u,q,v)=u+q), attention held (the
comparison's mode is zero, `C.attention_held`), acts held (its input a declared schedule).
Admission: an admitted instance I. Own conditions: a held-activity comparison C. Supplied step:
none; noise-free, the reference recall, not the actual mean. Conclusion. Forgetting: across a delay
[a,a+d] in which content i is inactive each of its traces decays as r_l(a+d)=r_l(a)e^{−λ_ld}; if
every activity and input are zero there, every link keeps its value (II exactly zero though traces
linger); and with the read conditions (the nontrace support Θ_lo, nonnegative read weights γ_lr_l(a)
summing to Θ_hi−Θ_lo, the calibration deadline, a zero start and the matched load 𝒢₀ of clause 4's
corner) the cohort recall after the delay is π₀+π₁Σ_lw_le^{−λ_ld}, w_l=γ_lr_l(a)/(Θ_hi−Θ_lo),
Σ_lw_l=1 (RC8.9): an exponential exactly when the positive weights share one rate. Acquisition: on a
block [a,a+τ] with every activity held at x (x ≥ 0, x_i>0), every trace entering at its activity,
constant input u and the receiver row entering parallel to the presence column 𝒞_j=c(x_j), the row
stays parallel, W_i(a+t)=W_i^∞+(W_i(a)−W_i^∞)e^{−Ω_it}, Ω_i=M{βx_i+(1−β)x^T𝒞}>0,
W_i^∞=[(1−β)u_i+βx_i]/[βx_i+(1−β)x^T𝒞]·𝒞, both writers kept; and with the support varying only
through the tested link from a cue at x_c>0, increasing, and Θ_lo=S(0), Θ_hi=S(∞), the cohort recall
after N exposures of length L (NL ≤ τ) is π₀+π₁(1−e^{−Ω_iLN}) (RC8.10). -/
@[clause "12.28" 5]
theorem result_12_28_clause_5 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (C : HeldComparison I) {M : ℝ} (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q) :
    (∀ (a d : ℝ) (i : Fin N), 0 ≤ a → 0 ≤ d → (∀ w ∈ Ico a (a + d), C.activity w i = 0) →
      ∀ l, mindTrace (C.path (a + d)) i l = mindTrace (C.path a) i l * Real.exp (-I.rate l * d)) ∧
    (∀ (a d : ℝ), 0 ≤ a → 0 ≤ d → (∀ w ∈ Ico a (a + d), C.activity w = 0) →
      (∀ w ∈ Ico a (a + d), C.input w = 0) →
      ∀ i j, mindRelation (C.path (a + d)) i j = mindRelation (C.path a) i j) ∧
    (∀ (H π0 π1 G0 lo hi αinf d : ℝ) (γ r : Λ → ℝ), 0 < H → 0 < G0 →
      I.activity.g * G0 / (1 - I.activity.g) < lo → lo < hi →
      (1 - Real.exp (-I.activity.ν * H)) * (1 - I.activity.g) < αinf → 0 ≤ d →
      (∀ l, 0 ≤ γ l * r l) → ∑ l, γ l * r l = hi - lo →
      let S := lo + ∑ l, γ l * (r l * Real.exp (-I.rate l * d))
      thresholdF π0 π1 (1 - Real.exp (-I.activity.ν * H)) G0 I.activity.g lo hi αinf
          (probeMax I.activity.ν H (S / (S + G0) - I.activity.g) 0) =
        π0 + π1 * ∑ l, (γ l * r l / (hi - lo)) * Real.exp (-I.rate l * d) ∧
      ∑ l, γ l * r l / (hi - lo) = 1) ∧
    (∀ (a τ : ℝ) (x u : Fin N → ℝ) (i : Fin N) (z0 : ℝ), 0 ≤ a → (∀ j, 0 ≤ x j) → 0 < x i →
      (∀ w ∈ Icc a (a + τ), C.activity w = x) → (∀ w ∈ Icc a (a + τ), C.input w = u) →
      (∀ j l, mindTrace (C.path a) j l = x j) →
      (∀ j, mindRelation (C.path a) i j = z0 * I.presence (fun _ ↦ x j)) →
      let Cv : Fin N → ℝ := fun j ↦ I.presence (fun _ ↦ x j)
      let L := ∑ j, Cv j * x j
      let Ω := M * (I.β * x i + (1 - I.β) * L)
      let zinf := ((1 - I.β) * u i + I.β * x i) / (I.β * x i + (1 - I.β) * L)
      0 < Ω ∧ (∀ t ∈ Icc 0 τ, ∀ j, mindRelation (C.path (a + t)) i j =
        zinf * Cv j + (mindRelation (C.path a) i j - zinf * Cv j) * Real.exp (-Ω * t))) ∧
    (∀ (H π0 π1 G0 αinf S0 xc W0 Winf Ω t : ℝ), 0 < H → 0 < G0 →
      I.activity.g * G0 / (1 - I.activity.g) < S0 → 0 < xc → W0 < Winf →
      (1 - Real.exp (-I.activity.ν * H)) * (1 - I.activity.g) < αinf → 0 ≤ Ω → 0 ≤ t →
      let S := S0 + xc * ((Winf + (W0 - Winf) * Real.exp (-Ω * t)) - W0)
      thresholdF π0 π1 (1 - Real.exp (-I.activity.ν * H)) G0 I.activity.g S0
          (S0 + xc * (Winf - W0)) αinf (probeMax I.activity.ν H (S / (S + G0) - I.activity.g) 0) =
        π0 + π1 * (1 - Real.exp (-Ω * t))) := by
  have hν := I.activity.ν_pos
  have hg := I.activity.g_pos
  have hg1 := I.activity.g_lt_one
  refine ⟨fun a d i ha hd hx l ↦ C.blank_trace ha hd i l hx,
    fun a d ha hd hx hu i j ↦ C.blank_rows gain_held value_held ha hd hx hu i j,
    fun H π0 π1 G0 lo hi αinf d γ r hH hG0 hlo hlohi hαinf hd hw hsum ↦
      blank_retention_read hν hH hG0 hg hg1 hlo hlohi hαinf hd I.rate γ r A.rate_positive hw hsum,
    fun a τ x u i z0 ha hx0 hxi hx hu hr hpar ↦ ?_,
    fun H π0 π1 G0 αinf S0 xc W0 Winf Ω t hH hG0 hlo hxc hinc hαinf hΩ ht ↦
      acquisition_read hν hH hG0 hg hg1 hlo hxc hinc hαinf hΩ t ht⟩
  intro Cv L Ω zinf
  have hM : 0 < M := by rw [← gain_held 0]; exact A.gain_positive 0 le_rfl
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (A.presence_nonnegative _ (fun _ ↦ hx0 j)) (hx0 j)
  have hden : 0 < I.β * x i + (1 - I.β) * L := by
    have := A.binding_positive; have := A.binding_lt_one; nlinarith
  exact ⟨mul_pos hM hden, fun t ht j ↦
    C.steady_row gain_held value_held ha x u hx hu hr i z0 hpar ht hden.ne' j⟩

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- 12.28 clause 6 (the spectral rows); ORDER O21. Every part held, as in clause 5, whose
single-rate corner (RC8.9)/(RC8.10) each cohort member reads: recall π₀+π₁e^{−zd} after a delay d,
or π₀+π₁(1−e^{−zN}) after N exposures, z the member's one observable rate. Own conditions: the
cohort's fixed spectrum of observable rates, shape k>0 and rate a>0 (Gamma), scale c>0 (Lévy, the
positive stable law of index ½), d ≥ 0; the same π₀,π₁ and read calibration for every member.
Supplied step: none; noise-free reference averages, not the actual mean. Conclusion: each spectrum
is a probability density on z>0; under the Gamma spectrum the cohort recall after a delay d is
π₀+π₁(a/(a+d))^k=π₀+π₁(1+d/a)^{−k}, the shifted power (k=1 the hyperbola), and after N exposures
π₀+π₁[1−(1+N/a)^{−k}], the power acquisition deficit; under the Lévy spectrum it is π₀+π₁e^{−c√d},
the root exponential (by the substitution u=w−b/w, ∫_0^∞e^{−w²−b²/w²}dw=(√π/2)e^{−2b}); and a cohort
whose Lévy scale is itself Gamma distributed has π₀+π₁(1+√d/a)^{−k}, the root hyperbola for k=1. -/
@[clause "12.28" 6]
theorem result_12_28_clause_6 {k a c d π0 π1 : ℝ} (hk : 0 < k) (ha : 0 < a) (hc : 0 < c)
    (hd : 0 ≤ d) :
    (∫ z in Ioi (0:ℝ), gammaDensity k a z = 1) ∧
    (∫ z in Ioi (0:ℝ), (π0 + π1 * Real.exp (-(z * d))) * gammaDensity k a z =
      π0 + π1 * (a / (a + d)) ^ k) ∧
    (a / (a + d)) ^ k = (1 + d / a) ^ (-k) ∧
    (∀ N : ℕ, ∫ z in Ioi (0:ℝ), (π0 + π1 * (1 - Real.exp (-(z * N)))) * gammaDensity k a z =
      π0 + π1 * (1 - (1 + N / a) ^ (-k))) ∧
    (∫ z in Ioi (0:ℝ), levyDensity c z = 1) ∧
    (∫ z in Ioi (0:ℝ), (π0 + π1 * Real.exp (-(z * d))) * levyDensity c z =
      π0 + π1 * Real.exp (-(c * √d))) ∧
    (∫ c' in Ioi (0:ℝ), gammaDensity k a c' *
        ∫ z in Ioi (0:ℝ), (π0 + π1 * Real.exp (-(z * d))) * levyDensity c' z =
      π0 + π1 * (1 + √d / a) ^ (-k)) := by
  have hpow : ∀ x : ℝ, 0 ≤ x → (a / (a + x)) ^ k = (1 + x / a) ^ (-k) := by
    intro x hx
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  refine ⟨(gamma_cohort (π0 := 0) (π1 := 0) hk ha hd).1, (gamma_cohort hk ha hd).2, hpow d hd,
    fun N ↦ by rw [gamma_acquisition hk ha N, hpow N (Nat.cast_nonneg N)],
    (levy_cohort (π0 := 0) (π1 := 0) hc hd).1, (levy_cohort hc hd).2, ?_⟩
  rw [roothyp_cohort hk ha hd, hpow _ (Real.sqrt_nonneg d)]

/-- 12.28 clause 7 (the logarithmic row and (RC8.11)); ORDER O22. Every part held, as in clause 5,
whose read each cohort member's rate enters; the held parts enter no term here, which concerns the
read's rate spectrum. Own conditions: a finite measure μ of observable rates carried by z ≥ 0 (a
positive mixture: retention ∫e^{-zd}dμ(z)); for the substitute, rates log-uniform on [Ω_lo,Ω_hi], 0
< Ω_lo < Ω_hi, L=log(Ω_hi/Ω_lo). Supplied step: none; noise-free reference reads, not the actual
mean. Conclusion. (i) No positive mixture equals Γ₀-Γ₁log(d+c) on any open interval (a,b) of
positive delays, for any Γ₁ ≠ 0 and origin shift c ≥ 0: the mixture's transform is analytic on the
right half plane, so the equality would hold at every positive delay, where the mixture stays in
[0,μ(ℝ)] and the logarithm leaves it (an origin shift does not repair it). (ii) The log-uniform
curve 𝒱_log(d)=∫_{Ω_lo}^{Ω_hi}e^{-zd}dz/(zL) (`logUniformCurve`) has 𝒱_log(0)=1 and, for d > 0,
𝒱_log(d)=(E₁(Ω_lo d)-E₁(Ω_hi d))/L with E₁(z)=∫_z^∞e^{-w}/w dw (`expIntegralE1`); E₁(z)=-γ-log
z-Σ_{m≥1}(-z)^m/(m·m!) for z > 0, absolutely convergent, γ Euler's constant; the small-argument
remainder Ein(z)=∫_0^z(1-e^{-w})/w dw=E₁(z)+log z+γ lies in [0,z] and 0 ≤ E₁(z) ≤ e^{-z}/z; hence
|𝒱_log(d)-(-γ-log(Ω_lo d))/L| ≤ (Ω_lo d+e^{-Ω_hi d}/(Ω_hi d))/L. -/
@[clause "12.28" 7]
theorem result_12_28_clause_7 :
    (∀ (μ : Measure ℝ), IsFiniteMeasure μ → μ (Iio 0) = 0 → ∀ {Γ0 Γ1 c a b : ℝ}, Γ1 ≠ 0 →
      0 ≤ c → 0 < a → a < b →
      ¬ ∀ d ∈ Ioo a b, ∫ z, Real.exp (-z * d) ∂μ = Γ0 - Γ1 * Real.log (d + c)) ∧
    (∀ {lo hi : ℝ}, 0 < lo → lo < hi →
      logUniformCurve lo hi 0 = 1 ∧
      (∀ d, 0 < d → logUniformCurve lo hi d =
        (expIntegralE1 (lo * d) - expIntegralE1 (hi * d)) / Real.log (hi / lo)) ∧
      (∀ d, 0 < d → |logUniformCurve lo hi d -
          (-Real.eulerMascheroniConstant - Real.log (lo * d)) / Real.log (hi / lo)| ≤
        (lo * d + Real.exp (-(hi * d)) / (hi * d)) / Real.log (hi / lo))) ∧
    (∀ z : ℝ, 0 < z →
      HasSum (fun m : ℕ ↦ (-z) ^ (m + 1) / ((m + 1) * Nat.factorial (m + 1)))
        (-Real.eulerMascheroniConstant - Real.log z - expIntegralE1 z) ∧
      expIntegralE1 z + Real.log z + Real.eulerMascheroniConstant = expIntegralEin z ∧
      0 ≤ expIntegralEin z ∧ expIntegralEin z ≤ z ∧
      0 ≤ expIntegralE1 z ∧ expIntegralE1 z ≤ Real.exp (-z) / z) :=
  ⟨fun μ _ hμ _ _ _ _ _ hΓ1 hc ha hab ↦ mixture_ne_log μ hμ hΓ1 hc ha hab,
    fun hlo hlh ↦ ⟨(logUniformCurve_eq hlo hlh).1, (logUniformCurve_eq hlo hlh).2,
      fun _ hd ↦ logUniformCurve_error hlo hlh hd⟩,
    fun z hz ↦ ⟨expIntegralE1_series hz, e1_add_log z hz, (expIntegralEin_bounds hz.le).1,
      (expIntegralEin_bounds hz.le).2, (expIntegralE1_bounds hz).1, (expIntegralE1_bounds hz).2⟩⟩

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- 12.28 clause 8 ((RC8.12) and the nearest forms); ORDER O21. Every part held, as in clause 5. Own
conditions: those of each part. Supplied step: none; noise-free reference quantities, not the actual
mean. Conclusion. Activation: a trace starting at zero and solving D4 along rectangular
presentations of heights x_h, lengths L_h and ending times t_h ≤ t is
Σ_hx_h(1−e^{−λL_h})e^{−λ(t−t_h)}, so a linear residue read is the finite exponentially aged sum
(RC8.12); no finite exponential sum equals a positive power-of-age sum Σ_hΓ_h(t−t_h)^{−d_h} over all
large ages, and taking logarithms of positive reads does not change that, so ACT-R's base level is
not a finite linear-trace identity; under a Gamma population of trace rates (shape k, rate a) a
rectangle's mean residue is the difference of two powers x[(a/(a+s))^k−(a/(a+s+L))^k]; for any
nondegenerate two-point distribution of support E log S<log E S and E[S/(S+𝒢₀)]<E S/(E S+𝒢₀)
(averaging after the normalization is not normalizing the average); a log-logistic support threshold
gives the logistic read S^k/(S^k+Θ₀^k)=1/(1+e^{−k(log S−log Θ₀)}), the threshold being crossed
exactly when the support reaches it. Practice time: from rest a held target 𝒯>α is first reached at
H_hit=ν⁻¹log[𝒯/(𝒯−α)] (never if 𝒯 ≤ α), and on a single learning rate the latency excess is
cε+O(ε²), ε=e^{−ΩLN}, with c=α𝒢₀ΔS/(ν𝒯∞(𝒯∞−α)(S∞+𝒢₀)²) ≠ 0. Savings: the exponential row reaches a
criterion W_crit<W∞ from W₀ ≤ W_crit after Ω⁻¹log[(W∞−W₀)/(W∞−W_crit)], so the savings ratio is
−log(1−W_ret/W∞)/log[W∞/(W∞−W_crit)]. -/
@[clause "12.28" 8]
theorem result_12_28_clause_8 :
    (∀ (m : ℕ) (lam t : ℝ) (xs Ls ts : Fin m → ℝ) (r : ℝ → ℝ), lam ≠ 0 → 0 ≤ t →
      (∀ h, 0 ≤ ts h - Ls h) → (∀ h, 0 ≤ Ls h) → (∀ h, ts h ≤ t) → ContinuousOn r (Icc 0 t) →
      r 0 = 0 → (∀ s ∈ Icc 0 t, r s = r 0 + ∫ w in (0:ℝ)..s, lam * ((∑ h, xs h *
        (if ts h - Ls h ≤ w ∧ w < ts h then 1 else 0)) - r w)) →
      r t = ∑ h, xs h * (1 - Real.exp (-lam * Ls h)) * Real.exp (-lam * (t - ts h))) ∧
    (∀ {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ] (c lam : ι → ℝ) (Γ d tt : κ → ℝ)
      (t0 : ℝ),
      (∀ i, 0 < lam i) → (∀ k, 0 < Γ k) →
      (¬ ∀ t, t0 ≤ t → ∑ i, c i * Real.exp (-lam i * t) = ∑ k, Γ k * (t - tt k) ^ (-d k)) ∧
      ((∀ t, t0 ≤ t → 0 < ∑ i, c i * Real.exp (-lam i * t)) →
        ¬ ∀ t, t0 ≤ t → Real.log (∑ i, c i * Real.exp (-lam i * t)) =
          Real.log (∑ k, Γ k * (t - tt k) ^ (-d k)))) ∧
    (∀ k a s L x : ℝ, 0 < k → 0 < a → 0 ≤ s → 0 ≤ L →
      ∫ lam in Ioi (0:ℝ), x * (1 - Real.exp (-lam * L)) * Real.exp (-lam * s) *
        gammaDensity k a lam = x * ((a / (a + s)) ^ k - (a / (a + (s + L))) ^ k)) ∧
    (∀ S1 S2 p G : ℝ, 0 < S1 → 0 < S2 → S1 ≠ S2 → 0 < p → p < 1 → 0 < G →
      p * Real.log S1 + (1 - p) * Real.log S2 < Real.log (p * S1 + (1 - p) * S2) ∧
      p * (S1 / (S1 + G)) + (1 - p) * (S2 / (S2 + G)) <
        (p * S1 + (1 - p) * S2) / ((p * S1 + (1 - p) * S2) + G)) ∧
    (∀ S Θ0 k : ℝ, 0 < S → 0 < Θ0 →
      S ^ k / (S ^ k + Θ0 ^ k) = 1 / (1 + Real.exp (-k * (Real.log S - Real.log Θ0)))) ∧
    (∀ Γ0 G0 g Θ S : ℝ, 0 < Γ0 → 0 < G0 → 0 < Θ → 0 < S → g < S / (S + G0) →
      (max (Γ0 * (Θ / (Θ + G0) - g)) 0 ≤ Γ0 * (S / (S + G0) - g) ↔ Θ ≤ S)) ∧
    (∀ ν T α : ℝ, 0 < ν → 0 < α →
      (α < T → 0 < ν⁻¹ * Real.log (T / (T - α)) ∧
        T * (1 - Real.exp (-ν * (ν⁻¹ * Real.log (T / (T - α))))) = α ∧
        ∀ t, 0 ≤ t → t < ν⁻¹ * Real.log (T / (T - α)) → T * (1 - Real.exp (-ν * t)) < α) ∧
      (T ≤ α → ∀ t, 0 ≤ t → T * (1 - Real.exp (-ν * t)) < α)) ∧
    (∀ ν α g G0 Sinf ΔS : ℝ, 0 < ν → 0 < α → 0 < G0 → 0 < Sinf → α < Sinf / (Sinf + G0) - g →
      let Tf : ℝ → ℝ := fun ε ↦ (Sinf - ΔS * ε) / (Sinf - ΔS * ε + G0) - g
      let lat : ℝ → ℝ := fun ε ↦ ν⁻¹ * (Real.log (Tf ε) - Real.log (Tf ε - α))
      ∃ ε0 > 0, ∃ C, ∀ ε ∈ Icc 0 ε0, |lat ε - lat 0 -
        α * G0 * ΔS / (ν * Tf 0 * (Tf 0 - α) * (Sinf + G0) ^ 2) * ε| ≤ C * ε ^ 2) ∧
    (∀ Ω Winf Wcrit W0 : ℝ, 0 < Ω → Wcrit < Winf → W0 ≤ Wcrit →
      let H := Ω⁻¹ * Real.log ((Winf - W0) / (Winf - Wcrit))
      0 ≤ H ∧ Winf + (W0 - Winf) * Real.exp (-Ω * H) = Wcrit ∧
        ∀ t, 0 ≤ t → t < H → Winf + (W0 - Winf) * Real.exp (-Ω * t) < Wcrit) ∧
    (∀ Ω Winf Wcrit Wret : ℝ, 0 < Ω → Wcrit < Winf → 0 < Wcrit → Wret < Winf →
      (Ω⁻¹ * Real.log ((Winf - 0) / (Winf - Wcrit)) -
        Ω⁻¹ * Real.log ((Winf - Wret) / (Winf - Wcrit))) /
        (Ω⁻¹ * Real.log ((Winf - 0) / (Winf - Wcrit))) =
      -Real.log (1 - Wret / Winf) / Real.log (Winf / (Winf - Wcrit))) :=
  ⟨fun _ _ _ xs Ls ts r hlam ht hstart hL hend hr hr0 heq ↦
      rect_trace hlam ht xs Ls ts hstart hL hend r hr hr0 heq,
    fun c lam Γ d tt t0 hlam hΓ ↦ ⟨exp_sum_ne_power_sum c lam hlam Γ d tt hΓ
      (Classical.arbitrary _) t0, fun hpos ↦ log_exp_sum_ne_log_power_sum c lam hlam Γ d tt hΓ
        (Classical.arbitrary _) t0 hpos⟩,
    fun _ _ _ _ _ hk ha hs hL ↦ gamma_rect_mean hk ha hs hL,
    fun _ _ _ _ h1 h2 h12 hp0 hp1 hG ↦ two_point_jensen h1 h2 h12 hp0 hp1 hG,
    fun _ _ _ hS hΘ ↦ loglogistic_read hS hΘ,
    fun _ _ _ _ _ hΓ0 hG0 hΘ hS hT ↦ support_threshold_iff hΓ0 hG0 hΘ hS hT,
    fun _ _ _ hν hα ↦ latency_formula hν hα,
    fun _ _ _ _ _ _ hν hα hG0 hS hT ↦ latency_excess hν hα hG0 hS hT,
    fun _ _ _ _ hΩ hcrit h0 ↦ savings_time hΩ hcrit h0,
    fun _ _ _ _ hΩ hcrit hc0 hret ↦ savings_ratio hΩ hcrit hc0 hret⟩

/-! ### 12.29 -/

/-- 12.29 clause 2 ((RC9.1)–(RC9.2), gain); ORDER O21. Every part moving. Admission: an admitted
instance I and any other gain function M₂ (the instance with only its gain changed, `withRates M₂
η`). Supplied step: none; noise-free reference continuations. Conclusion. At any state, input and
mode the changed gain changes each relation's write by exactly ΔM·𝒥_ij at the same structural
bracket (strengthening a positive write, deepening a negative one; global to every structural write)
and no activity, value or trace drift. For two reference continuations from one matched state with
the same right-continuous nonnegative input and fixed binary native mode, each coordinate's right
derivative at 0 its complete drift (the first under M, the second under M₂), traces nonnegative:
every raw input's difference has right derivative ΔM·𝒥^I_j, 𝒥^I_j=Σ_l𝒥_jlx_l (`gain_raw_input`); on
unit-slope transform branches (every raw input off zero, the target's positive) the target
arguments' difference has right derivative ΔM·K_i, K_i=(G_i𝒥^I_i−S_iΣ_{j≠i,𝓘_j>0}𝒥^I_j)/ (S_i+G_i)²
(`gainK`); after rectification the targets' difference has right derivative ΔM·K_i if Z_i>0, 0 if
Z_i<0, and [ż+ΔM·K_i]₊−[ż]₊ at the boundary Z_i=0 (generally not [ΔM·K_i]₊). Either sign occurs: at
activities and presences (1/4,0,1/2), drives (2,0,3), σ=1, β=1/2, g=1/10 and only the target's link
from the first equal to 4, Z=3/70>0 and K=−235/6272<0; with zero rows, (1/4,1/10,1/2) and drives
(2,2,3), Z=3/20>0 and K=1419/512000>0; at the first state with g=1/5, Z=−2/35<0, so the gain changes
neither target there. These are instantaneous effects, not signs for later recall. -/
@[clause "12.29" 2]
theorem result_12_29_clause_2 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (M2 : (T → Fin n → ℝ) → ℝ) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ),
      (∀ i j, assembledDrift (I.withRates M2 I.η).drift u q s (.inl (i, j)) -
          assembledDrift I.drift u q s (.inl (i, j)) =
        (M2 (fun a b ↦ |assembledResidual I.drift u s a b|) - currentGain I.drift u s) *
          structuralBracket I.drift u q s i j) ∧
      (∀ k : Fin N ⊕ ((Fin N × Fin n × T) ⊕ (Fin N × Λ)),
        assembledDrift (I.withRates M2 I.η).drift u q s (.inr k) =
          assembledDrift I.drift u q s (.inr k))) ∧
    (∀ (s1 s2 : ℝ → MindState (Fin N) n T Λ) (u : ℝ → Fin N → ℝ) (q : Fin N → ℝ),
      (∀ j, q j ∈ ({0, 1} : Set ℝ)) → ContinuousWithinAt u (Ici 0) 0 →
      (∀ᶠ t in 𝓝[Ici 0] 0, 0 ≤ u t) → s2 0 = s1 0 →
      (∀ c, HasDerivWithinAt (fun t ↦ s1 t c) (assembledDrift I.drift (u 0) q (s1 0) c)
        (Ici 0) 0) →
      (∀ c, HasDerivWithinAt (fun t ↦ s2 t c)
        (assembledDrift (I.withRates M2 I.η).drift (u 0) q (s1 0) c) (Ici 0) 0) →
      (∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s1 t) j) →
      (∀ᶠ t in 𝓝[Ici 0] 0, ∀ j, 0 ≤ mindTrace (s2 t) j) →
      let ΔM := M2 (fun a b ↦ |assembledResidual I.drift (u 0) (s1 0) a b|) -
        currentGain I.drift (u 0) (s1 0)
      (∀ j, HasDerivWithinAt (fun t ↦ rawAlong I u q s2 t j - rawAlong I u q s1 t j)
        (ΔM * inputBracket I.drift (u 0) q (s1 0) j) (Ici 0) 0) ∧
      ((∀ z, 0 < z → I.transform.ψ z = z) → ∀ i, (∀ j, rawAlong I u q s1 0 j ≠ 0) →
        0 < rawAlong I u q s1 0 i →
        let K := gainK I.activity.σ (rawAlong I u q s1 0) (inputBracket I.drift (u 0) q (s1 0)) i
        let Z := targetArg I u q s1 0 i
        HasDerivWithinAt (fun t ↦ targetArg I u q s2 t i - targetArg I u q s1 t i) (ΔM * K)
          (Ici 0) 0 ∧
        (0 < Z → HasDerivWithinAt (fun t ↦ max (targetArg I u q s2 t i) 0 -
          max (targetArg I u q s1 t i) 0) (ΔM * K) (Ici 0) 0) ∧
        (Z < 0 → HasDerivWithinAt (fun t ↦ max (targetArg I u q s2 t i) 0 -
          max (targetArg I u q s1 t i) 0) 0 (Ici 0) 0) ∧
        (Z = 0 → ∀ ż, HasDerivWithinAt (fun t ↦ targetArg I u q s1 t i) ż (Ici 0) 0 →
          HasDerivWithinAt (fun t ↦ max (targetArg I u q s2 t i) 0 -
            max (targetArg I u q s1 t i) 0) (max (ż + ΔM * K) 0 - max ż 0) (Ici 0) 0))) ∧
    (let x : Fin 3 → ℝ := ![1/4, 0, 1/2]
      let e : Fin 3 → ℝ := ![2, 0, 3]
      let W : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a = 1 ∧ b = 0 then 4 else 0
      let R : Fin 3 → ℝ := fun j ↦ e j + ∑ l, W j l * x l
      let JI : Fin 3 → ℝ := fun j ↦ ∑ l, bracketAt (1/2) x x e W j l * x l
      R = ![2, 1, 3] ∧ R 1 / (1 + ∑ j, R j) - 1/10 = 3/70 ∧
        gainK 1 R JI 1 = -235/6272 ∧ R 1 / (1 + ∑ j, R j) - 1/5 = -2/35) ∧
    (let x : Fin 3 → ℝ := ![1/4, 1/10, 1/2]
      let e : Fin 3 → ℝ := ![2, 2, 3]
      let W : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
      let R : Fin 3 → ℝ := fun j ↦ e j + ∑ l, W j l * x l
      let JI : Fin 3 → ℝ := fun j ↦ ∑ l, bracketAt (1/2) x x e W j l * x l
      R = ![2, 2, 3] ∧ R 1 / (1 + ∑ j, R j) - 1/10 = 3/20 ∧ gainK 1 R JI 1 = 1419/512000) := by
  refine ⟨fun u q s ↦ gain_write_change I M2 u q s, fun s1 s2 u q hq hu hu0 hstart hd1 hd2 htr1
    htr2 ↦ ⟨gain_raw_input A M2 s1 s2 u q hq hu hu0 hstart hd1 hd2 htr1 htr2, fun hψ i hne hSi ↦
      ⟨gain_target_argument A M2 s1 s2 u q hq hu hu0 hstart hd1 hd2 htr1 htr2 hψ i hne hSi,
        gain_target A M2 s1 s2 u q hq hu hu0 hstart hd1 hd2 htr1 htr2 hψ i hne hSi⟩⟩,
    gain_example_negative, gain_example_positive⟩

/-- 12.29 clause 3 ((RC9.1), each value element); ORDER O21. Every part moving. Admission: an
admitted instance I (gain, value, attention and actions all moving), any input u, native mode q and
state s, any content i, value element b and horizon a. Supplied step: none; noise-free, so whatever
the mind's noise. Conclusion: the stored element's reference change is v̇_iba=c(r_i)η_b k_b(δ(a)),
with the complete surprise δ_b(a)=κ_b(u)+Σ_j(ċ_j−c_j/τ_a)v_jba (`assembledResidual`); at positive
presence it rises, holds or falls exactly as k_b(δ(a)) is positive, zero or negative, so with the
identity response exactly as δ_b(a) is: a positive delivery κ_b>0 can accompany a falling element
when the forecast term makes δ_b negative. Reversing every stored sign with the same delivered
vector (`negateValues`) turns the surprise into 2κ_b−δ_b, so a zero surprise with κ_b>0 becomes
2κ_b. -/
@[clause "12.29" 3]
theorem result_12_29_clause_3 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T) :
    let δ := assembledResidual I.drift u s a
    let v' := assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a))))
    v' = I.presence (mindTrace s i) * I.η b * I.response δ b ∧
    δ b = I.drift.reward u b +
      ∑ j, (assembledPresenceRate I.drift s j - I.presence (mindTrace s j) / I.τ a) *
        mindValue s j b a ∧
    (0 < I.presence (mindTrace s i) →
      (0 < v' ↔ 0 < I.response δ b) ∧ (v' = 0 ↔ I.response δ b = 0) ∧
      (v' < 0 ↔ I.response δ b < 0) ∧
      ((∀ z, I.response z = z) → ((0 < v' ↔ 0 < δ b) ∧ (v' < 0 ↔ δ b < 0)))) ∧
    assembledResidual I.drift u (negateValues s) a b = 2 * I.drift.reward u b - δ b ∧
    (δ b = 0 → 0 < I.drift.reward u b →
      assembledResidual I.drift u (negateValues s) a b = 2 * I.drift.reward u b) := by
  intro δ v'
  have hv : v' = I.presence (mindTrace s i) * I.η b * I.response δ b := rfl
  have hη := A.learning_positive b
  refine ⟨hv, rfl, fun hc ↦ ?_, residual_negateValues I.drift u s a b, fun h0 _ ↦ ?_⟩
  · have hcη : 0 < I.presence (mindTrace s i) * I.η b := mul_pos hc hη
    have h1 : (0 < v' ↔ 0 < I.response δ b) := by rw [hv]; exact mul_pos_iff_of_pos_left hcη
    have h2 : (v' = 0 ↔ I.response δ b = 0) := by
      rw [hv]; exact ⟨fun h ↦ (mul_eq_zero.1 h).resolve_left hcη.ne', fun h ↦ by rw [h, mul_zero]⟩
    have h3 : (v' < 0 ↔ I.response δ b < 0) := by
      rw [hv]
      exact ⟨fun h ↦ lt_of_not_ge fun hc' ↦ (not_lt.2 (mul_nonneg hcη.le hc')) h,
        fun h ↦ mul_neg_of_pos_of_neg hcη h⟩
    refine ⟨h1, h2, h3, fun hk ↦ ?_⟩
    rw [hk] at h1 h3
    exact ⟨h1, h3⟩
  · rw [residual_negateValues]
    change 2 * _ - δ b = _
    rw [h0, sub_zero]

/-- 12.29 clause 4 ((RC9.3), attention); ORDER O21. Every part moving. Admission: an admitted
instance I, any input u, mode q and state s, a content j with nonnegative input u_j that the native
pulse now reaches (q_j=0 before, q'=q with q'_j=1 after), at the same state and input. Supplied
step: none; noise-free. Conclusion: the pulse raises j's drive by Δe_j=D(u_j,1,v_j)−D(u_j,0,v_j)>0
and its transformed input by Δψ_j ≥ 0, leaves every other transformed input, and raises the complete
pool 𝒫 by Δψ_j; j's share rises by (𝒫−ψ_j)Δψ_j/(𝒫(𝒫+Δψ_j)) and every other share falls by
ψ_iΔψ_j/(𝒫(𝒫+Δψ_j)), so after rectification j's target does not fall and no other target rises; the
attended receiver's incoming writes change by exactly M(|δ|)(1−β)c(r_h)Δe_j, the surprise and gain
being unchanged, and every other row's writes are unchanged. -/
@[clause "12.29" 4]
theorem result_12_29_clause_4 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (j : Fin N) (hu : 0 ≤ u j) (hq : q j = 0) :
    let q' := Function.update q j 1
    let J0 := assembledInputs I.drift u q s
    let J1 := assembledInputs I.drift u q' s
    let P := pool I.activity.σ J0
    let Δψ := J1 j - J0 j
    let Δe := I.drive (u j) 1 (mindValue s j) - I.drive (u j) 0 (mindValue s j)
    0 < Δe ∧ 0 ≤ Δψ ∧ (∀ k, k ≠ j → J1 k = J0 k) ∧ pool I.activity.σ J1 = P + Δψ ∧
    J1 j / pool I.activity.σ J1 - J0 j / P = (P - J0 j) * Δψ / (P * (P + Δψ)) ∧
    (∀ i, i ≠ j → J1 i / pool I.activity.σ J1 - J0 i / P = -(J0 i * Δψ) / (P * (P + Δψ))) ∧
    normalizedTarget I.activity.σ I.activity.g J0 j ≤
      normalizedTarget I.activity.σ I.activity.g J1 j ∧
    (∀ i, i ≠ j → normalizedTarget I.activity.σ I.activity.g J1 i ≤
      normalizedTarget I.activity.σ I.activity.g J0 i) ∧
    (∀ h, assembledDrift I.drift u q' s (.inl (j, h)) -
        assembledDrift I.drift u q s (.inl (j, h)) =
      currentGain I.drift u s * (1 - I.β) * I.presence (mindTrace s h) * Δe) ∧
    (∀ i h, i ≠ j → assembledDrift I.drift u q' s (.inl (i, h)) =
      assembledDrift I.drift u q s (.inl (i, h))) :=
  attention_pulse_change A u q s j hu hq

/-- 12.29 clause 5 (actions; (RC9.4)); ORDER O21. Every part moving. Admission-and-adapter:
experiment E for any case of noise 𝒩 meeting the interface (the run's noise its own driver), its
constructed run on every realization z (`globalData`, whose relations and values the complete run's
equations bind). Supplied step: none. Conclusion: every relation W_ij and every stored value element
v_iba of the run is continuous at every time t, so at every native action time
W(t+)−W(t−)=0 and v(t+)−v(t−)=0: an act makes no structural or value increment, only the received
input it changes. And in reference drift, at any input u, mode q and state s, the link from cue c
into content i strengthens, holds or weakens exactly as βx_i(c(r_c)−W_ic)+(1−β)c(r_c)e_i exceeds,
equals or falls below (1−β)c(r_c)Σ_ℓW_iℓx_ℓ (RC9.4), with e_i=D(u_i,q_i,v_i); an unsensed,
unattended receiver (u_i=q_i=0) has e_i=0, and attention returning to it adds (1−β)c(r_c)e_i. -/
@[clause "12.29" 5]
theorem result_12_29_clause_5 {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (E : NoiseExperiment Ω N n T Λ J 𝒩) :
    (∀ z t (i j : Fin N),
      ContinuousAt (fun r ↦ (E.data.toPhysicalNoiseData.globalData z).W r i j) t) ∧
    (∀ z t (i : Fin N) b a,
      ContinuousAt (fun r ↦ (E.data.toPhysicalNoiseData.globalData z).v r i b a) t) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i c : Fin N),
      let lhs := E.mind.β * mindActivity s i *
          (E.mind.presence (mindTrace s c) - mindRelation s i c) +
        (1 - E.mind.β) * E.mind.presence (mindTrace s c) *
          E.mind.drive (u i) (q i) (mindValue s i)
      let rhs := (1 - E.mind.β) * E.mind.presence (mindTrace s c) *
        ∑ l, mindRelation s i l * mindActivity s l
      (0 < assembledDrift E.mind.drift u q s (.inl (i, c)) ↔ rhs < lhs) ∧
      (assembledDrift E.mind.drift u q s (.inl (i, c)) = 0 ↔ lhs = rhs) ∧
      (assembledDrift E.mind.drift u q s (.inl (i, c)) < 0 ↔ lhs < rhs)) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N), u i = 0 → q i = 0 →
      E.mind.drive (u i) (q i) (mindValue s i) = 0) := by
  refine ⟨fun z t i j ↦ ?_, fun z t i b a ↦ ?_, fun u q s i c ↦
    retrieval_write_sign E.admission u q s i c, fun u q s i hu hq ↦ ?_⟩
  · exact ((continuous_apply (Sum.inl (i, j) : CoordinateIndex (Fin N) n T Λ)).comp
      (E.data.toPhysicalNoiseData.globalData z).state.continuous).continuousAt
  · exact ((continuous_apply (Sum.inr (Sum.inr (Sum.inl (i, b, a))) :
      CoordinateIndex (Fin N) n T Λ)).comp
      (E.data.toPhysicalNoiseData.globalData z).state.continuous).continuousAt
  · rw [hu, hq]; exact E.admission.drive_zero _

/-- 12.29 clause 6; ORDER O21. Every part moving. Admission: an admitted instance I, any gain
function M positive at every nonnegative surprise and any positive value rates η (the instance
with them, `withRates`). Supplied step: none; noise-free. Conclusion: the changed instance has the
same native reads and pauses, so the same native race decisions at a state, and at every input u,
mode q and state s its complete drift of I–III and D4 vanishes exactly when the original's does:
positive changes of the gain function or of the value rates leave the compatible point equilibria
unchanged (their approach, selection and noisy behavior may change). -/
@[clause "12.29" 6]
theorem result_12_29_clause_6 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (M : (T → Fin n → ℝ) → ℝ) (η : Fin n → ℝ) (hM : ∀ z, 0 ≤ z → 0 < M z)
    (hη : ∀ b, 0 < η b) :
    (I.withRates M η).reads = I.reads ∧ (I.withRates M η).pause = I.pause ∧
    ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ),
      assembledDrift (I.withRates M η).drift u q s = 0 ↔ assembledDrift I.drift u q s = 0 :=
  ⟨rfl, rfl, drift_zero_withRates_iff A M η hM hη⟩

/-- 12.29 clause 7 ((RC9.5)); ORDER O21. Every part moving. Admission: an admitted instance I
(positive gain and value rates, 0<β<1), any input u, mode q and physical state s. Supplied step:
none; noise-free. Conclusion: s is a constant reference state of the complete drift of I–III and D4
exactly when x_i equals its target 𝒯_i(s,u,q), every trace r_i(λ)=x_i, every structural bracket
𝒥_ij=(1−β)c_jℰ_i+βx_i(c_j−W_ij) vanishes, and c(r_i)k_b(κ(u)−Π(τ)/τ)=0 for every content, element
and horizon; then an active receiver (x_i>0) balances both writers exactly at the one row
W_ij=[(1−β)e_i+βx_i]/[βx_i+(1−β)𝓛]·c_j, 𝓛=Σ_jc_jx_j, and an inactive receiver exactly when every
presence is zero (row free) or its prediction Σ_ℓW_iℓx_ℓ equals its drive e_i. -/
@[clause "12.29" 7]
theorem result_12_29_clause_7 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    (assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, structuralBracket I.drift u q s i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
        ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0)) ∧
    (∀ i, 0 < mindActivity s i → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
      ∀ j, mindRelation s i j = ((1 - I.β) * I.drive (u i) (q i) (mindValue s i) +
        I.β * mindActivity s i) / (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s) *
          I.presence (mindTrace s j))) ∧
    (∀ i, mindActivity s i = 0 → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
      (∀ j, I.presence (mindTrace s j) = 0) ∨
        ∑ l, mindRelation s i l * mindActivity s l = I.drive (u i) (q i) (mindValue s i))) := by
  have hL : 0 ≤ presenceLoad I.drift s :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (A.presence_nonnegative _ (fun l ↦ hs.2 j l)) (hs.1 j)
  exact ⟨drift_zero_iff A u q s, fun i hx ↦ active_row_balance I.drift u q s i A.binding_positive
    A.binding_lt_one hx hL, fun i hx ↦ inactive_row_balance I.drift u q s i A.binding_lt_one hx⟩

omit [Fintype T] [Fintype J] in
/-- 12.29 clause 10 (paragraph 6; (RC9.11), (RC9.12)); ORDER O21. Every part moving. Admission: an
instance I (its activity rate ν>0). Supplied step: none; noise-free. Conclusion, RC8's reads under
active coupling. The constant-target read: on [0,H] RC8's probe profile x*e^{−νw}+𝒯*(1−e^{−νw})
solves I's equation with the complete target 𝒯 (read along the coupled continuation, integrable)
exactly when 𝒯=𝒯* almost everywhere on (0,H). The clock: a receiver row parallel to its presence
column, W_i=z𝒞, keeps II's drift parallel with ż=M{(1−β)e_i+βx_i−[βx_i+(1−β)𝓛]z} while activities,
values, drive and gain move; with a constant asymptote z∞ and any integrable rate κ the row is
z(t)=z∞+(z(0)−z∞)e^{−𝒬(t)}, 𝒬=∫κ (RC9.11), and a row that is also the exponential with rate Ω forces
κ=Ω almost everywhere. Trace retention: a trace solving D4 along activity x is
r(d)=r(0)e^{−λd}+λ∫_0^de^{−λ(d−w)}x(w)dw (RC9.12), and a positive linear read keeps its unforced
exponential sum exactly when x=0 almost everywhere on (0,d). The spectral curves with a known common
clock Γ_clock ≥ 0 in place of the delay: Gamma π₀+π₁(1+Γ_clock/a)^{−k}, Lévy π₀+π₁e^{−c√Γ_clock},
Gamma–Lévy π₀+π₁(1+√Γ_clock/a)^{−k}; these are the printed powers of delay only when Γ_clock is the
delay. -/
@[clause "12.29" 10]
theorem result_12_29_clause_10 (I : EquationInstance N n T Λ J) :
    (∀ (T0 x0 H : ℝ) (Tg : ℝ → ℝ), 0 ≤ H → IntervalIntegrable Tg volume 0 H →
      ((∀ t ∈ Icc 0 H, referenceActivity I.activity.ν T0 x0 t =
        x0 + ∫ w in (0:ℝ)..t, I.activity.ν * (Tg w - referenceActivity I.activity.ν T0 x0 w)) ↔
      ∀ᵐ w, w ∈ Ioo 0 H → Tg w = T0)) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (z : ℝ),
      (∀ l, mindRelation s i l = z * I.presence (mindTrace s l)) → ∀ j,
      assembledDrift I.drift u q s (.inl (i, j)) = I.presence (mindTrace s j) *
        (currentGain I.drift u s * ((1 - I.β) * I.drive (u i) (q i) (mindValue s i) +
          I.β * mindActivity s i - (I.β * mindActivity s i +
            (1 - I.β) * presenceLoad I.drift s) * z))) ∧
    (∀ (t zinf : ℝ) (κ zf : ℝ → ℝ), 0 ≤ t → IntervalIntegrable κ volume 0 t →
      ContinuousOn zf (Icc 0 t) →
      (∀ s ∈ Icc 0 t, zf s = zf 0 + ∫ w in (0:ℝ)..s, κ w * (zinf - zf w)) →
      zf t = zinf + (zf 0 - zinf) * Real.exp (-∫ w in (0:ℝ)..t, κ w)) ∧
    (∀ (H Ω z0 zinf : ℝ) (κ : ℝ → ℝ), 0 ≤ H → z0 ≠ zinf → IntervalIntegrable κ volume 0 H →
      (∀ t ∈ Icc 0 H, zinf + (z0 - zinf) * Real.exp (-∫ w in (0:ℝ)..t, κ w) =
        zinf + (z0 - zinf) * Real.exp (-Ω * t)) →
      ∀ᵐ w, w ∈ Ioo 0 H → κ w = Ω) ∧
    (∀ (d lam : ℝ) (x r : ℝ → ℝ), 0 ≤ d → IntervalIntegrable x volume 0 d →
      ContinuousOn r (Icc 0 d) →
      (∀ s ∈ Icc 0 d, r s = r 0 + ∫ w in (0:ℝ)..s, lam * (x w - r w)) →
      r d = r 0 * Real.exp (-lam * d) + lam * ∫ w in (0:ℝ)..d, Real.exp (-lam * (d - w)) * x w) ∧
    (∀ (d : ℝ) (rate γ r0 : Λ → ℝ) (x : ℝ → ℝ) (l0 : Λ), 0 ≤ d →
      IntervalIntegrable x volume 0 d → (∀ w, 0 ≤ x w) → (∀ l, 0 < rate l) → (∀ l, 0 ≤ γ l) →
      0 < γ l0 →
      ((∑ l, γ l * (r0 l * Real.exp (-rate l * d) +
          rate l * ∫ w in (0:ℝ)..d, Real.exp (-rate l * (d - w)) * x w) =
        ∑ l, γ l * (r0 l * Real.exp (-rate l * d))) ↔ ∀ᵐ w, w ∈ Ioc 0 d → x w = 0)) ∧
    (∀ (k a c π0 π1 Γc : ℝ), 0 < k → 0 < a → 0 < c → 0 ≤ Γc →
      ∫ z in Ioi (0:ℝ), (π0 + π1 * Real.exp (-(z * Γc))) * gammaDensity k a z =
        π0 + π1 * (1 + Γc / a) ^ (-k) ∧
      ∫ z in Ioi (0:ℝ), (π0 + π1 * Real.exp (-(z * Γc))) * levyDensity c z =
        π0 + π1 * Real.exp (-(c * √Γc)) ∧
      ∫ c' in Ioi (0:ℝ), gammaDensity k a c' *
          ∫ z in Ioi (0:ℝ), (π0 + π1 * Real.exp (-(z * Γc))) * levyDensity c' z =
        π0 + π1 * (1 + √Γc / a) ^ (-k)) := by
  have hpow : ∀ (k a x : ℝ), 0 < a → 0 ≤ x → (a / (a + x)) ^ k = (1 + x / a) ^ (-k) := by
    intro k a x ha hx
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  refine ⟨fun T0 x0 H Tg hH hT ↦ held_target_read_iff I.activity.ν_pos.ne' hH Tg hT,
    fun u q s i z hpar j ↦ parallel_row_drift I.drift u q s i z hpar j,
    fun t zinf κ zf ht hκ hz heq ↦ clock_solution ht κ zf hκ hz heq,
    fun H Ω z0 zinf κ hH hz0 hκ h ↦ clock_forced hH hz0 κ hκ h,
    fun d lam x r hd hx hr heq ↦ trace_retention hd x r hx hr heq,
    fun d rate γ r0 x l0 hd hx hx0 hrate hγ hl0 ↦
      retention_unforced_iff hd rate γ r0 x hx hx0 hrate hγ hl0,
    fun k a c π0 π1 Γc hk ha hc hΓ ↦ ⟨?_, (levy_cohort hc hΓ).2, ?_⟩⟩
  · rw [(gamma_cohort hk ha hΓ).2, hpow k a Γc ha hΓ]
  · rw [roothyp_cohort hk ha hΓ, hpow k a _ ha (Real.sqrt_nonneg _)]


/-! ### 12.30 -/

/-- 12.30 clause 1 ((RC10.1), the states an act or focus leaves); ORDER O27. Every part moving.
Admission-and-adapter: experiment on the mind's own noise and its run on the mind's own driver on
every draw. Own conditions: a draw z and a coordinate c of x, W, v or r. Supplied step: none.
Conclusion: on the actual run every coordinate of the state is continuous in time, so neither an act
nor a focus writes an instantaneous jump in x, W, v, r; their changed inputs and pulses change only
the subsequent drifts. -/
@[clause "12.30" 1]
theorem result_12_30_clause_1 (E : StateExperiment Ω N n T Λ J) (z : Ω)
    (c : CoordinateIndex (Fin N) n T Λ) :
    Continuous fun t ↦ (E.own.data.toPhysicalNoiseData.globalData z).state t c :=
  (continuous_apply c).comp (E.own.data.toPhysicalNoiseData.globalData z).state.continuous

omit [Fintype T] [Fintype J] in
/-- 12.30 clause 2 ((RC10.2)–(RC10.3)); ORDER O27. Every part moving. Admission-free: any instance
I. Own conditions as displayed. Supplied step: none. Conclusion (RC10.2): every relation drift is
M(|δ|)𝒥_ij, 𝒥_ij=(1−β)c_j(e_i−Σ_lW_ilx_l)+βx_i(c_j−W_ij) (so a gain change at matched state changes
it by ΔM·𝒥, with the bracket's sign), every value drift is c_iη_bk_b(δ(τ)) with
δ_b(τ)=κ_b+Σ_j(ċ_j−c_j/τ)v_jb(τ); attention to j at a matched state adds M(1−β)c_hΔe_j to its
incoming row jh (δ has not jumped). (RC10.3) The pre-rectification share difference between two
complete states has numerator G₁ΔS−S₁ΔG over (S₁+G₁)(S₂+G₂), and two activity paths solving I differ
by Δx(t)=e^{−νt}Δx(0)+ν∫_0^te^{−ν(t−w)}Δ𝒯(w)dw: exact conditional directions, not an explicit
solution of unknown paths. -/
@[clause "12.30" 2]
theorem result_12_30_clause_2 (I : EquationInstance N n T Λ J) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N),
      assembledDrift I.drift u q s (.inl (i, j)) =
        currentGain I.drift u s * structuralBracket I.drift u q s i j) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T),
      assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) =
        I.presence (mindTrace s i) * I.η b * I.response (assembledResidual I.drift u s a) b ∧
      assembledResidual I.drift u s a b = I.drift.reward u b +
        ∑ j, (assembledPresenceRate I.drift s j - I.presence (mindTrace s j) / I.τ a) *
          mindValue s j b a) ∧
    (∀ (u q q' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (j h : Fin N),
      assembledDrift I.drift u q' s (.inl (j, h)) - assembledDrift I.drift u q s (.inl (j, h)) =
        currentGain I.drift u s * (1 - I.β) * I.presence (mindTrace s h) *
          (I.drive (u j) (q' j) (mindValue s j) - I.drive (u j) (q j) (mindValue s j))) ∧
    (∀ {S1 S2 G1 G2 : ℝ}, S1 + G1 ≠ 0 → S2 + G2 ≠ 0 →
      S2 / (S2 + G2) - S1 / (S1 + G1) =
        (G1 * (S2 - S1) - S1 * (G2 - G1)) / ((S1 + G1) * (S2 + G2))) ∧
    (∀ {ν d : ℝ}, 0 ≤ d → ∀ (x1 x2 T1 T2 : ℝ → ℝ), IntervalIntegrable T1 volume 0 d →
      IntervalIntegrable T2 volume 0 d → ContinuousOn x1 (Icc 0 d) → ContinuousOn x2 (Icc 0 d) →
      (∀ s ∈ Icc 0 d, x1 s = x1 0 + ∫ w in (0:ℝ)..s, ν * (T1 w - x1 w)) →
      (∀ s ∈ Icc 0 d, x2 s = x2 0 + ∫ w in (0:ℝ)..s, ν * (T2 w - x2 w)) →
      x2 d - x1 d = Real.exp (-ν * d) * (x2 0 - x1 0) +
        ν * ∫ w in (0:ℝ)..d, Real.exp (-ν * (d - w)) * (T2 w - T1 w)) :=
  ⟨fun u q s i j ↦ relation_drift_eq I.drift u q s i j,
    fun u q s i b a ↦ ⟨valueDrift_eq I.drift u q s i b a, rfl⟩,
    fun u q q' s j h ↦ by
      rw [relation_drift_eq, relation_drift_eq]
      simp only [structuralBracket, instance_drift_fields I]; ring,
    fun h1 h2 ↦ pool_share_difference h1 h2,
    fun hd x1 x2 T1 T2 hT1 hT2 hx1 hx2 he1 he2 ↦
      activity_difference hd x1 x2 T1 T2 hT1 hT2 hx1 hx2 he1 he2⟩

/-- 12.30 clause 5 ((RC10.5)–(RC10.6)); ORDER O27. Every part moving on the auxiliary no-new-act
continuation (its computed score the full mind's). Admission-free: reals and Lebesgue measure. Own
conditions: a score Ō nondecreasing on the eligible interval [d_a,H], d_a ≤ H; a fixed uniform
threshold cohort on [ω_lo,ω_hi]. Supplied step: none. Conclusion (RC10.5): the score qualifies
somewhere in [d_a,H] exactly when ω ≤ Ō(H) (with one output, or i dominating, that is the first act
by H and its winner i); (RC10.6) the cohort's reference probability is
[(Ō(H)−ω_lo)/(ω_hi−ω_lo)]_{[0,1]}: the uniform mass of the thresholds at most Ō(H). -/
@[clause "12.30" 5]
theorem result_12_30_clause_5 :
    (∀ {d H ω : ℝ}, d ≤ H → ∀ O : ℝ → ℝ, MonotoneOn O (Icc d H) →
      ((∃ t ∈ Icc d H, ω ≤ O t) ↔ ω ≤ O H)) ∧
    (∀ {lo hi c : ℝ}, lo < hi →
      volume.real (Icc lo hi ∩ Iic c) / (hi - lo) = max 0 (min 1 ((c - lo) / (hi - lo)))) :=
  ⟨fun hdH O hO ↦ monotone_first_qualification hdH O hO, fun h ↦ uniform_cohort h⟩

omit [Fintype J] in
/-- 12.30 clause 7 ((RC10.8)); ORDER O27, restated O29 with the score derivative and the complete
ΔȮ identity. Every part moving; two reference states s, s' at a common mode q and input u,
differing only in the stored outcome array v_o (`hs`). Admission-free: any instance I. Own
conditions as displayed: for the score, a read O of (x_i,v_i) differentiable, with derivative D, at
the common output coordinates of a content i ≠ o, and two continuations p, p' from s, s' whose
one-sided derivative at 0 (before another mode change) is the complete drift of I–III and D4 at
(u,q). Supplied step: none. Conclusion (RC10.8): the surprise changes by Δδ_b(τ)=Γ^δ_o(τ)Δv_ob(τ),
Γ^δ_o=ċ_o−c_o/τ (presence and its rate read x, r, which are matched); every other content keeps its
activity and value and its value drift changes by exactly c_iη_b[k_b(δ+Γ^δ_oΔv_o)−k_b(δ)]. The score
O_i=O(x_i,v_i) along the two continuations has ΔO_i(0)=0 and right derivatives at 0+
Ȯ_i=O_xẋ_i+Σ_{b,τ}O_{v_bτ}v̇_ibτ, the derivative D applied to i's complete activity and value
drifts (the chain rule for O, I and III); and, for every linear D, the complete identity
ΔȮ_i(0+)=νO_{x,i}Δ𝒯_i+c_iΣ_{b,τ}O_{v_bτ,i}η_b{k_b(δ(τ)+Γ^δ_o(τ)Δv_o(τ))−k_b(δ(τ))}, Δ𝒯_i the
complete target change at the matched states, O_{x,i}=D(1,0) and O_{v_bτ,i}=D(0,e_bτ); so its
right side being nonzero is necessary and sufficient for this matched intervention to change the
immediate score drift, and for two outputs i, j ≠ o the difference of their right sides is the
change of their immediate gap drift. Only e_o changes the pool directly: a share changes by
−S_iΔS_o/[𝒫(𝒫+ΔS_o)]; the target's dependence on outcome activity is the quotient rule
(𝒫ψ'W_io−S_iΣ_jψ'W_jo)/𝒫². The example: x_o=2/5, r_o=1/10 give Γ^δ_o=1/5 and, with c_i=1/10,
Δv=1/10 and O=x+2v_1−v_2, ΔȮ_i=1/250>0. -/
@[clause "12.30" 7]
theorem result_12_30_clause_7 (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s s' : MindState (Fin N) n T Λ) (o : Fin N)
    (hs : ∀ c, (∀ b a, c ≠ .inr (.inr (.inl (o, b, a)))) → s' c = s c) :
    let dO := fun (i : Fin N) (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ) (r : MindState (Fin N) n T Λ) ↦
      D (assembledDrift I.drift u q r (.inr (.inl i)),
        fun b a ↦ assembledDrift I.drift u q r (.inr (.inr (.inl (i, b, a)))))
    let vote := fun (i : Fin N) (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ) ↦
      I.activity.ν * D (1, 0) *
          (normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s') i -
            normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i) +
        I.presence (mindTrace s i) * ∑ b, ∑ a,
          D (0, fun b' a' ↦ if b' = b ∧ a' = a then 1 else 0) * I.η b *
            (I.response (fun b'' ↦ assembledResidual I.drift u s a b'' +
              (assembledPresenceRate I.drift s o - I.presence (mindTrace s o) / I.τ a) *
                (mindValue s' o b'' a - mindValue s o b'' a)) b -
              I.response (assembledResidual I.drift u s a) b)
    (∀ (a : T) (b : Fin n), assembledResidual I.drift u s' a b - assembledResidual I.drift u s a b =
      (assembledPresenceRate I.drift s o - I.presence (mindTrace s o) / I.τ a) *
        (mindValue s' o b a - mindValue s o b a)) ∧
    (∀ i, i ≠ o → ∀ (b : Fin n) (a : T), mindActivity s' i = mindActivity s i ∧
      mindValue s' i b a = mindValue s i b a ∧
      assembledDrift I.drift u q s' (.inr (.inr (.inl (i, b, a)))) -
          assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) =
        I.presence (mindTrace s i) * I.η b * (I.response (assembledResidual I.drift u s' a) b -
          I.response (assembledResidual I.drift u s a) b)) ∧
    (∀ i, i ≠ o → ∀ (O : ℝ × (Fin n → T → ℝ) → ℝ) (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ),
      HasFDerivAt O D (mindActivity s i, fun b a ↦ mindValue s i b a) →
      ∀ (p p' : ℝ → MindState (Fin N) n T Λ), p 0 = s → p' 0 = s' →
      HasDerivWithinAt p (assembledDrift I.drift u q s) (Ici 0) 0 →
      HasDerivWithinAt p' (assembledDrift I.drift u q s') (Ici 0) 0 →
      O (mindActivity (p' 0) i, fun b a ↦ mindValue (p' 0) i b a) -
          O (mindActivity (p 0) i, fun b a ↦ mindValue (p 0) i b a) = 0 ∧
      HasDerivWithinAt (fun t ↦ O (mindActivity (p t) i, fun b a ↦ mindValue (p t) i b a))
        (dO i D s) (Ici 0) 0 ∧
      HasDerivWithinAt (fun t ↦ O (mindActivity (p' t) i, fun b a ↦ mindValue (p' t) i b a))
        (dO i D s') (Ici 0) 0) ∧
    (∀ i, i ≠ o → ∀ D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ,
      dO i D s' - dO i D s = vote i D ∧ (dO i D s' - dO i D s ≠ 0 ↔ vote i D ≠ 0)) ∧
    (∀ i j, i ≠ o → j ≠ o → ∀ Di Dj : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ,
      (dO i Di s' - dO j Dj s') - (dO i Di s - dO j Dj s) = vote i Di - vote j Dj) ∧
    (∀ ψi P dS : ℝ, P ≠ 0 → P + dS ≠ 0 → ψi / (P + dS) - ψi / P = -(ψi * dS) / (P * (P + dS))) ∧
    (∀ {f P : ℝ → ℝ} {f' P' p : ℝ}, HasDerivAt f f' p → HasDerivAt P P' p → P p ≠ 0 →
      HasDerivAt (fun p ↦ f p / P p) ((f' * P p - f p * P') / P p ^ 2) p) ∧
    ((2:ℝ) / 5 - 1 / 10 - 1 / 10 / 1 = 1 / 5 ∧
      (2:ℝ) * (1 / 10) * (1 / 5) * (1 / 10) = 1 / 250) := by
  intro dO vote
  have htr : ∀ j, mindTrace s' j = mindTrace s j := fun j ↦ funext fun l ↦
    hs _ fun _ _ h ↦ by simp at h
  have hact : ∀ j, mindActivity s' j = mindActivity s j := fun j ↦ hs _ fun _ _ h ↦ by simp at h
  have hval : ∀ j, j ≠ o → ∀ b a, mindValue s' j b a = mindValue s j b a := fun j hj b a ↦
    hs _ fun b' a' h ↦ hj (by
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1)
  have hrate : ∀ j, assembledPresenceRate I.drift s' j = assembledPresenceRate I.drift s j := by
    intro j; simp only [assembledPresenceRate, htr, hact]
  have hres : ∀ a b, assembledResidual I.drift u s' a b - assembledResidual I.drift u s a b =
      (assembledPresenceRate I.drift s o - I.presence (mindTrace s o) / I.τ a) *
        (mindValue s' o b a - mindValue s o b a) := by
    intro a b
    change (I.drift.reward u b + ∑ j, (assembledPresenceRate I.drift s' j -
        I.presence (mindTrace s' j) / I.τ a) * mindValue s' j b a) -
      (I.drift.reward u b + ∑ j, (assembledPresenceRate I.drift s j -
        I.presence (mindTrace s j) / I.τ a) * mindValue s j b a) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
    have : ∑ j ∈ Finset.univ.erase o, (assembledPresenceRate I.drift s' j -
        I.presence (mindTrace s' j) / I.τ a) * mindValue s' j b a =
        ∑ j ∈ Finset.univ.erase o, (assembledPresenceRate I.drift s j -
          I.presence (mindTrace s j) / I.τ a) * mindValue s j b a :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hrate, htr, hval j (Finset.ne_of_mem_erase hj)]
    rw [this, hrate, htr]; ring
  -- the complete ΔdO identity, for every linear D
  have hid : ∀ i, i ≠ o → ∀ D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ, dO i D s' - dO i D s = vote i D := by
    intro i hi D
    have hres' : ∀ a, assembledResidual I.drift u s' a = fun b'' ↦
        assembledResidual I.drift u s a b'' +
          (assembledPresenceRate I.drift s o - I.presence (mindTrace s o) / I.τ a) *
            (mindValue s' o b'' a - mindValue s o b'' a) := fun a ↦ funext fun b'' ↦ by
      linarith [hres a b'']
    have hpair : ((assembledDrift I.drift u q s' (.inr (.inl i)),
        fun b a ↦ assembledDrift I.drift u q s' (.inr (.inr (.inl (i, b, a))))) :
          ℝ × (Fin n → T → ℝ)) -
        (assembledDrift I.drift u q s (.inr (.inl i)),
          fun b a ↦ assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a))))) =
        (I.activity.ν *
          (normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s') i -
            normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i),
          fun b a ↦ I.presence (mindTrace s i) * I.η b *
            (I.response (fun b'' ↦ assembledResidual I.drift u s a b'' +
              (assembledPresenceRate I.drift s o - I.presence (mindTrace s o) / I.τ a) *
                (mindValue s' o b'' a - mindValue s o b'' a)) b -
              I.response (assembledResidual I.drift u s a) b)) := by
      refine Prod.ext ?_ ?_
      · change I.activity.ν * (normalizedTarget I.activity.σ I.activity.g
            (assembledInputs I.drift u q s') i - mindActivity s' i) -
          I.activity.ν * (normalizedTarget I.activity.σ I.activity.g
            (assembledInputs I.drift u q s) i - mindActivity s i) = _
        rw [hact]; ring
      · funext b a
        change assembledDrift I.drift u q s' (.inr (.inr (.inl (i, b, a)))) -
          assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) = _
        rw [valueDrift_eq, valueDrift_eq, hres' a]
        simp only [instance_drift_fields I, htr]
        ring
    change D _ - D _ = _
    rw [← map_sub, hpair, clm_pair_expand]
    simp only [vote]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
  refine ⟨hres, fun i hi b a ↦ ⟨hact i, hval i hi b a, ?_⟩, fun i hi O D hO p p' hp0 hp0' hp hp' ↦
    ?_, fun i hi D ↦ ⟨hid i hi D, by rw [hid i hi D]⟩, fun i j hi hj Di Dj ↦ by
      rw [← hid i hi Di, ← hid j hj Dj]; ring, fun ψi P dS hP hPd ↦ by field_simp; ring,
    fun hf hP hP0 ↦ hf.div hP hP0, by norm_num⟩
  · rw [valueDrift_eq, valueDrift_eq]
    simp only [instance_drift_fields I, htr]
    ring
  · have hc : outputCoords i s' = outputCoords i s := by
      rw [outputCoords_apply, outputCoords_apply, hact i]
      congr 1
      exact funext fun b ↦ funext fun a ↦ hval i hi b a
    have hO' : HasFDerivAt O D (outputCoords i s') := by rw [hc]; exact hO
    have hL := fun (r : ℝ → MindState (Fin N) n T Λ) (r' : MindState (Fin N) n T Λ)
        (hr : HasDerivWithinAt r r' (Ici 0) 0) ↦
      (outputCoords (n := n) (T := T) (Λ := Λ) i).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hr
    refine ⟨by rw [hp0, hp0', hact i]; simp only [hval i hi, sub_self], ?_, ?_⟩
    · have hO2 : HasFDerivAt O D ((outputCoords i ∘ p) 0) := by
        rw [Function.comp_apply, hp0]; exact hO
      exact hO2.comp_hasDerivWithinAt (0 : ℝ) (hL p _ hp)
    · have hO2 : HasFDerivAt O D ((outputCoords i ∘ p') 0) := by
        rw [Function.comp_apply, hp0']; exact hO'
      exact hO2.comp_hasDerivWithinAt (0 : ℝ) (hL p' _ hp')

/-- 12.30 clause 8 ((RC10.9)); ORDER O27. Every part moving on both complete reference continuations
(activity by I against its own complete target, each value element and horizon by III with its own
complete credit g=c_iη_bk_b(δ(τ))). Admission-free: reals. Own conditions: the two continuations'
activity and value paths on [0,t], an affine read O_i=x_i+Σγ^O_{bτ}v_ib(τ). Supplied step: none.
Conclusion (RC10.9): ΔO_i(t)=e^{−νt}Δx_i(0)+ν∫_0^te^{−ν(t−w)}Δ𝒯_i(w)dw
+Σγ^OΔv_ib(0,τ)+Σγ^O∫_0^tΔ[c_iη_bk_b(δ(τ))](w)dw: the exact accounting identity whose sign, against
O_i(t)−ω and the rival gaps, decides whether i remains the choice. -/
@[clause "12.30" 8]
theorem result_12_30_clause_8 {ι : Type*} [Fintype ι] {ν t : ℝ} (ht : 0 ≤ t)
    (x1 x2 T1 T2 : ℝ → ℝ) (v1 v2 g1 g2 : ι → ℝ → ℝ) (γ : ι → ℝ)
    (hT1 : IntervalIntegrable T1 volume 0 t) (hT2 : IntervalIntegrable T2 volume 0 t)
    (hx1 : ContinuousOn x1 (Icc 0 t)) (hx2 : ContinuousOn x2 (Icc 0 t))
    (he1 : ∀ s ∈ Icc 0 t, x1 s = x1 0 + ∫ w in (0:ℝ)..s, ν * (T1 w - x1 w))
    (he2 : ∀ s ∈ Icc 0 t, x2 s = x2 0 + ∫ w in (0:ℝ)..s, ν * (T2 w - x2 w))
    (hg1 : ∀ k, IntervalIntegrable (g1 k) volume 0 t)
    (hg2 : ∀ k, IntervalIntegrable (g2 k) volume 0 t)
    (hv1 : ∀ k, v1 k t = v1 k 0 + ∫ w in (0:ℝ)..t, g1 k w)
    (hv2 : ∀ k, v2 k t = v2 k 0 + ∫ w in (0:ℝ)..t, g2 k w) :
    (x2 t + ∑ k, γ k * v2 k t) - (x1 t + ∑ k, γ k * v1 k t) =
      Real.exp (-ν * t) * (x2 0 - x1 0) +
        ν * (∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * (T2 w - T1 w)) +
        ∑ k, γ k * (v2 k 0 - v1 k 0) + ∑ k, γ k * ∫ w in (0:ℝ)..t, (g2 k w - g1 k w) := by
  have hx := activity_difference ht x1 x2 T1 T2 hT1 hT2 hx1 hx2 he1 he2
  have hv : ∑ k, γ k * v2 k t - ∑ k, γ k * v1 k t =
      ∑ k, γ k * (v2 k 0 - v1 k 0) + ∑ k, γ k * ∫ w in (0:ℝ)..t, (g2 k w - g1 k w) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hv1, hv2, intervalIntegral.integral_sub (hg2 k) (hg1 k)]
    ring
  linarith

/-- 12.30 clause 9 (paragraph 4, no instantaneous restoration); ORDER O27. Every part moving (gain,
vector value, attention and feedback move immediately afterwards). Admission-free: any two
actual-run global data. Own conditions: their states agree before an eligible instant t>0 (a focus
pulse or sensed reminder starts exactly at t in one of them). Supplied step: none. Conclusion: the
states agree at t, so every read of them, in particular every output score O(x_i,v_i) and its
ordering, is the same at t, and the already determined V choice at that instant is identical. -/
@[clause "12.30" 9]
theorem result_12_30_clause_9 (G1 G2 : PhysicalGlobalData N n T Λ) {t : ℝ} (ht : 0 < t)
    (h : ∀ s ∈ Ico 0 t, G1.state s = G2.state s) :
    G1.state t = G2.state t ∧
      ∀ O : MindState (Fin N) n T Λ → ℝ, O (G1.state t) = O (G2.state t) := by
  have he := agree_at_instant ht (fun s ↦ G1.state s) (fun s ↦ G2.state s) G1.state.continuous
    G2.state.continuous h
  exact ⟨he, fun O ↦ by rw [he]⟩

/-- 12.30 clause 10 ((RC10.10)–(RC10.11)); ORDER O27. Value moving at every element's own rate and
the relation row with both writers; training activity 𝔵, steady presence 𝔭, drive 𝔢 and delivery 𝔨
held in the named practice corner (`held`, `held_rate`, constant delivery K of element b), the
identity response, the gain M(z)=m₀+Σm z/(1+z). Admission: an admitted instance I. Own conditions: a
value comparison C of I at horizon τ, t ≥ 0, 𝒫=Σ𝔭_j²>0. Supplied step: none; noise-free. Conclusion
(RC10.10): v_ib(t)=v_ib(0)+(𝔭_i/𝒫)[τK−𝔭^Tv_b(0)](1−e^{−γt}), γ=η_b𝒫/τ, and the surprise is
δ_b(t)=z⁰e^{−γt}, z⁰=K−𝔭^Tv_b(0)/τ; with these, the clock
Z(t)=m₀t+Σ(m/γ)log[(1+|z⁰|)/(1+|z⁰|e^{−γt})] has Z'=M(|δ|). (RC10.11) The row
W(t)=e^{−β𝔵_iZ}𝖰W₀+e^{−dZ}𝖯W₀+(b/d)(1−e^{−dZ})𝔭 (𝖯=𝔭𝔵^T/𝒮, 𝒮=𝔭^T𝔵>0, d=β𝔵_i+(1−β)𝒮, b=(1−β)𝔢_i+β𝔵_i)
starts at W₀ and solves the held II row equation Ẇ=Z'[b𝔭−(1−β)𝔭(𝔵^TW)−β𝔵_iW]: substitution verifies
the forcing and both damping rates. -/
@[clause "12.30" 10]
theorem result_12_30_clause_10 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) {a : T}
    (C : ValueComparison I a) (identity_response : ∀ z, I.response z = z) (F : Fin N → ℝ)
    (b : Fin n) {K t : ℝ} (ht : 0 ≤ t)
    (held : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (held_rate : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hP : 0 < ∑ j, F j ^ 2) (hK : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K) :
    let P := ∑ j, F j ^ 2
    let γ := I.η b * P / I.τ a
    let P0 := C.forecast F b 0
    ((∀ i, mindValue (C.path t) i b a = mindValue (C.path 0) i b a +
        F i / P * (I.τ a * K - P0) * (1 - Real.exp (-γ * t))) ∧
      assembledResidual I.drift (C.input t) (C.path t) a b = (K - P0 / I.τ a) * Real.exp (-γ * t)) ∧
    (∀ {ι : Type} [Fintype ι] (m0 : ℝ) (m γ' z0 : ι → ℝ), (∀ k, 0 < γ' k) → ∀ s,
      HasDerivAt (fun s ↦ m0 * s + ∑ k, m k / γ' k *
          Real.log ((1 + |z0 k|) / (1 + |z0 k| * Real.exp (-γ' k * s))))
        (m0 + ∑ k, m k * (|z0 k * Real.exp (-γ' k * s)| /
          (1 + |z0 k * Real.exp (-γ' k * s)|))) s) ∧
    (∀ {k : ℕ} (p x W0 : Fin k → ℝ) {β xi ei : ℝ} (Z : ℝ → ℝ) {Z' s : ℝ},
      0 < ∑ l, p l * x l → 0 < β * xi + (1 - β) * ∑ l, p l * x l → HasDerivAt Z Z' s →
      let S := ∑ l, p l * x l
      let d := β * xi + (1 - β) * S
      let bW := (1 - β) * ei + β * xi
      let PW := fun j ↦ p j * (∑ l, x l * W0 l) / S
      let W := fun t j ↦ Real.exp (-(β * xi) * Z t) * (W0 j - PW j) +
        Real.exp (-d * Z t) * PW j + bW / d * (1 - Real.exp (-d * Z t)) * p j
      (Z 0 = 0 → W 0 = W0) ∧
      ∀ j, HasDerivAt (fun t ↦ W t j)
        (Z' * (bW * p j - ((1 - β) * p j * ∑ l, x l * W s l + β * xi * W s j))) s) := by
  intro P γ P0
  have hKi : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t :=
    (intervalIntegrable_const (c := K)).congr (fun w hw ↦ by
      rw [uIoc_of_le ht] at hw; rw [hK w ⟨hw.1.le, hw.2⟩])
  obtain ⟨h1, h2⟩ := C.held identity_response F b ht held held_rate hP.ne' hKi
  have hτ := A.horizon_positive a
  have hη := A.learning_positive b
  have hγ : 0 < γ := by positivity
  have hF : C.forecast F b t = Real.exp (-γ * t) * P0 + I.τ a * K * (1 - Real.exp (-γ * t)) := by
    rw [h2, intervalIntegral.integral_congr (g := fun w ↦
      Real.exp (-(I.η b * (∑ j, F j ^ 2) / I.τ a) * (t - w)) * K) (fun w hw ↦ by
        rw [uIcc_of_le ht] at hw; rw [hK w hw]),
      intervalIntegral.integral_mul_const, integral_exp_decay hγ.ne']
    simp only [γ, P, P0]
    field_simp
  refine ⟨⟨fun i ↦ by rw [h1 i, hF]; ring, ?_⟩,
    fun m0 m γ' z0 hγ' s ↦ practice_clock m0 m γ' z0 hγ' s,
    fun {_} p x W0 {_ _ _} Z {_ _} hS hd hZ ↦ held_row_solution p x W0 Z hS hd hZ⟩
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  change I.drift.reward (C.input t) b + ∑ j, (assembledPresenceRate I.drift (C.path t) j -
    I.presence (mindTrace (C.path t) j) / I.τ a) * mindValue (C.path t) j b a = _
  simp only [hK t ht', held_rate t ht', held t ht', zero_sub, neg_mul, Finset.sum_neg_distrib]
  have : ∑ j, F j / I.τ a * mindValue (C.path t) j b a = C.forecast F b t / I.τ a := by
    simp only [ValueComparison.forecast, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, hF]
  field_simp
  ring

/-- 12.30 clause 11 ((RC10.12)); ORDER O27. The complete learned targets and value arrays held
through the query (the held-query corner; the bank itself computed with every part moving).
Admission-free: reals. Own conditions: x⁰ ≤ 𝒯, ν>0, release d_a ≥ 0, required activity χ. Supplied
step: none. Conclusion (RC10.12): the query activity x(t)=𝒯+(x⁰−𝒯)e^{−νt} is nondecreasing, so
qualification is tested at release when x(d_a) ≥ χ; if x(d_a)<χ<𝒯 it first reaches χ at
L=ν^{−1}log[(𝒯−x⁰)/(𝒯−χ)]>d_a; if χ ≥ 𝒯 it never does (an unattained limiting target is an infinite
wait); and an interior crossing time rises with χ and falls with x⁰ and 𝒯 (∂/∂χ=1/[ν(𝒯−χ)],
∂/∂x⁰=−1/[ν(𝒯−x⁰)], ∂/∂𝒯=(x⁰−χ)/[ν(𝒯−χ)(𝒯−x⁰)]). -/
@[clause "12.30" 11]
theorem result_12_30_clause_11 {ν Tg x0 χ da : ℝ} (hν : 0 < ν) (hx : x0 ≤ Tg) (hda : 0 ≤ da) :
    let x := fun t ↦ Tg + (x0 - Tg) * Real.exp (-ν * t)
    (Monotone x ∧
      (x da < χ → χ < Tg →
        x ((1 / ν) * Real.log ((Tg - x0) / (Tg - χ))) = χ ∧
        da < (1 / ν) * Real.log ((Tg - x0) / (Tg - χ)) ∧
        ∀ t, t < (1 / ν) * Real.log ((Tg - x0) / (Tg - χ)) → x t < χ) ∧
      (Tg ≤ χ → x da < χ → ∀ t, x t < χ)) ∧
    (x0 < χ → χ < Tg →
      HasDerivAt (fun y ↦ -(1 / ν) * Real.log ((Tg - y) / (Tg - x0))) (1 / (ν * (Tg - χ))) χ ∧
      HasDerivAt (fun y ↦ -(1 / ν) * Real.log ((Tg - χ) / (Tg - y))) (-(1 / (ν * (Tg - x0)))) x0 ∧
      HasDerivAt (fun y ↦ -(1 / ν) * Real.log ((y - χ) / (y - x0)))
        ((x0 - χ) / (ν * (Tg - χ) * (Tg - x0))) Tg) :=
  ⟨latency_cases hν hx hda, fun h1 h2 ↦ crossing_time_partials hν h1 h2⟩

/-- 12.30 clause 13 (paragraph 6 and (RC10.14)); ORDER O27. Every part moving for the trace law; the
named held probe for the calibration; a common known clock Γ for the spectrum. Admission-free: reals
and the Gamma density. Own conditions as displayed. Supplied step: none. Conclusion: D4 gives
r(d)=r(0)e^{−λd}+λ∫_0^de^{−λ(d−w)}x(w)dw; for nonnegative activity a positive linear trace read
keeps its unforced exponential sum exactly when the activity is zero almost everywhere on the delay;
(RC10.14) with Ω(S)=V₀+Γ_H[S/(S+G₀)−g], z=g+(Ω−V₀)/Γ_H equals S/(S+G₀) and G₀z/(1−z)=S, so the fixed
cohort CDF reads Q=(S−Θ_lo)/(Θ_hi−Θ_lo); and a Gamma spectrum of rates (shape p, rate b₀) on a
common clock Γ averages e^{−zΓ} to (b₀/(b₀+Γ))^p=(1+Γ/b₀)^{−p}: retention and acquisition deficit
are one Laplace-transform corner. -/
@[clause "12.30" 13]
theorem result_12_30_clause_13 :
    (∀ {d lam : ℝ}, 0 ≤ d → ∀ (x r : ℝ → ℝ), IntervalIntegrable x volume 0 d →
      ContinuousOn r (Icc 0 d) → (∀ s ∈ Icc 0 d, r s = r 0 + ∫ w in (0:ℝ)..s, lam * (x w - r w)) →
      r d = r 0 * Real.exp (-lam * d) + lam * ∫ w in (0:ℝ)..d, Real.exp (-lam * (d - w)) * x w) ∧
    (∀ {Λ' : Type} [Fintype Λ'] {d : ℝ} (rate γ r0 : Λ' → ℝ) (x : ℝ → ℝ) {l0 : Λ'}, 0 ≤ d →
      IntervalIntegrable x volume 0 d → (∀ w, 0 ≤ x w) → (∀ l, 0 < rate l) → (∀ l, 0 ≤ γ l) →
      0 < γ l0 →
      ((∑ l, γ l * (r0 l * Real.exp (-rate l * d) +
          rate l * ∫ w in (0:ℝ)..d, Real.exp (-rate l * (d - w)) * x w) =
        ∑ l, γ l * (r0 l * Real.exp (-rate l * d))) ↔ ∀ᵐ w, w ∈ Ioc 0 d → x w = 0)) ∧
    (∀ {S G0 V0 ΓH g : ℝ}, 0 ≤ S → 0 < G0 → 0 < ΓH →
      g + (V0 + ΓH * (S / (S + G0) - g) - V0) / ΓH = S / (S + G0) ∧
        G0 * (S / (S + G0)) / (1 - S / (S + G0)) = S) ∧
    (∀ {p b0 Γc : ℝ}, 0 < p → 0 < b0 → 0 ≤ Γc →
      ∫ z in Ioi (0:ℝ), Real.exp (-(z * Γc)) * gammaDensity p b0 z = (1 + Γc / b0) ^ (-p)) := by
  refine ⟨fun hd x r hx hr heq ↦ trace_retention hd x r hx hr heq,
    fun rate γ r0 x l0 hd hx hx0 hrate hγ hl0 ↦
      retention_unforced_iff hd rate γ r0 x hx hx0 hrate hγ hl0,
    fun {S G0 V0 ΓH g} hS hG hΓ ↦ ?_, fun {p b0 Γc} hp hb hΓ ↦ ?_⟩
  · have hSG : 0 < S + G0 := by linarith
    refine ⟨by field_simp; ring, ?_⟩
    have : 1 - S / (S + G0) = G0 / (S + G0) := by field_simp; ring
    rw [this]; field_simp
  · rw [gamma_laplace hp hb hΓ, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp

omit [Fintype J] in
/-- 12.30 clause 15 ((RC10.15), paragraph 7's link test and its habit count); ORDER O27, restated
O29 with V's two rows on the actual race and V's own act count. Every part moving (removal changes
only the delivery stream; vector values, gain, traces, IV, V and both writers run). Admission-free:
any instance I; reals for the share and activity tests; any constructed run G of an admitted mind
(the run on the mind's own noise, on every draw, is one: `StateExperiment.own`). Own conditions as
displayed. Supplied step: none. Conclusion: removing a delivery changes the surprise by Δκ and each
value drift at matched state by exactly c_iη_b[k_b(δ+Δκ)−k_b(δ)] (not generally zero, nor a decrease
of every value). (RC10.15) At an act (t,l) of G's native action race (V: threshold ω, the output
set, the fixed label priority), with each content's algebraic baseline O_j⁰=O(x_j(t),0) (the actual
x held fixed) and actual vote V_j^read=O(x_j(t),v_j(t))−O_j⁰: the same choice i (an output) is
supported without its readout votes (V's rule applied to the baseline scores chooses i) and also
occurs in the actual race (l=i) exactly when both rows hold: O_i⁰ ≥ ω and O_i⁰ ≥ O_j⁰ for every
rival output j; O_i⁰+V_i^read ≥ ω and O_i⁰−O_j⁰+V_i^read−V_j^read ≥ 0 for every rival output j; each
row with the declared tie order (equality only when i precedes j). For 0<h<1−g and positive other
load G the target [ψ/(ψ+G)−g]_+ is at least h exactly when ψ ≥ (g+h)G/(1−g−h); an activity solving I
with target at least h from x(0) ≥ h stays at least h. The habit count, by V on G's native action
schedule (refractory interval θ): if its slot k₀ releases at d_a ≤ H and at every time d_a+mθ ≤ H
the act i qualifies and strictly outscores every other qualifying label, then slot k₀+m acts on i at
d_a+mθ for each m ≤ ⌊(H−d_a)/θ⌋ and no later slot acts: exactly 1+⌊(H−d_a)/θ⌋ acts, all on i. -/
@[clause "12.30" 15]
theorem result_12_30_clause_15 (I : EquationInstance N n T Λ J) :
    (∀ (u u' q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T),
      assembledResidual I.drift u' s a =
          assembledResidual I.drift u s a + (I.drift.reward u' - I.drift.reward u) ∧
      assembledDrift I.drift u' q s (.inr (.inr (.inl (i, b, a)))) -
          assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) =
        I.presence (mindTrace s i) * I.η b *
          (I.response (assembledResidual I.drift u s a + (I.drift.reward u' - I.drift.reward u)) b -
            I.response (assembledResidual I.drift u s a) b)) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) (H : ℝ) (k : ℕ) (t : ℝ) (l : Fin N),
      ((G.native H false).search k).event = some (t, l) →
      let O0 := fun j ↦ G.reads.output ⟨(mindActivity (G.realPath t).val j, 0),
        (G.realPath t).property.1 j⟩
      let Vr := fun j ↦ G.reads.output (physicalReadState j (G.realPath t)) - O0 j
      ∀ i, G.reads.outputs i = true →
        (((G.reads.outputs i = true ∧ G.reads.actionBar ≤ O0 i ∧
            ∀ j, G.reads.outputs j = true → G.reads.actionBar ≤ O0 j →
              O0 j ≤ O0 i ∧ (O0 j = O0 i → i ≤ j)) ∧ l = i) ↔
          ((G.reads.actionBar ≤ O0 i ∧ ∀ j, G.reads.outputs j = true → j ≠ i →
              O0 j ≤ O0 i ∧ (O0 j = O0 i → i < j)) ∧
            (G.reads.actionBar ≤ O0 i + Vr i ∧ ∀ j, G.reads.outputs j = true → j ≠ i →
              0 ≤ O0 i - O0 j + (Vr i - Vr j) ∧
                (O0 i - O0 j + (Vr i - Vr j) = 0 → i < j))))) ∧
    (∀ {ψ G g h : ℝ}, 0 ≤ ψ → 0 < G → 0 < h → 0 < 1 - g - h →
      (h ≤ max (ψ / (ψ + G) - g) 0 ↔ (g + h) / (1 - g - h) * G ≤ ψ)) ∧
    (∀ {ν t h : ℝ}, 0 < ν → ∀ (x Tg : ℝ → ℝ), IntervalIntegrable Tg volume 0 t →
      ContinuousOn x (Icc 0 t) → (∀ s ∈ Icc 0 t, x s = x 0 + ∫ w in (0:ℝ)..s, ν * (Tg w - x w)) →
      (∀ w ∈ Icc 0 t, h ≤ Tg w) → h ≤ x 0 → ∀ s ∈ Icc 0 t, h ≤ x s) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) (H : ℝ) (k0 : ℕ) (i : Fin N) {da : ℝ},
      (G.native H false).release k0 = da → da ≤ H →
      (∀ m : ℕ, da + m * G.pause false ≤ H →
        0 ≤ G.reads.guards false (G.realPath (da + m * G.pause false)) i ∧
        ∀ j, j ≠ i → 0 ≤ G.reads.guards false (G.realPath (da + m * G.pause false)) j →
          G.reads.scores false (G.realPath (da + m * G.pause false)) j <
            G.reads.scores false (G.realPath (da + m * G.pause false)) i) →
      (∀ m : ℕ, m ≤ ⌊(H - da) / G.pause false⌋₊ →
        ((G.native H false).search (k0 + m)).event = some (da + m * G.pause false, i)) ∧
      (∀ m : ℕ, ⌊(H - da) / G.pause false⌋₊ < m →
        ((G.native H false).search (k0 + m)).event = none) ∧
      ∀ K : ℕ, ⌊(H - da) / G.pause false⌋₊ ≤ K →
        ((Finset.range (K + 1)).filter
          fun m ↦ ((G.native H false).search (k0 + m)).event ≠ none).card =
          ⌊(H - da) / G.pause false⌋₊ + 1) := by
  refine ⟨fun u u' q s i b a ↦ ?_, fun G H k t l he ↦ ?_,
    fun hψ hG hh hgh ↦ target_floor_iff hψ hG hh hgh,
    fun hν x Tg hT hx heq hTh hx0 ↦ activity_floor hν x Tg hT hx heq hTh hx0,
    fun G H k0 i da hda hdH strict ↦ native_habit_count (G.native H false) k0 i hda hdH strict⟩
  · have hres : assembledResidual I.drift u' s a =
        assembledResidual I.drift u s a + (I.drift.reward u' - I.drift.reward u) := by
      funext b'
      change I.drift.reward u' b' + _ = (I.drift.reward u b' + _) + (I.drift.reward u' b' -
        I.drift.reward u b')
      ring
    refine ⟨hres, ?_⟩
    rw [valueDrift_eq, valueDrift_eq, hres]
    simp only [instance_drift_fields I]
    ring
  · intro O0 Vr i hi
    have hsc : ∀ j, G.reads.scores false (G.realPath t) j = O0 j + Vr j := by
      intro j
      simp only [Vr, PhysicalNativeReads.scores, ContinuousMap.coe_mk, Bool.false_eq_true,
        ite_false]
      ring
    have hg : ∀ j, G.reads.guards false (G.realPath t) j = if G.reads.outputs j then
        G.reads.scores false (G.realPath t) j - G.reads.actionBar else -1 := by
      intro j
      simp only [PhysicalNativeReads.guards, PhysicalNativeReads.scores, ContinuousMap.coe_mk,
        Bool.false_eq_true, ite_false]
    rw [native_label_iff_choice ((G.native H false).search k) G.reads.outputs _ he hg i,
      v_choice_iff_row _ _ _ i hi, v_choice_iff_row _ _ _ i hi]
    simp only [hsc]
    refine and_congr_right fun _ ↦ and_congr (by rfl) (forall_congr' fun j ↦ forall_congr'
      fun _ ↦ forall_congr' fun _ ↦ and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        ⟨fun h he ↦ h (by linarith), fun h he ↦ h (by linarith)⟩)

omit [Fintype T] [Fintype J] in
/-- 12.30 clause 16 (paragraph 8, the exact coefficient identity); ORDER O27. Every part moving.
Admission-free: any instance I. Own conditions: a receiver i at a state s. Supplied step: none.
Conclusion: writing the row as a column, II's drift is M(|δ|)[b_i−𝖠_iW_i] with
b_ij=c_j[(1−β)e_i+βx_i] and (𝖠_iW_i)_j=(1−β)c_j(x^TW_i)+βx_iW_ij, 𝖠_i=(1−β)𝒞x^T+βx_iId: an exact
full-state identity, not a solved history. -/
@[clause "12.30" 16]
theorem result_12_30_clause_16 (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) :
    ∀ j, assembledDrift I.drift u q s (.inl (i, j)) = currentGain I.drift u s *
      (I.presence (mindTrace s j) * ((1 - I.β) * I.drive (u i) (q i) (mindValue s i) +
          I.β * mindActivity s i) -
        ((1 - I.β) * I.presence (mindTrace s j) * ∑ l, mindRelation s i l * mindActivity s l +
          I.β * mindActivity s i * mindRelation s i j)) := by
  intro j
  rw [relation_drift_eq]
  simp only [structuralBracket, instance_drift_fields I]
  ring

/-- 12.30 clause 19 ((RC10.18)); ORDER O27. Every part moving for the balance; a compatible point
reference balance (D4 gives r=x, ċ=0). Admission: an admitted instance I. Own conditions as
displayed. Supplied step: none; a balance condition, not a fixed point shown to exist. Conclusion
(RC10.18): an active receiver's brackets vanish exactly at W*_ij=c_j[(1−β)e_i+βx_i]/[(1−β)𝒮+βx_i],
𝒮=Σ_jc_jx_j; an inactive one's exactly when every presence is zero or its prediction equals its
drive; the retained error is ℰ*=βx_i(e_i−𝒮)/[(1−β)𝒮+βx_i], zero exactly when e_i=𝒮; the coefficient
has the displayed partials in e_i, 𝒮, β and x_i; the row W*+ℰ*x/‖x‖² predicts e_i exactly, removes
squared loss (ℰ*)², and every row predicting e_i is at least as far from W* — yet II's drift is zero
at W*, so repeating the same balanced experience keeps the error; and the active native
construction's two-phase value gap .05(1−e^{−1/50})/(1+e^{−1/50}) is positive. -/
@[clause "12.30" 19]
theorem result_12_30_clause_19 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) :
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), PhysicalMindState s → ∀ i,
      0 < mindActivity s i → ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
        ∀ j, mindRelation s i j = ((1 - I.β) * I.drive (u i) (q i) (mindValue s i) +
          I.β * mindActivity s i) / (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s) *
            I.presence (mindTrace s j))) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N), mindActivity s i = 0 →
      ((∀ j, structuralBracket I.drift u q s i j = 0) ↔
        (∀ j, I.presence (mindTrace s j) = 0) ∨
          ∑ l, mindRelation s i l * mindActivity s l = I.drive (u i) (q i) (mindValue s i))) ∧
    (∀ {β x S e : ℝ}, 0 < β → β < 1 → 0 < x → 0 ≤ S →
      let D := (1 - β) * S + β * x
      e - S * (((1 - β) * e + β * x) / D) = β * x * (e - S) / D ∧
      (e - S * (((1 - β) * e + β * x) / D) = 0 ↔ e = S) ∧
      HasDerivAt (fun e ↦ ((1 - β) * e + β * x) / D) ((1 - β) / D) e ∧
      HasDerivAt (fun S ↦ ((1 - β) * e + β * x) / ((1 - β) * S + β * x))
        (-((1 - β) * ((1 - β) * e + β * x)) / D ^ 2) S ∧
      HasDerivAt (fun β ↦ ((1 - β) * e + β * x) / ((1 - β) * S + β * x)) (x * (S - e) / D ^ 2) β ∧
      HasDerivAt (fun x ↦ ((1 - β) * e + β * x) / ((1 - β) * S + β * x))
        (β * (1 - β) * (S - e) / D ^ 2) x) ∧
    (∀ {k : ℕ} (W x : Fin k → ℝ) (e : ℝ), 0 < ∑ l, x l ^ 2 →
      let E := e - ∑ l, W l * x l
      let Wc := fun l ↦ W l + E * x l / ∑ m, x m ^ 2
      ∑ l, Wc l * x l = e ∧ (e - ∑ l, W l * x l) ^ 2 - (e - ∑ l, Wc l * x l) ^ 2 = E ^ 2 ∧
      ∀ W' : Fin k → ℝ, ∑ l, W' l * x l = e →
        ∑ l, (Wc l - W l) ^ 2 ≤ ∑ l, (W' l - W l) ^ 2) ∧
    (0 : ℝ) < 5 / 100 * (1 - Real.exp (-(1 / 50))) / (1 + Real.exp (-(1 / 50))) := by
  refine ⟨fun u q s hs i hx ↦ ?_,
    fun u q s i hx ↦ inactive_row_balance I.drift u q s i A.binding_lt_one hx,
    fun hβ0 hβ1 hx hS ↦ row_root_residual hβ0 hβ1 hx hS,
    fun W x e hx ↦ closest_row W x e hx, ?_⟩
  · have hL : 0 ≤ presenceLoad I.drift s :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (A.presence_nonnegative _ (fun l ↦ hs.2 j l)) (hs.1 j)
    exact active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hx hL
  · have : Real.exp (-(1 / 50)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have := Real.exp_pos (-(1 / 50))
    apply div_pos (by nlinarith) (by linarith)

/-- 12.30 clause 20 ((RC10.19)–(RC10.21) and the residual allowance); ORDER O27, restated O29 with
(RC10.20)'s full-window dominance. Every part moving. Admission-and-adapter: a learning application
on the mind's own noise with its verified continuing reference (its own native IV and V and received
input), corridor control and native action schedule; the truncation containing the corridor (`hC`)
and the input known within its bound (`hεu`). Own conditions as displayed. Supplied step: none.
Conclusion (RC10.19): on one event of mass at least 1−ε, on which the run is the mind's run on its
own noise through H almost surely, every coordinate stays within the computed
E_s=2(d₀+d_w+K(Δ_u+Δ_q))e^{2KH} of the reference and every read Lipschitz with constant L within
LE_s. (RC10.20), with E the computed score error ε^O: if from the lower end d₋ of the next release's
bracket until L every output's upper score Ō_j+E is below ω, on [L,U] the winner's lower score Ō_i−E
exceeds every rival output's upper score Ō_j+E (full-window dominance: rivals may qualify), and
Ō_i(U)−E ≥ ω, with the actual release in [d₋,U], then every draw of that event is in the native act
with label i and time in [L,U], which therefore has probability at least 1−ε. (RC10.21) A score
with slope at least m_O>0 on [L,U] reaching ω at t₀ is below ω−ε before t₋=t₀−ε/m_O and at least ω+ε
at t₊=t₀+ε/m_O; on the run, with ε=E, [t₋,t₊] ⊆ [L,U], the reference winner score of every draw of
the event so sloped and crossing ω at t₀, the earlier exclusion from d₋ until L and full-window
dominance on [L,U], and the actual release in [d₋,t₊], every draw of the event is in the native act
with label i and time in [t₋,t₊], probability at least 1−ε. A residual e_i−Σ_jW_ijx_j moves by at
most the drive error plus Σ_j[(|W̄_ij|+|x̄_j|)E_s+E_s²]. -/
@[clause "12.30" 20]
theorem result_12_30_clause_20 (S : StateLearning Ω N n T Λ J) (hC : S.Contained)
    (hεu : S.control.εu = 0) :
    MeasurableSet S.run.good ∧ 1 - S.run.control.failure ≤ S.run.data.μ.real S.run.good ∧
    (∀ᵐ z ∂S.run.data.μ, z ∈ S.run.good → S.experiment.OnOwnNoise z S.horizon) ∧
    (∀ z ∈ S.run.good, ∀ t ∈ Icc 0 (S.horizon : ℝ),
      (∀ j, |S.run.coordinate z j t - S.run.refCoordinate z j t| ≤ S.run.control.error) ∧
      ∀ (Fr : MindState (Fin N) n T Λ → ℝ) (L : ℝ≥0), LipschitzWith L Fr →
        |Fr ((S.run.data.toPhysicalNoiseData.globalData z).state t) -
          Fr ((S.reference z).path.IccExtend S.horizon.coe_nonneg t)| ≤ L * S.run.control.error) ∧
    (∀ (k : ℕ) (i : Fin N) {L U : ℝ}
      (m : ∀ z ∈ S.run.good, LearningDominanceMargins S.run z i L U),
      (∀ z (hz : z ∈ S.run.good), (m z hz).phase ≤ (S.run.schedule z).release k ∧
        (S.run.schedule z).release k ≤ U) →
      S.run.good ⊆ S.run.act k i L U ∧
        1 - S.run.control.failure ≤ S.run.data.μ.real (S.run.act k i L U)) ∧
    (∀ {L U t0 m ε ω : ℝ} (O O' : ℝ → ℝ), 0 < m → 0 ≤ ε →
      (∀ t ∈ Icc L U, HasDerivAt O (O' t) t) → (∀ t ∈ Icc L U, m ≤ O' t) → O t0 = ω →
      L ≤ t0 - ε / m → t0 + ε / m ≤ U →
      (∀ t ∈ Icc L U, t < t0 - ε / m → O t < ω - ε) ∧ ω + ε ≤ O (t0 + ε / m)) ∧
    (∀ (k : ℕ) (i : Fin N) {phase L U t0 m : ℝ} (O' : Ω → ℝ → ℝ), 0 < m → 0 ≤ phase → 0 ≤ L →
      U ≤ S.horizon → S.run.data.reads.outputs i = true → L ≤ t0 - S.run.error / m →
      t0 + S.run.error / m ≤ U →
      (∀ z ∈ S.run.good, (∀ t ∈ Icc L U, HasDerivAt (S.run.score z i) (O' z t) t) ∧
        (∀ t ∈ Icc L U, m ≤ O' z t) ∧ S.run.score z i t0 = S.run.data.reads.actionBar ∧
        (∀ j, S.run.data.reads.outputs j = true → ∀ t ∈ Ico phase L,
          S.run.score z j t + S.run.error < S.run.data.reads.actionBar) ∧
        (∀ j, j ≠ i → S.run.data.reads.outputs j = true → ∀ t ∈ Icc L U,
          S.run.score z j t + S.run.error < S.run.score z i t - S.run.error) ∧
        phase ≤ (S.run.schedule z).release k ∧
          (S.run.schedule z).release k ≤ t0 + S.run.error / m) →
      S.run.good ⊆ S.run.act k i (t0 - S.run.error / m) (t0 + S.run.error / m) ∧
        1 - S.run.control.failure ≤
          S.run.data.μ.real (S.run.act k i (t0 - S.run.error / m) (t0 + S.run.error / m))) ∧
    (∀ {k : ℕ} (W Wb x xb : Fin k → ℝ) {e eb Ee E : ℝ}, |e - eb| ≤ Ee →
      (∀ j, |W j - Wb j| ≤ E) → (∀ j, |x j - xb j| ≤ E) →
      |(e - ∑ j, W j * x j) - (eb - ∑ j, Wb j * xb j)| ≤
        Ee + ∑ j, ((|Wb j| + |xb j|) * E + E ^ 2)) := by
  obtain ⟨hm, hp, hown, htube⟩ := S.own_tube hC hεu
  have first : ∀ (k : ℕ) (i : Fin N) {phase L U t0 m : ℝ} (O' : Ω → ℝ → ℝ), 0 < m → 0 ≤ phase →
      0 ≤ L → U ≤ S.horizon → S.run.data.reads.outputs i = true → L ≤ t0 - S.run.error / m →
      t0 + S.run.error / m ≤ U →
      (∀ z ∈ S.run.good, (∀ t ∈ Icc L U, HasDerivAt (S.run.score z i) (O' z t) t) ∧
        (∀ t ∈ Icc L U, m ≤ O' z t) ∧ S.run.score z i t0 = S.run.data.reads.actionBar ∧
        (∀ j, S.run.data.reads.outputs j = true → ∀ t ∈ Ico phase L,
          S.run.score z j t + S.run.error < S.run.data.reads.actionBar) ∧
        (∀ j, j ≠ i → S.run.data.reads.outputs j = true → ∀ t ∈ Icc L U,
          S.run.score z j t + S.run.error < S.run.score z i t - S.run.error) ∧
        phase ≤ (S.run.schedule z).release k ∧
          (S.run.schedule z).release k ≤ t0 + S.run.error / m) →
      S.run.good ⊆ S.run.act k i (t0 - S.run.error / m) (t0 + S.run.error / m) ∧
        1 - S.run.control.failure ≤
          S.run.data.μ.real (S.run.act k i (t0 - S.run.error / m) (t0 + S.run.error / m)) := by
    intro k i phase L U t0 m O' hm0 hph hL hU hout hlo hhi hz
    have hsub : S.run.good ⊆ S.run.act k i (t0 - S.run.error / m) (t0 + S.run.error / m) :=
      fun z hzg ↦ by
        obtain ⟨hd, hs, h0, hb, hdom, hr⟩ := hz z hzg
        exact learningRun_first_time_at S.run z hzg k i (O' z) hm0 hph hL hU hout hd hs h0 hlo hhi
          hb hdom hr
    exact ⟨hsub, (learningRun_good_spec S.run).2.1.trans (measureReal_mono hsub)⟩
  refine ⟨hm, hp, hown, fun z hz t ht ↦ ⟨(htube z hz t ht).2, fun Fr L hL ↦ ?_⟩,
    fun k i _ _ m hrel ↦ learningRun_dominance_probability S.run k i m hrel,
    fun O O' hm' hε hd hs h0 hlo hhi ↦ first_time_window O O' hm' hε hd hs h0 hlo hhi, first,
    fun {_} W Wb x xb {_ _ _ _} he hW hx ↦ residual_allowance W Wb x xb he hW hx⟩
  have := hL.dist_le_mul ((S.run.data.toPhysicalNoiseData.globalData z).state t)
    ((S.reference z).path.IccExtend S.horizon.coe_nonneg t)
  rw [Real.dist_eq, dist_eq_norm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (htube z hz t ht).1 L.coe_nonneg)


/-- 12.30 clause 21 ((RC10.22)); ORDER O27. Every part moving on the auxiliary no-new-act
continuation coupled to the actual run up to its first hit. Admission-free: reals and Lebesgue
measure (the fixed uniform threshold cohort on [ω_lo,ω_hi]). Own conditions: the reference endpoint
score Ō_i(H)=c, the uniform auxiliary score error ε_O=e ≥ 0 and the exceptional probability ε_all=ε.
Supplied step: `thresholdSandwich` — for every cohort threshold ω the actual act probability p(ω)
lies between the reference indicator of ω ≤ Ō_i(H)−ε_O less ε_all and that of ω ≤ Ō_i(H)+ε_O plus
ε_all (on the run's joint good event, V, the score tube, reference monotonicity on [d_a,H] and the
certified release record d_a ≤ d_a^act ≤ H give 𝒢∩{ω ≤ Ō−ε_O} ⊆ 𝒢∩{ℓ_i ≤ H} ⊆ 𝒢∩{ω ≤ Ō+ε_O}).
Conclusion (RC10.22): |E_ωP_i^act−Q_i^ref| ≤ ε_O/(ω_hi−ω_lo)+ε_all,
Q_i^ref=[(Ō−ω_lo)/(ω_hi−ω_lo)]_{[0,1]}, without conditioning the cohort on the good event or
assuming its independence. -/
@[clause "12.30" 21 if thresholdSandwich]
theorem result_12_30_clause_21 {lo hi c e ε : ℝ} (h : lo < hi) (he : 0 ≤ e) (p : ℝ → ℝ)
    (hp : IntervalIntegrable p volume lo hi)
    (thresholdSandwich : ∀ ω ∈ Icc lo hi, (if ω ≤ c - e then (1:ℝ) else 0) - ε ≤ p ω ∧
      p ω ≤ (if ω ≤ c + e then (1:ℝ) else 0) + ε) :
    |(∫ ω in lo..hi, p ω) / (hi - lo) - max 0 (min 1 ((c - lo) / (hi - lo)))| ≤
      e / (hi - lo) + ε :=
  cohort_band h he p hp (fun ω hω ↦ (thresholdSandwich ω hω).1)
    (fun ω hω ↦ (thresholdSandwich ω hω).2)

end
end MindFormal

set_option linter.style.longLine false


namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open RecallCrossover
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

set_option linter.style.longLine false

/-- 12.26 clauses 1–3; L42. P: C contains the six alternative complete
continuations (true=testing, false=restudy; delay=5,2880,10080 minutes),
mu/hmu the common preparation measure, label/lo/hi the prepared answer
windows and code the common scoring rule. support/route are the declared
common learned route; trace/link/lam/eps are the trace, complete write,
decay and whole-history remainder parameters. i/j/prep/chi_link and
link_definition define written support by BOTH full practice writers.
E: hC/hu close each full-state own-noise corridor; w/initial/next are only
reference score/rival/earlier-event and refractory-window margins, with all
native releases derived. unsaturated is strict monotonicity ONLY between
the compared supports; read_map calibrates the prepared reference scores,
not observed answers. positive_trace/positive_rate, crossover and remainder
are the entry's size and complete-route conditions. hp/hR/hT locate practice
and entering is the common post-study relation. The full practice row
identity is proved; restudy's native scored answers win at five minutes,
testing's at two days and one week, simultaneously on the computed joint
event. No failed practice recall is filtered out, and delay/probe learning,
D4's entire activity convolution, values, pool, focus and returns remain
inside the complete remainder and corridor. No native act or chance is a premise. -/
@[clause "12.26" 1 2 3]
theorem result_12_26_crossover_L42 (C : Bool × Fin 3 → StateLearning Ω N n T Λ J)
    (hC : ∀ k, (C k).Contained) (hu : ∀ k, (C k).control.εu = 0)
    (mu : Measure Ω) (hmu : ∀ k, (C k).run.data.μ = mu) {K : ℕ}
    (label : (k : Bool × Fin 3) → Ω → Fin K → Fin N)
    (lo hi : (k : Bool × Fin 3) → Ω → Fin K → ℝ)
    (w : ∀ k z, z ∈ (C k).run.good → ∀ q,
      LearningWindowMargins (C k).run z (label k z q) (lo k z q) (hi k z q))
    (initial : ∀ k z (hz : z ∈ (C k).run.good) (h : 0 < K), (w k z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ k z (hz : z ∈ (C k).run.good) (q : Fin K) (h : q.val+1 < K),
      (w k z hz ⟨q.val+1,h⟩).phase ≤ lo k z q + (C k).run.data.pause false ∧
      hi k z q + (C k).run.data.pause false ≤ hi k z ⟨q.val+1,h⟩)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (support : Bool → Fin 3 → Ω → ℝ) (route : Fin 3 → Ω → ℝ → ℝ)
    (unsaturated : ∀ q z, StrictMonoOn (route q z)
      (Icc (min (support false q z) (support true q z))
        (max (support false q z) (support true q z))))
    (read_map : ∀ k z,
      (Concepts.consecutivePlan (C k).run K (label k) (lo k) (hi k)).predicted code z =
        route k.2 z (support k.1 k.2 z))
    (trace link : Ω → ℝ) {lam eps : ℝ}
    (positive_trace : ∀ z, 0 < trace z) (positive_rate : 0 < lam)
    (crossover : ∀ z, trace z * Real.exp (-lam * delay 1) + eps < link z ∧
      link z < trace z * Real.exp (-lam * delay 0) - eps)
    (remainder : ∀ z q, |(support false q z - support true q z) -
      (trace z * Real.exp (-lam * delay q) - link z)| ≤ eps)
    (i j : Fin N) {prep chi_link : ℝ} (hp : 0 ≤ prep)
    (hR : prep ≤ (C (false,0)).horizon) (hT : prep ≤ (C (true,0)).horizon)
    (entering : ∀ z, (C (false,0)).run.refCoordinate z (.inl (i,j)) 0 =
      (C (true,0)).run.refCoordinate z (.inl (i,j)) 0)
    (link_definition : ∀ z, link z = chi_link *
      (RecallCrossover.practiceWrite (C (true,0)).run z i j prep -
        RecallCrossover.practiceWrite (C (false,0)).run z i j prep)) :
    (∀ z, chi_link * ((C (true,0)).run.refCoordinate z (.inl (i,j)) prep -
      (C (false,0)).run.refCoordinate z (.inl (i,j)) prep) = link z) ∧
    (let good := ⋂ k, (C k).run.good
    MeasurableSet good ∧
    1 - ∑ k, (C k).run.control.failure ≤ mu.real good ∧
    (∀ᵐ z ∂mu, z ∈ good → ∀ k, (C k).experiment.OnOwnNoise z (C k).horizon) ∧
    ∀ z ∈ good,
      (Concepts.consecutivePlan (C (true,0)).run K (label (true,0)) (lo (true,0))
        (hi (true,0))).read code z <
        (Concepts.consecutivePlan (C (false,0)).run K (label (false,0)) (lo (false,0))
          (hi (false,0))).read code z ∧
      (Concepts.consecutivePlan (C (false,1)).run K (label (false,1)) (lo (false,1))
        (hi (false,1))).read code z <
        (Concepts.consecutivePlan (C (true,1)).run K (label (true,1)) (lo (true,1))
          (hi (true,1))).read code z ∧
      (Concepts.consecutivePlan (C (false,2)).run K (label (false,2)) (lo (false,2))
        (hi (false,2))).read code z <
        (Concepts.consecutivePlan (C (true,2)).run K (label (true,2)) (lo (true,2))
          (hi (true,2))).read code z) := by
  constructor
  · intro z
    rw [RecallCrossover.practice_difference (C (false,0)).run (C (true,0)).run z i j
      hp hR hT (entering z)]
    exact (link_definition z).symm
  · exact RecallCrossover.native C hC hu mu hmu label lo hi w initial next code support route
      unsaturated read_map trace link positive_trace positive_rate crossover remainder

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
/-- 12.25 clause 1, equal FINITE exposures and native answers; L42.
P: C/mu/label/lo/hi/code/support/route, the shared finite presentation
measures first/second and coefficient parameters A/B/d/massed/spaced/beta/
within/gain/epscore. E: hC/hu and w/initial/next are the complete enclosure,
noise, threshold, qualification, winner and release margins; hmu is the
common ground. unsaturated/read_map specify the common learned report
route at prepared comparison labels. hfirst/hsecond/hpositive/hB/hd/hm/
hgap/hb0/hb1/interval state equal positive finite blocks, common final delay
at least one decay time and the increasing kernel interval. hgain/core/
margin are exactly the entry's positive gain, complete effective-link
allowance (finite gain, residual activity, pools, delay and probe learning)
and strict two-error margin. The kernel and remaining binding tail are
computed in SpacingConvolution; finite_advantage derives the coefficient
sign; native derives actual repeated answer records on one joint event,
paying each history once without independence. No native act is assumed. -/
@[clause "12.25" 1]
theorem result_12_25_native_L42 (C : Bool → StateLearning Ω N n T Λ J)
    (hC : ∀ k, (C k).Contained) (hu : ∀ k, (C k).control.εu = 0)
    (mu : Measure Ω) (hmu : ∀ k, (C k).run.data.μ=mu) {K : ℕ}
    (label : Bool → Ω → Fin K → Fin N) (lo hi : Bool → Ω → Fin K → ℝ)
    (w : ∀ k z, z ∈ (C k).run.good → ∀ q,
      LearningWindowMargins (C k).run z (label k z q) (lo k z q) (hi k z q))
    (initial : ∀ k z (hz : z ∈ (C k).run.good) (h : 0 < K), (w k z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ k z (hz : z ∈ (C k).run.good) (q : Fin K) (h : q.val+1 < K),
      (w k z hz ⟨q.val+1,h⟩).phase ≤ lo k z q+(C k).run.data.pause false ∧
      hi k z q+(C k).run.data.pause false ≤ hi k z ⟨q.val+1,h⟩)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (support : Bool → Ω → ℝ) (route : Ω → ℝ → ℝ)
    (unsaturated : ∀ z, StrictMonoOn (route z)
      (Icc (min (support false z) (support true z)) (max (support false z) (support true z))))
    (read_map : ∀ k z,
      (Concepts.consecutivePlan (C k).run K (label k) (lo k) (hi k)).predicted code z=
        route z (support k z))
    (first second : Measure ℝ) [IsFiniteMeasure first] [IsFiniteMeasure second]
    {A B d massed spaced beta within gain epscore : ℝ}
    (hfirst : ∀ᵐ t ∂first, t ∈ Icc (-A) 0) (hsecond : ∀ᵐ t ∂second, t ∈ Icc 0 B)
    (hpositive : 0 < (first.prod second) univ) (hB : 0 ≤ B) (hd : 1 ≤ d)
    (hm : 0 ≤ massed) (hgap : massed < spaced) (hb0 : 0 ≤ beta) (hb1 : beta < 1)
    (interval : ∀ᵐ p : ℝ×ℝ ∂first.prod second,
      spaced+p.2-p.1 < SpacingKernel.peak beta)
    (hgain : 0 < gain)
    (core : ∀ z k, |support k z-gain*SpacingKernel.coefficient first second beta B d within
      (cond k spaced massed)| ≤ epscore)
    (margin : 2*epscore < gain*(SpacingKernel.coefficient first second beta B d within spaced-
      SpacingKernel.coefficient first second beta B d within massed)) :
    SpacingKernel.coefficient first second beta B d within massed <
      SpacingKernel.coefficient first second beta B d within spaced ∧
    0 < gain*(SpacingKernel.coefficient first second beta B d within spaced-
      SpacingKernel.coefficient first second beta B d within massed) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 ((C false).run.control.failure+(C true).run.control.failure) ≤ mu.real good ∧
      ∀ z ∈ good,
        (∀ k, (C k).experiment.OnOwnNoise z (C k).horizon) ∧
        (Concepts.consecutivePlan (C false).run K (label false) (lo false) (hi false)).read code z <
          (Concepts.consecutivePlan (C true).run K (label true) (lo true) (hi true)).read code z := by
  exact SpacingRead.native C hC hu mu hmu label lo hi w initial next code support route
    unsaturated read_map first second hfirst hsecond hpositive hB hd hm hgap hb0 hb1
    interval hgain core margin
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 12.36 clause 2; L42. P: C/z are the existing verified learning reference and draw; cue/answer,
p/gap/delay/probe/m, weight and V specify the neutral protocol and its bank.
E: h_gain, h_value, h_attention and h_acts explicitly hold all four parts;
h_acts is the two equal unit paired blocks and cue-only read, not actual act
feedback. h_drive is the neutral drive calibration, h_units activity units,
h_linear the positive linear presence mixture. The exact full II identity
in the conclusion uses all four holds and retains both prediction and binding
losses. The following computation is of its named leading coefficient;
it does not replace a finite-gain noisy path by that coefficient.
E: hrate excludes zero trace rates. SP7 evaluates both within-block and cross-block integrals for every finite gap. -/
theorem result_12_36_write_L42
    (C : LearningRun Ω N n T Λ J noise) (z : Ω) (cue answer : Fin N)
    (p gap delay probe m : ℝ) (weight : Λ → ℝ) (V : Fin N → Fin n → T → ℝ)
    (h_gain : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      currentGain C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t)=m)
    (h_value : ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ k, mindValue (C.refState z t) k=V k)
    (h_attention : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).mode t=0)
    (h_acts : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      (C.reference z).input t=NeutralComparison.task p gap delay probe cue answer t)
    (h_drive : ∀ u k, C.data.toPhysicalNoiseData.data.drive u 0 (V k)=u)
    (h_units : C.data.toPhysicalNoiseData.data.activity.ν=1)
    (h_linear : ∀ r, C.data.toPhysicalNoiseData.data.presence r=∑ l, weight l*r l)
    (hrate : ∀ l, C.data.toPhysicalNoiseData.data.rate l ≠ 0)
 :
    (∀ i j, ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refDrift z t (.inl (i,j))/C.data.toPhysicalNoiseData.data.activity.ν=
      m*((1-C.data.toPhysicalNoiseData.data.β)*(∑ l, weight l*mindTrace (C.refState z t) j l)*
        (NeutralComparison.task p gap delay probe cue answer t i-
          ∑ l, mindRelation (C.refState z t) i l*C.refAct z l t)+
      C.data.toPhysicalNoiseData.data.β*C.refAct z i t*
        ((∑ l, weight l*mindTrace (C.refState z t) j l)-mindRelation (C.refState z t) i j))) ∧
    (∀ lam z : ℝ, 0 < lam → lam < 1 →
      (1-C.data.toPhysicalNoiseData.data.β)*lam*(Real.exp (-lam*z)-Real.exp (-z))/(3*(1-lam))+
        C.data.toPhysicalNoiseData.data.β*(∫ t : ℝ in Ioi 0,
          (Real.exp (-(t+z))/3)*(lam*(Real.exp (-lam*t)-Real.exp (-t))/(3*(1-lam)))+
          (lam*(Real.exp (-lam*(t+z))-Real.exp (-(t+z)))/(3*(1-lam)))*(Real.exp (-t)/3))=
        SpacingSpectrum.kernel C.data.toPhysicalNoiseData.data.β lam z) ∧
    ∀ ell : ℝ, SpacingSpectrum.coefficient C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight ell=
      SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight+(∑ l, SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight l*Real.exp (-C.data.toPhysicalNoiseData.data.rate l*ell))-
        SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight*Real.exp (-ell) := by
  refine ⟨fun i j ↦ NeutralComparison.linear_writer C z i j V
    (NeutralComparison.task p gap delay probe cue answer) m weight h_gain h_value h_attention h_acts h_drive h_units h_linear,?_⟩
  refine ⟨fun lam z hl h1 ↦ SpacingConvolution.slow_rate hl h1 C.data.toPhysicalNoiseData.data.β z,?_⟩
  intro ell
  exact SpacingSpectrum.evaluate C.data.toPhysicalNoiseData.data.β p ell C.data.toPhysicalNoiseData.data.rate weight hrate
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 12.36 clause 3; L42. P: C/z are the existing verified learning reference and draw; cue/answer,
p/gap/delay/probe/m, weight and V specify the neutral protocol and its bank.
E: h_gain, h_value, h_attention and h_acts explicitly hold all four parts;
h_acts is the two equal unit paired blocks and cue-only read, not actual act
feedback. h_drive is the neutral drive calibration, h_units activity units,
h_linear the positive linear presence mixture. The exact full II identity
in the conclusion uses all four holds and retains both prediction and binding
losses. The following computation is of its named leading coefficient;
it does not replace a finite-gain noisy path by that coefficient.
E: hrate places every trace strictly between zero and activity. The evaluated endpoint filters and their convergent binding tail give SP8, with arbitrary finite gap and final delay. -/
theorem result_12_36_finite_L42
    (C : LearningRun Ω N n T Λ J noise) (z : Ω) (cue answer : Fin N)
    (p gap delay probe m : ℝ) (weight : Λ → ℝ) (V : Fin N → Fin n → T → ℝ)
    (h_gain : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      currentGain C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t)=m)
    (h_value : ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ k, mindValue (C.refState z t) k=V k)
    (h_attention : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).mode t=0)
    (h_acts : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      (C.reference z).input t=NeutralComparison.task p gap delay probe cue answer t)
    (h_drive : ∀ u k, C.data.toPhysicalNoiseData.data.drive u 0 (V k)=u)
    (h_units : C.data.toPhysicalNoiseData.data.activity.ν=1)
    (h_linear : ∀ r, C.data.toPhysicalNoiseData.data.presence r=∑ l, weight l*r l)
    (hrate : ∀ l, 0 < C.data.toPhysicalNoiseData.data.rate l ∧ C.data.toPhysicalNoiseData.data.rate l < 1)
 :
    (∀ i j, ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refDrift z t (.inl (i,j))/C.data.toPhysicalNoiseData.data.activity.ν=
      m*((1-C.data.toPhysicalNoiseData.data.β)*(∑ l, weight l*mindTrace (C.refState z t) j l)*
        (NeutralComparison.task p gap delay probe cue answer t i-
          ∑ l, mindRelation (C.refState z t) i l*C.refAct z l t)+
      C.data.toPhysicalNoiseData.data.β*C.refAct z i t*
        ((∑ l, weight l*mindTrace (C.refState z t) j l)-mindRelation (C.refState z t) i j))) ∧
    ∀ ell d : ℝ,
      SpacingReadCurve.activity p ell d=SpacingReadCurve.xp p*Real.exp (-d)*(1+Real.exp (-p-ell)) ∧
      (∀ l, SpacingReadCurve.trace (C.data.toPhysicalNoiseData.data.rate l) p ell d=
        (1-Real.exp (-C.data.toPhysicalNoiseData.data.rate l*p))/(3*(1-C.data.toPhysicalNoiseData.data.rate l))*Real.exp (-C.data.toPhysicalNoiseData.data.rate l*d)*
          (1+Real.exp (-C.data.toPhysicalNoiseData.data.rate l*(p+ell)))-
        C.data.toPhysicalNoiseData.data.rate l*SpacingReadCurve.xp p/(1-C.data.toPhysicalNoiseData.data.rate l)*Real.exp (-d)*(1+Real.exp (-p-ell))) ∧
      SpacingReadCurve.finiteCoefficient C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight ell d=
        SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight+(∑ l, SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight l*Real.exp (-C.data.toPhysicalNoiseData.data.rate l*ell))-
        SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight*Real.exp (-ell)-
        C.data.toPhysicalNoiseData.data.β*∑ l, weight l*(SpacingReadCurve.activity p ell d*
          SpacingReadCurve.trace (C.data.toPhysicalNoiseData.data.rate l) p ell d/(1+C.data.toPhysicalNoiseData.data.rate l)+
          C.data.toPhysicalNoiseData.data.rate l*(SpacingReadCurve.activity p ell d)^2/(2*(1+C.data.toPhysicalNoiseData.data.rate l))) := by
  refine ⟨fun i j ↦ NeutralComparison.linear_writer C z i j V
    (NeutralComparison.task p gap delay probe cue answer) m weight h_gain h_value h_attention h_acts h_drive h_units h_linear,?_⟩
  intro ell d
  exact ⟨SpacingReadCurve.endpoint p ell d,
    fun l ↦ SpacingReadCurve.trace_endpoint (hrate l).1.ne' (by linarith [(hrate l).2]) p ell d,
    SpacingReadCurve.finite_evaluate C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight hrate ell d⟩
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 12.36 clause 4; L42. P: C/z are the existing verified learning reference and draw; cue/answer,
p/gap/delay/probe/m, weight and V specify the neutral protocol and its bank.
E: h_gain, h_value, h_attention and h_acts explicitly hold all four parts;
h_acts is the two equal unit paired blocks and cue-only read, not actual act
feedback. h_drive is the neutral drive calibration, h_units activity units,
h_linear the positive linear presence mixture. The exact full II identity
in the conclusion uses all four holds and retains both prediction and binding
losses. The following computation is of its named leading coefficient;
it does not replace a finite-gain noisy path by that coefficient.
E: hrate and positive probe hprobe give the nonzero normalizer. SP10 retains carried activity and the cue-evoked relation contribution for every gap and delay offset. -/
theorem result_12_36_read_L42
    (C : LearningRun Ω N n T Λ J noise) (z : Ω) (cue answer : Fin N)
    (p gap delay probe m : ℝ) (weight : Λ → ℝ) (V : Fin N → Fin n → T → ℝ)
    (h_gain : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      currentGain C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t)=m)
    (h_value : ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ k, mindValue (C.refState z t) k=V k)
    (h_attention : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).mode t=0)
    (h_acts : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      (C.reference z).input t=NeutralComparison.task p gap delay probe cue answer t)
    (h_drive : ∀ u k, C.data.toPhysicalNoiseData.data.drive u 0 (V k)=u)
    (h_units : C.data.toPhysicalNoiseData.data.activity.ν=1)
    (h_linear : ∀ r, C.data.toPhysicalNoiseData.data.presence r=∑ l, weight l*r l)
    (hrate : ∀ l, C.data.toPhysicalNoiseData.data.rate l ≠ 0) (hprobe : 0 < probe)
 :
    (∀ i j, ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refDrift z t (.inl (i,j))/C.data.toPhysicalNoiseData.data.activity.ν=
      m*((1-C.data.toPhysicalNoiseData.data.β)*(∑ l, weight l*mindTrace (C.refState z t) j l)*
        (NeutralComparison.task p gap delay probe cue answer t i-
          ∑ l, mindRelation (C.refState z t) i l*C.refAct z l t)+
      C.data.toPhysicalNoiseData.data.β*C.refAct z i t*
        ((∑ l, weight l*mindTrace (C.refState z t) j l)-mindRelation (C.refState z t) i j))) ∧
    ∀ ell delta : ℝ,
      SpacingReadCurve.read p probe delta (SpacingSpectrum.coefficient C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight ell) ell/
        SpacingReadCurve.response probe=
      SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) (SpacingReadCurve.residual p probe delta)
        C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ell := by
  refine ⟨fun i j ↦ NeutralComparison.linear_writer C z i j V
    (NeutralComparison.task p gap delay probe cue answer) m weight h_gain h_value h_attention h_acts h_drive h_units h_linear,?_⟩
  intro ell delta
  exact SpacingReadCurve.normalize C.data.toPhysicalNoiseData.data.β p probe delta ell C.data.toPhysicalNoiseData.data.rate weight hrate
    (SpacingReadCurve.response_pos hprobe).ne' 
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
variable [Nonempty Λ]

/-- 12.36 clause 5; L42. P: C/z are the existing verified learning reference and draw; cue/answer,
p/gap/delay/probe/m, weight and V specify the neutral protocol and its bank.
E: h_gain, h_value, h_attention and h_acts explicitly hold all four parts;
h_acts is the two equal unit paired blocks and cue-only read, not actual act
feedback. h_drive is the neutral drive calibration, h_units activity units,
h_linear the positive linear presence mixture. The exact full II identity
in the conclusion uses all four holds and retains both prediction and binding
losses. The following computation is of its named leading coefficient;
it does not replace a finite-gain noisy path by that coefficient.
E: hb0/hb1, hp, hprobe, hrate and hweight are the positive slow-mixture domain; Λ is nonempty. For every delay offset, a strict unique interior global best gap exists exactly under SP11. No root or optimizer is assumed. -/
theorem result_12_36_interior_L42
    (C : LearningRun Ω N n T Λ J noise) (z : Ω) (cue answer : Fin N)
    (p gap delay probe m : ℝ) (weight : Λ → ℝ) (V : Fin N → Fin n → T → ℝ)
    (h_gain : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      currentGain C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t)=m)
    (h_value : ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ k, mindValue (C.refState z t) k=V k)
    (h_attention : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).mode t=0)
    (h_acts : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      (C.reference z).input t=NeutralComparison.task p gap delay probe cue answer t)
    (h_drive : ∀ u k, C.data.toPhysicalNoiseData.data.drive u 0 (V k)=u)
    (h_units : C.data.toPhysicalNoiseData.data.activity.ν=1)
    (h_linear : ∀ r, C.data.toPhysicalNoiseData.data.presence r=∑ l, weight l*r l)
    (hb0 : 0 ≤ C.data.toPhysicalNoiseData.data.β) (hb1 : C.data.toPhysicalNoiseData.data.β < 1)
    (hp : 0 < p) (hprobe : 0 < probe)
    (hrate : ∀ l, 0 < C.data.toPhysicalNoiseData.data.rate l ∧ C.data.toPhysicalNoiseData.data.rate l < 1)
    (hweight : ∀ l, 0 < weight l)
 :
    (∀ i j, ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refDrift z t (.inl (i,j))/C.data.toPhysicalNoiseData.data.activity.ν=
      m*((1-C.data.toPhysicalNoiseData.data.β)*(∑ l, weight l*mindTrace (C.refState z t) j l)*
        (NeutralComparison.task p gap delay probe cue answer t i-
          ∑ l, mindRelation (C.refState z t) i l*C.refAct z l t)+
      C.data.toPhysicalNoiseData.data.β*C.refAct z i t*
        ((∑ l, weight l*mindTrace (C.refState z t) j l)-mindRelation (C.refState z t) i j))) ∧
    0 < SpacingReadCurve.response probe ∧
    ∀ delta : ℝ,
      (∃ ell : ℝ, 0 < ell ∧ ∀ x : ℝ, 0 ≤ x → x ≠ ell →
        SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) (SpacingReadCurve.residual p probe delta) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) x <
        SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) (SpacingReadCurve.residual p probe delta) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ell) ↔
      (∑ l, C.data.toPhysicalNoiseData.data.rate l*SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight l < SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight-SpacingReadCurve.residual p probe delta) := by
  refine ⟨fun i j ↦ NeutralComparison.linear_writer C z i j V
    (NeutralComparison.task p gap delay probe cue answer) m weight h_gain h_value h_attention h_acts h_drive h_units h_linear,SpacingReadCurve.response_pos hprobe,?_⟩
  intro delta
  exact SpacingPeak.interior_iff C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) hrate
    (SpacingSpectrum.positive_slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight hb0 hb1 hp hrate hweight)
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
variable [Nonempty Λ]

/-- 12.36 clause 6; L42. P: C/z are the existing verified learning reference and draw; cue/answer,
p/gap/delay/probe/m, weight and V specify the neutral protocol and its bank.
E: h_gain, h_value, h_attention and h_acts explicitly hold all four parts;
h_acts is the two equal unit paired blocks and cue-only read, not actual act
feedback. h_drive is the neutral drive calibration, h_units activity units,
h_linear the positive linear presence mixture. The exact full II identity
in the conclusion uses all four holds and retains both prediction and binding
losses. The following computation is of its named leading coefficient;
it does not replace a finite-gain noisy path by that coefficient.
E: the same positive slow-mixture domain; boundary is the failure of SP11 at the declared offset delta. Every positive gap is strictly worse than zero, including equality at the boundary. -/
theorem result_12_36_zero_L42
    (C : LearningRun Ω N n T Λ J noise) (z : Ω) (cue answer : Fin N)
    (p gap delay probe m : ℝ) (weight : Λ → ℝ) (V : Fin N → Fin n → T → ℝ)
    (h_gain : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      currentGain C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t)=m)
    (h_value : ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ k, mindValue (C.refState z t) k=V k)
    (h_attention : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).mode t=0)
    (h_acts : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      (C.reference z).input t=NeutralComparison.task p gap delay probe cue answer t)
    (h_drive : ∀ u k, C.data.toPhysicalNoiseData.data.drive u 0 (V k)=u)
    (h_units : C.data.toPhysicalNoiseData.data.activity.ν=1)
    (h_linear : ∀ r, C.data.toPhysicalNoiseData.data.presence r=∑ l, weight l*r l)
    (hb0 : 0 ≤ C.data.toPhysicalNoiseData.data.β) (hb1 : C.data.toPhysicalNoiseData.data.β < 1)
    (hp : 0 < p) (hprobe : 0 < probe)
    (hrate : ∀ l, 0 < C.data.toPhysicalNoiseData.data.rate l ∧ C.data.toPhysicalNoiseData.data.rate l < 1)
    (hweight : ∀ l, 0 < weight l)
    (delta : ℝ)
    (boundary : SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight-SpacingReadCurve.residual p probe delta ≤ ∑ l, C.data.toPhysicalNoiseData.data.rate l*SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight l)
 :
    (∀ i j, ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refDrift z t (.inl (i,j))/C.data.toPhysicalNoiseData.data.activity.ν=
      m*((1-C.data.toPhysicalNoiseData.data.β)*(∑ l, weight l*mindTrace (C.refState z t) j l)*
        (NeutralComparison.task p gap delay probe cue answer t i-
          ∑ l, mindRelation (C.refState z t) i l*C.refAct z l t)+
      C.data.toPhysicalNoiseData.data.β*C.refAct z i t*
        ((∑ l, weight l*mindTrace (C.refState z t) j l)-mindRelation (C.refState z t) i j))) ∧
    0 < SpacingReadCurve.response probe ∧
    ∀ x : ℝ, 0 < x →
      SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) (SpacingReadCurve.residual p probe delta) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) x <
      SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) (SpacingReadCurve.residual p probe delta) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) 0 := by
  refine ⟨fun i j ↦ NeutralComparison.linear_writer C z i j V
    (NeutralComparison.task p gap delay probe cue answer) m weight h_gain h_value h_attention h_acts h_drive h_units h_linear,SpacingReadCurve.response_pos hprobe,?_⟩
  exact SpacingPeak.zero_peak C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) hrate
    (SpacingSpectrum.positive_slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight hb0 hb1 hp hrate hweight) boundary
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
variable [Nonempty Λ]

/-- 12.36 clause 7; L42. P: C/z are the existing verified learning reference and draw; cue/answer,
p/gap/delay/probe/m, weight and V specify the neutral protocol and its bank.
E: h_gain, h_value, h_attention and h_acts explicitly hold all four parts;
h_acts is the two equal unit paired blocks and cue-only read, not actual act
feedback. h_drive is the neutral drive calibration, h_units activity units,
h_linear the positive linear presence mixture. The exact full II identity
in the conclusion uses all four holds and retains both prediction and binding
losses. The following computation is of its named leading coefficient;
it does not replace a finite-gain noisy path by that coefficient.
E: the positive mixture domain, hdelay orders two offsets at the same finite gain, and interior is SP11 at the earlier offset. Both maxima are constructed, proved globally unique, then strictly ordered; no maximizing gap is a premise. -/
theorem result_12_36_later_L42
    (C : LearningRun Ω N n T Λ J noise) (z : Ω) (cue answer : Fin N)
    (p gap delay probe m : ℝ) (weight : Λ → ℝ) (V : Fin N → Fin n → T → ℝ)
    (h_gain : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      currentGain C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t)=m)
    (h_value : ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ k, mindValue (C.refState z t) k=V k)
    (h_attention : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).mode t=0)
    (h_acts : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      (C.reference z).input t=NeutralComparison.task p gap delay probe cue answer t)
    (h_drive : ∀ u k, C.data.toPhysicalNoiseData.data.drive u 0 (V k)=u)
    (h_units : C.data.toPhysicalNoiseData.data.activity.ν=1)
    (h_linear : ∀ r, C.data.toPhysicalNoiseData.data.presence r=∑ l, weight l*r l)
    (hb0 : 0 ≤ C.data.toPhysicalNoiseData.data.β) (hb1 : C.data.toPhysicalNoiseData.data.β < 1)
    (hp : 0 < p) (hprobe : 0 < probe)
    (hrate : ∀ l, 0 < C.data.toPhysicalNoiseData.data.rate l ∧ C.data.toPhysicalNoiseData.data.rate l < 1)
    (hweight : ∀ l, 0 < weight l)
    (delta1 delta2 : ℝ) (hdelay : delta1 < delta2)
    (interior : ∑ l, C.data.toPhysicalNoiseData.data.rate l*SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight l < SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight-(SpacingReadCurve.xp p*Real.exp (-(p+probe))/SpacingReadCurve.response probe)*Real.exp (-delta1))
 :
    (∀ i j, ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refDrift z t (.inl (i,j))/C.data.toPhysicalNoiseData.data.activity.ν=
      m*((1-C.data.toPhysicalNoiseData.data.β)*(∑ l, weight l*mindTrace (C.refState z t) j l)*
        (NeutralComparison.task p gap delay probe cue answer t i-
          ∑ l, mindRelation (C.refState z t) i l*C.refAct z l t)+
      C.data.toPhysicalNoiseData.data.β*C.refAct z i t*
        ((∑ l, weight l*mindTrace (C.refState z t) j l)-mindRelation (C.refState z t) i j))) ∧
    ∃ ell1 ell2 : ℝ, 0 < ell1 ∧ ell1 < ell2 ∧
      SpacingPeak.balance (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ((SpacingReadCurve.xp p*Real.exp (-(p+probe))/SpacingReadCurve.response probe)*Real.exp (-delta1)) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ell1=0 ∧
      SpacingPeak.balance (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ((SpacingReadCurve.xp p*Real.exp (-(p+probe))/SpacingReadCurve.response probe)*Real.exp (-delta2)) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ell2=0 ∧
      (∀ x : ℝ, 0 ≤ x → x ≠ ell1 →
        SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ((SpacingReadCurve.xp p*Real.exp (-(p+probe))/SpacingReadCurve.response probe)*Real.exp (-delta1)) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) x <
        SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ((SpacingReadCurve.xp p*Real.exp (-(p+probe))/SpacingReadCurve.response probe)*Real.exp (-delta1)) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ell1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≠ ell2 →
        SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ((SpacingReadCurve.xp p*Real.exp (-(p+probe))/SpacingReadCurve.response probe)*Real.exp (-delta2)) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) x <
        SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ((SpacingReadCurve.xp p*Real.exp (-(p+probe))/SpacingReadCurve.response probe)*Real.exp (-delta2)) C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) ell2) := by
  refine ⟨fun i j ↦ NeutralComparison.linear_writer C z i j V
    (NeutralComparison.task p gap delay probe cue answer) m weight h_gain h_value h_attention h_acts h_drive h_units h_linear,?_⟩
  exact SpacingPeak.later_maxima C.data.toPhysicalNoiseData.data.rate (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) hrate
    (SpacingSpectrum.positive_slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight hb0 hb1 hp hrate hweight)
    (div_pos (mul_pos (SpacingReadCurve.xp_pos hp) (Real.exp_pos _))
      (SpacingReadCurve.response_pos hprobe)) hdelay interior
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise2 : NoiseCase Ω (CoordinateIndex (Fin N) n T (Fin 2)) J}

/-- 12.36 clause 8, SP12; L42. P: C/z are the existing verified learning reference and draw; cue/answer,
p/gap/delay/probe/m, weight and V specify the neutral protocol and its bank.
E: h_gain, h_value, h_attention and h_acts explicitly hold all four parts;
h_acts is the two equal unit paired blocks and cue-only read, not actual act
feedback. h_drive is the neutral drive calibration, h_units activity units,
h_linear the positive linear presence mixture. The exact full II identity
in the conclusion uses all four holds and retains both prediction and binding
losses. The following computation is of its named leading coefficient;
it does not replace a finite-gain noisy path by that coefficient.
E: hp/hprobe, hb0/hb1 and hweight give positive coefficients; h_rates are
exactly 1/3 and 2/3; interior is SP11. The quadratic is solved and the
positive logarithmic root proved globally best. No root is supplied. -/
theorem result_12_36_two_rates_L42
    (C : LearningRun Ω N n T (Fin 2) J noise2) (z : Ω) (cue answer : Fin N)
    (p gap delay probe m : ℝ) (weight : Fin 2 → ℝ) (V : Fin N → Fin n → T → ℝ)
    (h_gain : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      currentGain C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t)=m)
    (h_value : ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ k, mindValue (C.refState z t) k=V k)
    (h_attention : ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.reference z).mode t=0)
    (h_acts : ∀ t ∈ Icc 0 (C.horizon : ℝ),
      (C.reference z).input t=NeutralComparison.task p gap delay probe cue answer t)
    (h_drive : ∀ u k, C.data.toPhysicalNoiseData.data.drive u 0 (V k)=u)
    (h_units : C.data.toPhysicalNoiseData.data.activity.ν=1)
    (h_linear : ∀ r, C.data.toPhysicalNoiseData.data.presence r=∑ l, weight l*r l)
    (hb0 : 0 ≤ C.data.toPhysicalNoiseData.data.β) (hb1 : C.data.toPhysicalNoiseData.data.β < 1) (hp : 0 < p) (hprobe : 0 < probe)
    (h_rates : ∀ l, C.data.toPhysicalNoiseData.data.rate l=(![1/3,2/3] : Fin 2 → ℝ) l)
    (hweight : ∀ l, 0 < weight l) (delta : ℝ)
    (interior : (SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight 0)/3+2*(SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight 1)/3 < SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight-SpacingReadCurve.residual p probe delta) :
    (∀ i j, ∀ t ∈ Icc 0 (C.horizon : ℝ), C.refDrift z t (.inl (i,j))/C.data.toPhysicalNoiseData.data.activity.ν=
      m*((1-C.data.toPhysicalNoiseData.data.β)*(∑ l, weight l*mindTrace (C.refState z t) j l)*
        (NeutralComparison.task p gap delay probe cue answer t i-
          ∑ l, mindRelation (C.refState z t) i l*C.refAct z l t)+
      C.data.toPhysicalNoiseData.data.β*C.refAct z i t*
        ((∑ l, weight l*mindTrace (C.refState z t) j l)-mindRelation (C.refState z t) i j))) ∧
    0 < SpacingReadCurve.response probe ∧
    (let A1 := SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight 0
     let A2 := SpacingSpectrum.slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight 1
     let Cgap := SpacingSpectrum.fast C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight-SpacingReadCurve.residual p probe delta
     let rates : Fin 2 → ℝ := ![1/3,2/3]
     let coeff : Fin 2 → ℝ := ![A1,A2]
     0 < SpacingTwoRates.peak A1 A2 Cgap ∧
     SpacingPeak.balance (Cgap+SpacingReadCurve.residual p probe delta)
       (SpacingReadCurve.residual p probe delta) rates coeff (SpacingTwoRates.peak A1 A2 Cgap)=0 ∧
     ∀ x : ℝ, 0 ≤ x → x ≠ SpacingTwoRates.peak A1 A2 Cgap →
       SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (Cgap+SpacingReadCurve.residual p probe delta)
         (SpacingReadCurve.residual p probe delta) rates coeff x <
       SpacingPeak.score (SpacingSpectrum.base C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight) p (Cgap+SpacingReadCurve.residual p probe delta)
         (SpacingReadCurve.residual p probe delta) rates coeff (SpacingTwoRates.peak A1 A2 Cgap)) := by
  refine ⟨fun i j ↦ NeutralComparison.linear_writer C z i j V
    (NeutralComparison.task p gap delay probe cue answer) m weight h_gain h_value h_attention h_acts h_drive h_units h_linear,SpacingReadCurve.response_pos hprobe,?_⟩
  have hr : ∀ l, 0 < C.data.toPhysicalNoiseData.data.rate l ∧ C.data.toPhysicalNoiseData.data.rate l < 1 := by
    intro l
    rw [h_rates l]
    fin_cases l <;> norm_num
  have ha := SpacingSpectrum.positive_slow C.data.toPhysicalNoiseData.data.β p C.data.toPhysicalNoiseData.data.rate weight hb0 hb1 hp hr hweight
  exact SpacingTwoRates.explicit (ha 0) (ha 1) interior
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 12.36 clause 1; L42. P: C is any admitted learning application on its
own state-dependent noise; cue/answer, p/gap/delay/probe/m/delta, weight and
V specify the equal paired-input protocol, finite delay and read. slot/wait
specify the answer slot and its bracket. E: hC/hu close the original corridor;
h_gain, h_value, h_attention and h_acts are the FOUR explicitly named neutral
REFERENCE holds, used in the exact II identity. h_drive/h_units/h_linear are
the neutral drive, time and linear-presence calibrations. h_start/hp/hwp/hH
locate the finite probe; hrate and hprobe give the computed normalizer.
entering and forcing are SP2044.3's primitive entering-state and COMPLETE
probe-target enclosures; heT is their allowance domain. read_bound tests
the entire physical read function, so values remain charged. only and release
are the sole-answer and eligibility conditions. before/winner are margins
on the EVALUATED leading curve, not an observed event or unknown score.
The theorem derives the full score allowance, next native answer, its
probability, and SP10's endpoint identification, while retaining both
prediction and binding losses. No SP17 error or native chance is assumed.
This is a conditional finite certificate, not SP2044.3's worked example. -/
theorem result_12_36_native_L42
    (C : StateLearning Ω N n T Λ J) (hC : C.Contained) (hu : C.control.εu=0)
    (cue answer : Fin N) (slot : ℕ) (p gap delay probe m delta wait : ℝ)
    (weight : Λ → ℝ) (V : Fin N → Fin n → T → ℝ)
    (h_gain : ∀ z t, t ∈ Icc 0 (C.horizon : ℝ) →
      currentGain C.run.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.run.refState z t)=m)
    (h_value : ∀ z t, t ∈ Icc 0 (C.horizon : ℝ) → ∀ k, mindValue (C.run.refState z t) k=V k)
    (h_attention : ∀ z t, t ∈ Icc 0 (C.horizon : ℝ) → (C.reference z).mode t=0)
    (h_acts : ∀ z t, t ∈ Icc 0 (C.horizon : ℝ) →
      (C.reference z).input t=NeutralComparison.task p gap delay probe cue answer t)
    (h_drive : ∀ u k, C.run.data.toPhysicalNoiseData.data.drive u 0 (V k)=u)
    (h_units : C.run.data.toPhysicalNoiseData.data.activity.ν=1)
    (h_linear : ∀ r, C.run.data.toPhysicalNoiseData.data.presence r=∑ l, weight l*r l)
    (h_start : 0 ≤ 2*p+gap+delay) (hp : 0 ≤ wait) (hwp : wait ≤ probe)
    (hH : 2*p+gap+delay+probe ≤ C.horizon) (hprobe : 0 < probe)
    (hrate : ∀ l, C.run.data.toPhysicalNoiseData.data.rate l ≠ 0)
    {e0 eT eO : ℝ} (heT : 0 ≤ eT)
    (entering : ∀ z, |C.run.refAct z answer (2*p+gap+delay)-
      m*SpacingReadCurve.xp p*Real.exp (-delta)*(1+Real.exp (-p-gap))| ≤ e0)
    (forcing : ∀ z, ∀ s ∈ Ioc (2*p+gap+delay) (2*p+gap+delay+probe),
      |(C.reference z).target answer s-m*
        SpacingSpectrum.coefficient C.run.data.toPhysicalNoiseData.data.β p
          C.run.data.toPhysicalNoiseData.data.rate weight gap*
          (1-Real.exp (-(s-(2*p+gap+delay))))/4| ≤ eT)
    (read_bound : ∀ y : PhysicalState N n T Λ,
      |C.run.data.reads.output (physicalReadState answer y)-mindActivity y.val answer| ≤ eO)
    (only : ∀ j, C.run.data.reads.outputs j=true ↔ j=answer)
    (release : ∀ z ∈ C.run.good, 2*p+gap+delay ≤ (C.run.schedule z).release slot ∧
      (C.run.schedule z).release slot ≤ 2*p+gap+delay+probe)
    (before : ∀ t ∈ Ico 0 wait,
      m*SpacingReadCurve.read p t delta
        (SpacingSpectrum.coefficient C.run.data.toPhysicalNoiseData.data.β p
          C.run.data.toPhysicalNoiseData.data.rate weight gap) gap+(e0+eT+eO) <
            C.run.data.reads.actionBar-C.run.error)
    (winner : C.run.data.reads.actionBar+C.run.error+(e0+eT+eO) ≤
      m*SpacingReadCurve.read p probe delta
        (SpacingSpectrum.coefficient C.run.data.toPhysicalNoiseData.data.β p
          C.run.data.toPhysicalNoiseData.data.rate weight gap) gap) :
    (∀ z i j, ∀ t ∈ Icc 0 (C.horizon : ℝ), C.run.refDrift z t (.inl (i,j))/C.run.data.toPhysicalNoiseData.data.activity.ν=
      m*((1-C.run.data.toPhysicalNoiseData.data.β)*(∑ l, weight l*mindTrace (C.run.refState z t) j l)*
        (NeutralComparison.task p gap delay probe cue answer t i-
          ∑ l, mindRelation (C.run.refState z t) i l*C.run.refAct z l t)+
      C.run.data.toPhysicalNoiseData.data.β*C.run.refAct z i t*
        ((∑ l, weight l*mindTrace (C.run.refState z t) j l)-mindRelation (C.run.refState z t) i j))) ∧
    (SpacingReadCurve.read p probe delta
        (SpacingSpectrum.coefficient C.run.data.toPhysicalNoiseData.data.β p
          C.run.data.toPhysicalNoiseData.data.rate weight gap) gap/SpacingReadCurve.response probe=
      SpacingPeak.score (SpacingSpectrum.base C.run.data.toPhysicalNoiseData.data.β p
        C.run.data.toPhysicalNoiseData.data.rate weight) p
        (SpacingSpectrum.fast C.run.data.toPhysicalNoiseData.data.β p
          C.run.data.toPhysicalNoiseData.data.rate weight) (SpacingReadCurve.residual p probe delta)
        C.run.data.toPhysicalNoiseData.data.rate
        (SpacingSpectrum.slow C.run.data.toPhysicalNoiseData.data.β p
          C.run.data.toPhysicalNoiseData.data.rate weight) gap) ∧
    MeasurableSet C.run.good ∧
    1-C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    (∀ z ∈ C.run.good, ∀ t ∈ Icc 0 probe,
      |learningScoreActual C.run.data.toPhysicalNoiseData C.run.data.reads.output z answer
        (2*p+gap+delay+t)-m*SpacingReadCurve.read p t delta
          (SpacingSpectrum.coefficient C.run.data.toPhysicalNoiseData.data.β p
            C.run.data.toPhysicalNoiseData.data.rate weight gap) gap| ≤
        e0+eT+C.run.control.error+eO) ∧
    C.run.good ⊆ C.run.act slot answer (2*p+gap+delay+wait) (2*p+gap+delay+probe) ∧
    1-C.run.control.failure ≤ C.run.data.μ.real
      (C.run.act slot answer (2*p+gap+delay+wait) (2*p+gap+delay+probe)) := by
  refine ⟨fun z i j ↦ NeutralComparison.linear_writer C.run z i j V
    (NeutralComparison.task p gap delay probe cue answer) m weight (h_gain z) (h_value z)
    (h_attention z) (h_acts z) h_drive h_units h_linear,SpacingReadCurve.normalize _ _ _ _ _ _ _ hrate
      (SpacingReadCurve.response_pos hprobe).ne',?_⟩
  exact SpacingTransfer.native_window C hC hu answer slot h_start hp hwp hH h_units heT
    entering forcing read_bound only release before winner
end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω A : Type*} [MeasurableSpace Ω]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

section
open SequenceRead

/-- 12.31 clauses 1; L43. P: E, z, H, label, center, radius, phase, coeff, original, efficiency,
range, K are the primitive application, comparison data and read; dimensions, finite spectra,
source and probability structures are primitive. E: hr, hl, hH, hout, before, winner, rivals,
initial, next, horiginal, hrange, hscore. hr/hl/hH/hout are the window and output domains.
before/winner/rivals are the complete carried-opportunity margins, permitting qualified-score
ties resolved by native priority, and initial/next are the entry calendar bounds, not observed
acts or releases. horiginal is the original-learning denominator domain; hrange places the
complete duration enclosure in the used score branch; hscore is its fixed-error scoring
calibration, with no condition outside that branch. coeff selects precisely the counted
intervals (criterion recitations are excluded). For every admitted state-dependent experiment
family and every draw, all correct native marks and their actual release recursion are derived.
The selected endpoint durations, fixed-original savings and fixed-error efficiency improve
whenever the complete reference time gap pays both endpoint bills. All four parts and all rivals
remain in the full scores. -/
@[clause "12.31" 1]
theorem result_12_31_sequence_L43 (E : A → StateExperiment Ω N n T Λ J) (z : Ω) (H : ℝ) {K : ℕ}
    (label : A → Fin K → Fin N) (center radius phase coeff : A → Fin K → ℝ)
    (hr : ∀ a q, 0 ≤ radius a q)
    (hl : ∀ a q, 0 ≤ center a q-radius a q) (hH : ∀ a q, center a q+radius a q ≤ H)
    (hout : ∀ a q, ((E a).data.toPhysicalNoiseData.globalData z).reads.outputs (label a q)=true)
    (before : ∀ a q t, phase a q ≤ t → t < center a q-radius a q →
      ∀ j, ((E a).data.toPhysicalNoiseData.globalData z).reads.outputs j=true → PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t j < ((E a).data.toPhysicalNoiseData.globalData z).reads.actionBar)
    (winner : ∀ a q, ((E a).data.toPhysicalNoiseData.globalData z).reads.actionBar ≤ PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) (center a q+radius a q) (label a q))
    (rivals : ∀ a q, ∀ t ∈ Icc (center a q-radius a q) (center a q+radius a q), ∀ j,
      j ≠ label a q → ((E a).data.toPhysicalNoiseData.globalData z).reads.outputs j=true →
      ((E a).data.toPhysicalNoiseData.globalData z).reads.actionBar ≤ PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t j →
      PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t j ≤ PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t (label a q) ∧
      (PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t j=PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t (label a q) → label a q ≤ j))
    (initial : ∀ a (h : 0<K), phase a ⟨0,h⟩ ≤ 0)
    (next : ∀ a (q : Fin K) (h : q.val+1<K),
      phase a ⟨q.val+1,h⟩ ≤ center a q-radius a q+((E a).data.toPhysicalNoiseData.globalData z).pause false ∧
      center a q+radius a q+((E a).data.toPhysicalNoiseData.globalData z).pause false ≤ center a ⟨q.val+1,h⟩+radius a ⟨q.val+1,h⟩)
    (original : ℝ) (horiginal : 0 < original) (efficiency : ℝ → ℝ) (range : Set ℝ)
    (hrange : ∀ a t, |t-(∑ q, coeff a q*center a q)| ≤ (∑ q, |coeff a q| * radius a q) → t ∈ range)
    (hscore : AntitoneOn efficiency range) :
    let time := fun a ↦ duration ((E a).data.toPhysicalNoiseData.globalData z) H (coeff a)
    let barTime := fun a ↦ ∑ q, coeff a q*center a q
    let error := fun a ↦ ∑ q, |coeff a q| * radius a q
    (∀ a q, ∃ t, ((((E a).data.toPhysicalNoiseData.globalData z).native H false).search q.val).event=some (t,label a q) ∧
      |t-center a q| ≤ radius a q) ∧
    (∀ a, |time a-barTime a| ≤ error a) ∧
    ∀ slow fast, error slow+error fast ≤ barTime slow-barTime fast →
      time fast ≤ time slow ∧ (1-time slow/original ≤ 1-time fast/original) ∧
      efficiency (time slow) ≤ efficiency (time fast) ∧
      (error slow+error fast < barTime slow-barTime fast →
        time fast < time slow ∧ 1-time slow/original < 1-time fast/original) := by
  exact SequenceRead.compare (fun a ↦ (E a).data.toPhysicalNoiseData.globalData z) H label center radius phase coeff hr hl hH hout before winner rivals initial next original horiginal efficiency range hrange hscore
end

section
open SequenceRead

/-- 12.34 clauses 1; L43. P: E, z, H, label, center, radius, phase, coeff, original, efficiency,
range, K are the primitive application, comparison data and read; dimensions, finite spectra,
source and probability structures are primitive. E: hr, hl, hH, hout, before, winner, rivals,
initial, next, horiginal, hrange, hscore. hr/hl/hH/hout are the window and output domains.
before/winner/rivals are the complete carried-opportunity margins, permitting qualified-score
ties resolved by native priority, and initial/next are the entry calendar bounds, not observed
acts or releases. horiginal is the original-learning denominator domain; hrange places the
complete duration enclosure in the used score branch; hscore is its fixed-error scoring
calibration, with no condition outside that branch. coeff selects precisely the counted
intervals (criterion recitations are excluded). For every admitted state-dependent experiment
family and every draw, all correct native marks and their actual release recursion are derived.
The selected endpoint durations, fixed-original savings and fixed-error efficiency improve
whenever the complete reference time gap pays both endpoint bills. All four parts and all rivals
remain in the full scores. -/
@[clause "12.34" 1]
theorem result_12_34_sequence_L43 (E : A → StateExperiment Ω N n T Λ J) (z : Ω) (H : ℝ) {K : ℕ}
    (label : A → Fin K → Fin N) (center radius phase coeff : A → Fin K → ℝ)
    (hr : ∀ a q, 0 ≤ radius a q)
    (hl : ∀ a q, 0 ≤ center a q-radius a q) (hH : ∀ a q, center a q+radius a q ≤ H)
    (hout : ∀ a q, ((E a).data.toPhysicalNoiseData.globalData z).reads.outputs (label a q)=true)
    (before : ∀ a q t, phase a q ≤ t → t < center a q-radius a q →
      ∀ j, ((E a).data.toPhysicalNoiseData.globalData z).reads.outputs j=true → PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t j < ((E a).data.toPhysicalNoiseData.globalData z).reads.actionBar)
    (winner : ∀ a q, ((E a).data.toPhysicalNoiseData.globalData z).reads.actionBar ≤ PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) (center a q+radius a q) (label a q))
    (rivals : ∀ a q, ∀ t ∈ Icc (center a q-radius a q) (center a q+radius a q), ∀ j,
      j ≠ label a q → ((E a).data.toPhysicalNoiseData.globalData z).reads.outputs j=true →
      ((E a).data.toPhysicalNoiseData.globalData z).reads.actionBar ≤ PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t j →
      PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t j ≤ PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t (label a q) ∧
      (PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t j=PracticeSequence.score ((E a).data.toPhysicalNoiseData.globalData z) t (label a q) → label a q ≤ j))
    (initial : ∀ a (h : 0<K), phase a ⟨0,h⟩ ≤ 0)
    (next : ∀ a (q : Fin K) (h : q.val+1<K),
      phase a ⟨q.val+1,h⟩ ≤ center a q-radius a q+((E a).data.toPhysicalNoiseData.globalData z).pause false ∧
      center a q+radius a q+((E a).data.toPhysicalNoiseData.globalData z).pause false ≤ center a ⟨q.val+1,h⟩+radius a ⟨q.val+1,h⟩)
    (original : ℝ) (horiginal : 0 < original) (efficiency : ℝ → ℝ) (range : Set ℝ)
    (hrange : ∀ a t, |t-(∑ q, coeff a q*center a q)| ≤ (∑ q, |coeff a q| * radius a q) → t ∈ range)
    (hscore : AntitoneOn efficiency range) :
    let time := fun a ↦ duration ((E a).data.toPhysicalNoiseData.globalData z) H (coeff a)
    let barTime := fun a ↦ ∑ q, coeff a q*center a q
    let error := fun a ↦ ∑ q, |coeff a q| * radius a q
    (∀ a q, ∃ t, ((((E a).data.toPhysicalNoiseData.globalData z).native H false).search q.val).event=some (t,label a q) ∧
      |t-center a q| ≤ radius a q) ∧
    (∀ a, |time a-barTime a| ≤ error a) ∧
    ∀ slow fast, error slow+error fast ≤ barTime slow-barTime fast →
      time fast ≤ time slow ∧ (1-time slow/original ≤ 1-time fast/original) ∧
      efficiency (time slow) ≤ efficiency (time fast) ∧
      (error slow+error fast < barTime slow-barTime fast →
        time fast < time slow ∧ 1-time slow/original < 1-time fast/original) := by
  exact SequenceRead.compare (fun a ↦ (E a).data.toPhysicalNoiseData.globalData z) H label center radius phase coeff hr hl hH hout before winner rivals initial next original horiginal efficiency range hrange hscore
end

section
open EvaluatedPractice

/-- 12.31 clauses 3, 4, 5; L43. P: omega, rate, zi, z0, zb, zp, zc are the primitive application,
comparison data and read; dimensions, finite spectra, source and probability structures are
primitive. E: ho, hr, h0, hbp, hpc, hc. ho/hr are the positive scalar training/intervening
clocks; h0/hbp/hpc/hc are paragraph 3's retained-level and criterion domain. This is the
explicitly held-pattern scalar, intervening-writing and criterion-calibration corner. The full
II reduction is stated separately by result_12_31_row_clock_L43. Evaluates LI1.4 for the whole
nonnegative delay family: original time is positive, each relearning criterion is first hit at
the displayed logarithmic time, savings has the exact size, negative derivative and positive
second derivative, and is strictly decreasing and strictly convex. -/
@[clause "12.31" 3 4 5]
theorem result_12_31_corner_L43 {omega rate zi z0 zb zp zc : ℝ} (ho : 0 < omega) (hr : 0 < rate)
    (h0 : z0 ≤ zb) (hbp : zb < zp) (hpc : zp ≤ zc) (hc : zc < zi) :
    let b := (zb-z0)/(zi-z0)
    let p := (zp-zb)/(zi-z0)
    let K := Real.log ((zi-z0)/(zi-zc))
    let z := fun d ↦ zb+(zp-zb)*Real.exp (-rate*d)
    let original := (1/omega)*K
    let relearn := fun d ↦ (1/omega)*Real.log ((zi-z d)/(zi-zc))
    0 < original ∧
    (∀ d ∈ Ici (0:ℝ), 0 ≤ relearn d ∧
      zi+(z d-zi)*Real.exp (-omega*relearn d)=zc ∧
      (∀ t, 0 ≤ t → t < relearn d → zi+(z d-zi)*Real.exp (-omega*t) < zc) ∧
      1-relearn d/original=LogarithmicPractice.curve K b p rate d) ∧
    (∀ d ∈ Ici (0:ℝ), HasDerivAt (LogarithmicPractice.curve K b p rate)
        (LogarithmicPractice.first K b p rate d) d ∧
      HasDerivAt (LogarithmicPractice.first K b p rate)
        (LogarithmicPractice.second K b p rate d) d ∧
      LogarithmicPractice.first K b p rate d < 0 ∧
      0 < LogarithmicPractice.second K b p rate d) ∧
    StrictAntiOn (LogarithmicPractice.curve K b p rate) (Ici 0) ∧
    StrictConvexOn ℝ (Ici 0) (LogarithmicPractice.curve K b p rate) := by
  exact EvaluatedPractice.savings ho hr h0 hbp hpc hc
end

section
open PracticeCorners

/-- 12.31 comparison bridge; L43. P: R, i, j, C, x, e, m, z, d, H, t are the primitive application,
comparison data and read; dimensions, finite spectra, source and probability structures are
primitive. E: ht, hH, hCj, h_presence, h_activity, h_drive, h_gain, h_projection, h_rate.
ht/hH/hCj give the coordinate and interval domain.
h_presence/h_activity/h_drive/h_gain/h_projection are exactly the named held-pattern reference
holds. h_rate is its nonzero clock domain. Derives the scalar comparison clock from a full
verified II row, retaining prediction and binding loss. This entry-level bridge is restricted to
the named projection corner; it is not a moving-mind assertion. -/
@[clause "12.31"]
theorem result_12_31_row_clock_L43 {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i j : Fin N) (C x : Fin N → ℝ)
    (e m : ℝ) (z : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hCj : C j ≠ 0)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ k, d.presence (mindTrace (R.realPath w).val k)=C k)
    (h_activity : ∀ w ∈ Icc 0 t, ∀ k, mindActivity (R.realPath w).val k=x k)
    (h_drive : ∀ w ∈ Icc 0 t, d.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)=e)
    (h_gain : ∀ w ∈ Icc 0 t, currentGain d (R.input w) (R.realPath w).val=m)
    (h_projection : ∀ w ∈ Icc 0 t, ∀ k, mindRelation (R.realPath w).val i k=z w*C k)
    (h_rate : m*(d.β*x i+(1-d.β)*(∑ k, C k*x k)) ≠ 0) :
    let rate := m*(d.β*x i+(1-d.β)*(∑ k, C k*x k))
    let root := m*((1-d.β)*e+d.β*x i)/rate
    z t=root+(z 0-root)*Real.exp (-rate*t) := by
  exact PracticeCorners.scalar R i j C x e m z ht hH hCj h_presence h_activity h_drive h_gain h_projection h_rate
end

section
open PracticeCorners

/-- 12.34 comparison bridge; L43. P: R, i, j, C, x, e, m, z, d, H, t are the primitive application,
comparison data and read; dimensions, finite spectra, source and probability structures are
primitive. E: ht, hH, hCj, h_presence, h_activity, h_drive, h_gain, h_projection, h_rate.
ht/hH/hCj give the coordinate and interval domain.
h_presence/h_activity/h_drive/h_gain/h_projection are exactly the named held-pattern reference
holds. h_rate is its nonzero clock domain. Derives the scalar comparison clock from a full
verified II row, retaining prediction and binding loss. This entry-level bridge is restricted to
the named projection corner; it is not a moving-mind assertion. -/
@[clause "12.34"]
theorem result_12_34_row_clock_L43 {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i j : Fin N) (C x : Fin N → ℝ)
    (e m : ℝ) (z : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hCj : C j ≠ 0)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ k, d.presence (mindTrace (R.realPath w).val k)=C k)
    (h_activity : ∀ w ∈ Icc 0 t, ∀ k, mindActivity (R.realPath w).val k=x k)
    (h_drive : ∀ w ∈ Icc 0 t, d.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)=e)
    (h_gain : ∀ w ∈ Icc 0 t, currentGain d (R.input w) (R.realPath w).val=m)
    (h_projection : ∀ w ∈ Icc 0 t, ∀ k, mindRelation (R.realPath w).val i k=z w*C k)
    (h_rate : m*(d.β*x i+(1-d.β)*(∑ k, C k*x k)) ≠ 0) :
    let rate := m*(d.β*x i+(1-d.β)*(∑ k, C k*x k))
    let root := m*((1-d.β)*e+d.β*x i)/rate
    z t=root+(z 0-root)*Real.exp (-rate*t) := by
  exact PracticeCorners.scalar R i j C x e m z ht hH hCj h_presence h_activity h_drive h_gain h_projection h_rate
end

section
open PracticeCorners

/-- 12.32 comparison bridge; L43. P: R, i, j, C, x, e, m, z, d, H, t are the primitive application,
comparison data and read; dimensions, finite spectra, source and probability structures are
primitive. E: ht, hH, hCj, h_presence, h_activity, h_drive, h_gain, h_projection, h_rate.
ht/hH/hCj give the coordinate and interval domain.
h_presence/h_activity/h_drive/h_gain/h_projection are exactly the named held-pattern reference
holds. h_rate is its nonzero clock domain. Derives the scalar comparison clock from a full
verified II row, retaining prediction and binding loss. This entry-level bridge is restricted to
the named projection corner; it is not a moving-mind assertion. -/
@[clause "12.32"]
theorem result_12_32_row_clock_L43 {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i j : Fin N) (C x : Fin N → ℝ)
    (e m : ℝ) (z : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hCj : C j ≠ 0)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ k, d.presence (mindTrace (R.realPath w).val k)=C k)
    (h_activity : ∀ w ∈ Icc 0 t, ∀ k, mindActivity (R.realPath w).val k=x k)
    (h_drive : ∀ w ∈ Icc 0 t, d.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)=e)
    (h_gain : ∀ w ∈ Icc 0 t, currentGain d (R.input w) (R.realPath w).val=m)
    (h_projection : ∀ w ∈ Icc 0 t, ∀ k, mindRelation (R.realPath w).val i k=z w*C k)
    (h_rate : m*(d.β*x i+(1-d.β)*(∑ k, C k*x k)) ≠ 0) :
    let rate := m*(d.β*x i+(1-d.β)*(∑ k, C k*x k))
    let root := m*((1-d.β)*e+d.β*x i)/rate
    z t=root+(z 0-root)*Real.exp (-rate*t) := by
  exact PracticeCorners.scalar R i j C x e m z ht hH hCj h_presence h_activity h_drive h_gain h_projection h_rate
end

section
open SavingsTransfer
variable [Fintype A]

/-- 12.31 clauses 7, 8; L43. P: C, mu, label, center, radius, phase, coeff, extra, read, baseline, K
are the primitive application, comparison data and read; dimensions, finite spectra, source and
probability structures are primitive. E: hC, hu, hmu, hr, hp, hl, hH, hout, before, winner,
rivals, initial, next, calibrate, hbase, hden, htime. hC/hu are verified application corridor
closure. hmu identifies the common preparation measure. hr/hp/hl/hH/hout are domains;
before/winner/rivals are LI1.5's complete full-score enclosure margins. initial/next are
calendar enclosure bounds, from which releases are derived. calibrate is the external
counted-time discrepancy calibration; hbase/hden/htime are LI1.6's reference denominator and
time domain. Derives the joint good-event probability, own-noise statement, every native mark,
counted-time bill, positive ORIGINAL denominator and exact LI1.6 ratio error. Distinct finite
margins then transfer savings order and the weighted flattening gap. No independence is assumed
and all four parts continue. -/
@[clause "12.31" 7 8]
theorem result_12_31_finite_L43 (C : A → StateLearning Ω N n T Λ J)
    (hC : ∀ a, (C a).Contained) (hu : ∀ a, (C a).control.εu=0)
    (mu : Measure Ω) [IsProbabilityMeasure mu] (hmu : ∀ a, (C a).run.data.μ=mu)
    {K : ℕ} (label : A → Ω → Fin K → Fin N) (center : A → Ω → Fin K → ℝ)
    (radius phase coeff : A → Fin K → ℝ) (extra : A → ℝ)
    (read : A → Ω → ℝ) (baseline : A)
    (hr : ∀ a q, 0 ≤ radius a q) (hp : ∀ a q, 0 ≤ phase a q)
    (hl : ∀ a z q, 0 ≤ center a z q-radius a q)
    (hH : ∀ a z q, center a z q+radius a q ≤ (C a).horizon)
    (hout : ∀ a z q, (C a).run.data.reads.outputs (label a z q)=true)
    (before : ∀ a, ∀ z ∈ (C a).run.good, ∀ q j, (C a).run.data.reads.outputs j=true →
      ∀ t ∈ Ico (phase a q) (center a z q-radius a q),
      (C a).run.score z j t+(C a).run.error < (C a).run.data.reads.actionBar)
    (winner : ∀ a, ∀ z ∈ (C a).run.good, ∀ q, (C a).run.data.reads.actionBar+(C a).run.error ≤
      (C a).run.score z (label a z q) (center a z q+radius a q))
    (rivals : ∀ a, ∀ z ∈ (C a).run.good, ∀ q j, j ≠ label a z q →
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Icc (center a z q-radius a q) (center a z q+radius a q),
      (C a).run.score z j t+(C a).run.error < (C a).run.score z (label a z q) t-(C a).run.error)
    (initial : ∀ a (h : 0<K), phase a ⟨0,h⟩ ≤ 0)
    (next : ∀ a z (q : Fin K) (h : q.val+1<K),
      phase a ⟨q.val+1,h⟩ ≤ center a z q-radius a q+(C a).run.data.pause false ∧
      center a z q+radius a q+(C a).run.data.pause false ≤
        center a z ⟨q.val+1,h⟩+radius a ⟨q.val+1,h⟩)
    (calibrate : ∀ a z, |read a z-SavingsRead.time (C a) (coeff a) z| ≤ extra a)
    (hbase : ∀ z, 0 < referenceTime (coeff baseline) (center baseline z))
    (hden : ∀ z, budget (coeff baseline) (radius baseline) (extra baseline) <
      referenceTime (coeff baseline) (center baseline z))
    (htime : ∀ a z, 0 ≤ referenceTime (coeff a) (center a z)) :
    let good := ⋂ a, (C a).run.good
    let tb := fun a z ↦ referenceTime (coeff a) (center a z)
    let b := fun a ↦ budget (coeff a) (radius a) (extra a)
    let sav := fun a z ↦ 1-read a z/read baseline z
    let sb := fun a z ↦ 1-tb a z/tb baseline z
    let err := fun a z ↦ ratioBill (tb a z) (tb baseline z) (b a) (b baseline)
    MeasurableSet good ∧ 1-(∑ a, (C a).run.control.failure) ≤ mu.real good ∧
    (∀ a, ∀ᵐ z ∂mu, z ∈ (C a).run.good → (C a).experiment.OnOwnNoise z (C a).horizon) ∧
    ∀ z ∈ good,
      (∀ a q, ((C a).run.record q.val z).2=Sum.inl (label a z q)) ∧
      (∀ a, |read a z-tb a z| ≤ b a) ∧ 0 < read baseline z ∧
      (∀ a, |sav a z-sb a z| ≤ err a z) ∧
      (∀ a d, err a z+err d z < sb a z-sb d z → sav d z < sav a z) ∧
      (∀ a d e w, 0 ≤ w → w ≤ 1 →
        w*err a z+(1-w)*err e z+err d z < w*sb a z+(1-w)*sb e z-sb d z →
        sav d z < w*sav a z+(1-w)*sav e z) := by
  exact SavingsTransfer.finite C hC hu mu hmu label center radius phase coeff extra read baseline hr hp hl hH hout before winner rivals initial next calibrate hbase hden htime
end

section
open EvaluatedPractice

/-- 12.34 clauses 2, 3, 4; L43. P: threshold, nu, target, start, limit, z, rate are the primitive
application, comparison data and read; dimensions, finite spectra, source and probability
structures are primitive. E: hn, hz, hz1, hr, hlimit, calibration, interior. hn/hz/hz1/hr/hlimit
are the comparison rate and interior-crossing domains. calibration is precisely the stated
single-deficit calibration; interior excludes qualification at release. The full II clock and
verified I query are derived by the entry-level bridges. Derives LI2.1 first crossing, LI2.2's
exact shortfall, its negative derivative and positive second derivative and strict
decrease/convexity for every nonnegative practice count. This is the named held-pattern,
held-query, single-deficit comparison, not a universal practice curve. -/
@[clause "12.34" 2 3 4]
theorem result_12_34_corner_L43 {nu target start limit z rate : ℝ} (threshold : ℝ → ℝ)
    (hn : 0 < nu) (hz : 0 < z) (hz1 : z < 1) (hr : 0 < rate)
    (hlimit : limit < target)
    (calibration : ∀ N ∈ Ici (0:ℝ), target-threshold N=(target-limit)*(1-z*Real.exp (-rate*N)))
    (interior : ∀ N ∈ Ici (0:ℝ), start < threshold N) :
    let D := fun N ↦ (1/nu)*Real.log ((target-start)/(target-threshold N))
    let Dinf := (1/nu)*Real.log ((target-start)/(target-limit))
    (∀ N ∈ Ici (0:ℝ),
      target+(start-target)*Real.exp (-nu*D N)=threshold N ∧
      (∀ t, t < D N → target+(start-target)*Real.exp (-nu*t) < threshold N) ∧
      D N-Dinf=LogarithmicPractice.curve nu 0 z rate N) ∧
    (∀ N ∈ Ici (0:ℝ), HasDerivAt (LogarithmicPractice.curve nu 0 z rate)
        (LogarithmicPractice.first nu 0 z rate N) N ∧
      HasDerivAt (LogarithmicPractice.first nu 0 z rate)
        (LogarithmicPractice.second nu 0 z rate N) N ∧
      LogarithmicPractice.first nu 0 z rate N < 0 ∧ 0 < LogarithmicPractice.second nu 0 z rate N) ∧
    StrictAntiOn (LogarithmicPractice.curve nu 0 z rate) (Ici 0) ∧
    StrictConvexOn ℝ (Ici 0) (LogarithmicPractice.curve nu 0 z rate) := by
  exact EvaluatedPractice.latency threshold hn hz hz1 hr hlimit calibration interior
end

section
open HeldPracticeRace

/-- 12.34 comparison bridge; L43. P: R, G, i, d, H, V, Tq are the primitive application, comparison
data and read; dimensions, finite spectra, source and probability structures are primitive. E:
path, read, initial, held. path identifies the explicitly noise-free comparison path, read is
the held affine activity/value read, initial is the zero entering activity and held is the
query-target hold. Derives the held query score from I on the verified reference. This
noise-free named query comparison is an entry-level bridge, not a replacement for the noisy
native comparison. -/
@[clause "12.34"]
theorem result_12_34_query_L43 {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (G : PhysicalGlobalData N n T Λ) (i : Fin N) {V Tq : ℝ}
    (path : ∀ t ∈ Icc 0 (H:ℝ), G.realPath t=R.realPath t)
    (read : ∀ s : PhysicalState N n T Λ, G.reads.scores false s i=mindActivity s.val i+V)
    (initial : mindActivity (R.realPath 0).val i=0)
    (held : ∀ s ∈ Ioc 0 (H:ℝ), R.target i s=Tq) :
    ∀ t ∈ Icc 0 (H:ℝ), PracticeSequence.score G t i=V+(1-Real.exp (-d.activity.ν*t))*Tq := by
  exact HeldPracticeRace.query_curve R G i path read initial held
end

section
open PracticeRoutes

/-- 12.34 clauses 9, 10; L43. P: R, G, old, fresh, d, H, V, Gload, g, omega, limit, delta, gamma,
Dold are the primitive application, comparison data and read; dimensions, finite spectra, source
and probability structures are primitive. E: hn, hG, hg, hchi, hd, hgamma, hD, hH, hpriority,
hbranch, hbelow, habove, hbar, hout, path, read, initial, held, old_at, old_before, no_third.
hn/hG/hg/hchi/hd/hgamma/hD/hH/hbranch/hbelow/habove are LI2.3's clock, pool and switch domains;
hpriority is the old-route tie rule. hbar/hout/path/read/initial/held are its named held-query
comparison. old_at/old_before calibrate the old candidate clock by raw scores. no_third is the
raw no-third-winner condition, not a native choice assumption. Derives the full native two-route
plateau, strict earlier exit and first integer switch floor(N*)+1 for the entire practice
family, with native tie priority and qualified third-route ties allowed. Throughput gains
require the entry's subsequent correct-act intervals to inherit this shorter route; no count
gain is inferred without that calibration. -/
@[clause "12.34" 9 10]
theorem result_12_34_routes_L43 {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : ℝ → LearningReference d H) (G : ℝ → PhysicalGlobalData N n T Λ) (old fresh : Fin N)
    {V Gload g omega limit delta gamma Dold : ℝ}
    (hn : 0 < d.activity.ν) (hG : 0 < Gload) (hg : 0 ≤ g)
    (hchi : 0 < omega-V) (hd : 0 < delta) (hgamma : 0 < gamma)
    (hD : 0 < Dold) (hH : Dold ≤ H) (hpriority : old≤fresh)
    (hbranch : g+(omega-V)/(1-Real.exp (-d.activity.ν*Dold)) < 1)
    (hbelow : limit-delta < PracticeThresholds.required Gload g
      ((omega-V)/(1-Real.exp (-d.activity.ν*Dold))))
    (habove : PracticeThresholds.required Gload g
      ((omega-V)/(1-Real.exp (-d.activity.ν*Dold))) < limit)
    (hbar : ∀ k ∈ Ici (0:ℝ), (G k).reads.actionBar=omega)
    (hout : ∀ k ∈ Ici (0:ℝ), (G k).reads.outputs old=true ∧ (G k).reads.outputs fresh=true)
    (path : ∀ k ∈ Ici (0:ℝ), ∀ t ∈ Icc 0 (H:ℝ), (G k).realPath t=(R k).realPath t)
    (read : ∀ k ∈ Ici (0:ℝ), ∀ s : PhysicalState N n T Λ,
      (G k).reads.scores false s fresh=mindActivity s.val fresh+V)
    (initial : ∀ k ∈ Ici (0:ℝ), mindActivity ((R k).realPath 0).val fresh=0)
    (held : ∀ k ∈ Ici (0:ℝ), ∀ s ∈ Ioc 0 (H:ℝ), (R k).target fresh s=
      PracticeThresholds.target (limit-delta*Real.exp (-gamma*k)) Gload g)
    (old_at : ∀ k ∈ Ici (0:ℝ), PracticeSequence.score (G k) Dold old=omega)
    (old_before : ∀ k ∈ Ici (0:ℝ), ∀ t ∈ Ico 0 Dold, PracticeSequence.score (G k) t old<omega)
    (no_third : ∀ k ∈ Ici (0:ℝ), ∀ t ∈ Icc 0 Dold, third (G k) old fresh t) :
    let star := PracticeThresholds.required Gload g ((omega-V)/(1-Real.exp (-d.activity.ν*Dold)))
    let cut := (1/gamma)*Real.log (delta/(limit-star))
    0 < cut ∧
    (∀ k ∈ Ici (0:ℝ), k ≤ cut → (((G k).native H false).search 0).event=some (Dold,old)) ∧
    (∀ k ∈ Ici (0:ℝ), cut < k → ∃ t ∈ Ico 0 Dold,
      (((G k).native H false).search 0).event=some (t,fresh)) ∧
    (∀ k : ℕ, cut < (k:ℝ) ↔ Nat.floor cut+1 ≤ k) := by
  exact PracticeRoutes.two_routes R G old fresh hn hG hg hchi hd hgamma hD hH hpriority hbranch hbelow habove hbar hout path read initial held old_at old_before no_third
end

section
open FinitePracticePower

/-- 12.34 clauses 11; L43. P: cell, rate, L, p, b, h, R, nu, A, wmax are the primitive application,
comparison data and read; dimensions, finite spectra, source and probability structures are
primitive. E: hcell, hp, hb, hh, hR, hn, hA, hrate, midpoint, tail, hmax, hamp. hcell is
measurable partition data. hp/hb/hh/hR/hn/hA/hrate are the Gamma and component domains.
midpoint/tail are the stated finite partition geometry. hmax/hamp are the entry's maximal
component-amplitude bound. The corner assumes serial component/query calibration; it does not
infer observed efficiency from a mean latency. Computes the finite weights from Gamma bin
masses, proves their positivity/normalization, and proves LI2.5 for one fixed component set on
every real practice count from 6 to 60, including the sharp LI2.4 logarithmic bill. No
quadrature error or power approximation is assumed. -/
@[clause "12.34" 11]
theorem result_12_34_power_L43 {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (cell : ℝ → L) (hcell : Measurable cell) (rate : L → ℝ)
    {p b h R nu A wmax : ℝ} (hp : 0 < p) (hb : 0 < b) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hn : 0 < nu) (hA : 0 < A) (hrate : ∀ j, 0 ≤ rate j)
    (midpoint : ∀ r, 0 < r → r < R → |rate (cell r)-r| ≤ h/2)
    (tail : ∀ r, R ≤ r → rate (cell r)=R)
    (hmax : ∀ j, binWeight p b cell j ≤ wmax) (hamp : nu*A*wmax < 1) :
    let w := binWeight p b cell
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j)=1 ∧
    (∀ N ∈ Icc (6:ℝ) 60,
      |deficit nu A w rate N-A*(b/(b+N))^p| ≤
        A*(30*h+Real.exp (-6*R))+logBill nu A wmax w) := by
  exact FinitePracticePower.power cell hcell rate hp hb hh hR hn hA hrate midpoint tail hmax hamp
end

section
open PracticeMedian

/-- 12.34 clauses 12; L43. P: value, F, branch, cell, rate, L, K, p, b, h, R, nu, A, wmax, base, Lip
are the primitive application, comparison data and read; dimensions, finite spectra, source and
probability structures are primitive. E: hK, hcell, hp, hb, hh, hR, hn, hA, hLip, score,
in_branch, curve_branch, hrate, midpoint, tail, hmax, hamp, calibrate, ordered.
hK/hcell/hp/hb/hh/hR/hn/hA/hLip/hrate are group, partition and rate domains. score is the fixed
score's Lipschitz calibration on branch; in_branch/curve_branch place only the used central
values and comparison curve in that branch; midpoint/tail/hmax/hamp are the finite modal
geometry and amplitude conditions. calibrate is the central-individual modal/query calibration;
ordered specifies ranks in the already-scored data. For every positive group size, derives the
median band from the two central individuals' finite-component calibrations, applying the fixed
score BEFORE averaging central ranks. Odd groups repeat their central rank. The whole 6--60
window and exact individual error bills are retained; a power mean alone gives no median
conclusion. -/
@[clause "12.34" 12]
theorem result_12_34_median_L43 {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {K : ℕ} (hK : 0 < K) (value : Fin K → ℝ → ℝ) (F : ℝ → ℝ) (branch : Set ℝ)
    (cell : Fin 2 → ℝ → L) (hcell : ∀ q, Measurable (cell q)) (rate : Fin 2 → L → ℝ)
    {p b h R nu A wmax base Lip : ℝ} (hp : 0 < p) (hb : 0 < b) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hn : 0 < nu) (hA : 0 < A) (hLip : 0 ≤ Lip)
    (score : ∀ x ∈ branch, ∀ y ∈ branch, |F x-F y| ≤ Lip*|x-y|)
    (in_branch : ∀ q N, N ∈ Icc (6:ℝ) 60 → value (central K hK q) N ∈ branch)
    (curve_branch : ∀ N ∈ Icc (6:ℝ) 60, base+A*(b/(b+N))^p ∈ branch)
    (hrate : ∀ q j, 0 ≤ rate q j)
    (midpoint : ∀ q r, 0 < r → r < R → |rate q (cell q r)-r| ≤ h/2)
    (tail : ∀ q r, R ≤ r → rate q (cell q r)=R)
    (hmax : ∀ q j, FinitePracticePower.binWeight p b (cell q) j ≤ wmax) (hamp : nu*A*wmax < 1)
    (calibrate : ∀ q N, N ∈ Icc (6:ℝ) 60 → value (central K hK q) N=
      base+FinitePracticePower.deficit nu A (FinitePracticePower.binWeight p b (cell q)) (rate q) N)
    (ordered : ∀ N ∈ Icc (6:ℝ) 60, Monotone (fun j ↦ F (value j N))) :
    ∀ N ∈ Icc (6:ℝ) 60, Monotone (fun j ↦ F (value j N)) ∧
      |median hK (fun j ↦ F (value j N))-F (base+A*(b/(b+N))^p)| ≤
        Lip*(A*(30*h+Real.exp (-6*R))+
          max (FinitePracticePower.logBill nu A wmax (FinitePracticePower.binWeight p b (cell 0)))
              (FinitePracticePower.logBill nu A wmax (FinitePracticePower.binWeight p b (cell 1)))) := by
  exact PracticeMedian.power hK value F branch cell hcell rate hp hb hh hR hn hA hLip score in_branch curve_branch hrate midpoint tail hmax hamp calibrate ordered
end

section
open NativePractice PracticeSequence

/-- 12.32 clauses 1; L43. P: E, z, H, i, center, radius, phase, K are the primitive application,
comparison data and read; dimensions, finite spectra, source and probability structures are
primitive. E: hr, hl, hH, hout, before, winner, rivals, initial, next. hr/hl/hH/hout are
window/output domains. before/winner/rivals are the complete qualification and rival-score
conditions after the adverse outcome change, including native priority at qualified-score ties.
initial/next are the entry's calendar enclosure conditions, not actual releases. For every
admitted experiment on its own state-dependent noise, derives an arbitrary finite sequence of
recurring devalued native acts with time enclosures. Every release is obtained from the actual
preceding act. Values, rivals, input returns, gain and both structural terms remain in the
complete scores; no pause lattice or initial act is assumed. -/
@[clause "12.32" 1]
theorem result_12_32_persistent_L43 (E : StateExperiment Ω N n T Λ J) (z : Ω) (H : ℝ) (i : Fin N) {K : ℕ}
    (center radius phase : Fin K → ℝ) (hr : ∀ q, 0 ≤ radius q)
    (hl : ∀ q, 0 ≤ center q-radius q) (hH : ∀ q, center q+radius q ≤ H)
    (hout : (E.data.toPhysicalNoiseData.globalData z).reads.outputs i=true)
    (before : ∀ q t, phase q ≤ t → t < center q-radius q →
      ∀ j, (E.data.toPhysicalNoiseData.globalData z).reads.outputs j=true → score (E.data.toPhysicalNoiseData.globalData z) t j<(E.data.toPhysicalNoiseData.globalData z).reads.actionBar)
    (winner : ∀ q, (E.data.toPhysicalNoiseData.globalData z).reads.actionBar ≤ score (E.data.toPhysicalNoiseData.globalData z) (center q+radius q) i)
    (rivals : ∀ q, ∀ t ∈ Icc (center q-radius q) (center q+radius q), ∀ j,
      j≠i → (E.data.toPhysicalNoiseData.globalData z).reads.outputs j=true → (E.data.toPhysicalNoiseData.globalData z).reads.actionBar ≤ score (E.data.toPhysicalNoiseData.globalData z) t j →
      score (E.data.toPhysicalNoiseData.globalData z) t j ≤ score (E.data.toPhysicalNoiseData.globalData z) t i ∧ (score (E.data.toPhysicalNoiseData.globalData z) t j=score (E.data.toPhysicalNoiseData.globalData z) t i → i ≤ j))
    (initial : ∀ h : 0<K, phase ⟨0,h⟩ ≤ 0)
    (next : ∀ (q : Fin K) (h : q.val+1<K),
      phase ⟨q.val+1,h⟩ ≤ center q-radius q+(E.data.toPhysicalNoiseData.globalData z).pause false ∧
      center q+radius q+(E.data.toPhysicalNoiseData.globalData z).pause false ≤ center ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩) :
    ∀ q : Fin K, ∃ t, (((E.data.toPhysicalNoiseData.globalData z).native H false).search q.val).event=some (t,i) ∧
      |t-center q| ≤ radius q := by
  exact NativePractice.sequence (E.data.toPhysicalNoiseData.globalData z) H i center radius phase hr hl hH hout before winner rivals initial next
end

section
open NativePractice PracticeSequence

/-- 12.32 clauses 2; L43. P: E, z, H, i are the primitive application, comparison data and read;
dimensions, finite spectra, source and probability structures are primitive. E: upper. upper is
the corresponding full activity/value score enclosure over every possible test eligibility time,
not a supplied count or absence event. For every admitted experiment and every realization, the
full-score upper condition excludes this less supported act in EVERY native slot of the finite
test. The lower bound on possible native event times and all releases follow from V. -/
@[clause "12.32" 2]
theorem result_12_32_absent_L43 (E : StateExperiment Ω N n T Λ J) (z : Ω) (H : ℝ) (i : Fin N)
    (upper : ∀ t ∈ Icc 0 H, score (E.data.toPhysicalNoiseData.globalData z) t i < (E.data.toPhysicalNoiseData.globalData z).reads.actionBar) :
    ∀ k t, (((E.data.toPhysicalNoiseData.globalData z).native H false).search k).event ≠ some (t,i) := by
  exact NativePractice.absent (E.data.toPhysicalNoiseData.globalData z) H i upper
end

section
omit [Fintype J]

/-- 12.32 clause 3; L43. P: I, u, q, s, s' and o are the complete instance, input, focus, two states
and changed outcome. E: hs says only the outcome value bank changes at this comparison instant.
The theorem states all of LI3.1: complete residual change, every retained III credit,
activity/value derivative, full-pool shares and native rival-score route. It cites
result_12_30_clause_7, retaining test learning and the nonzero 1/250 magnitude (the adverse
orientation has minus that sign), with no W_io factor silently inserted. -/
@[clause "12.32" 3]
theorem result_12_32_route_L43 (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s s' : MindState (Fin N) n T Λ) (o : Fin N)
    (hs : ∀ c, (∀ b a, c ≠ .inr (.inr (.inl (o, b, a)))) → s' c = s c) :
    let dO := fun (i : Fin N) (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ) (r : MindState (Fin N) n T Λ) ↦
      D (assembledDrift I.drift u q r (.inr (.inl i)),
        fun b a ↦ assembledDrift I.drift u q r (.inr (.inr (.inl (i, b, a)))))
    let vote := fun (i : Fin N) (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ) ↦
      I.activity.ν * D (1, 0) *
          (normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s') i -
            normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i) +
        I.presence (mindTrace s i) * ∑ b, ∑ a,
          D (0, fun b' a' ↦ if b' = b ∧ a' = a then 1 else 0) * I.η b *
            (I.response (fun b'' ↦ assembledResidual I.drift u s a b'' +
              (assembledPresenceRate I.drift s o - I.presence (mindTrace s o) / I.τ a) *
                (mindValue s' o b'' a - mindValue s o b'' a)) b -
              I.response (assembledResidual I.drift u s a) b)
    (∀ (a : T) (b : Fin n), assembledResidual I.drift u s' a b - assembledResidual I.drift u s a b =
      (assembledPresenceRate I.drift s o - I.presence (mindTrace s o) / I.τ a) *
        (mindValue s' o b a - mindValue s o b a)) ∧
    (∀ i, i ≠ o → ∀ (b : Fin n) (a : T), mindActivity s' i = mindActivity s i ∧
      mindValue s' i b a = mindValue s i b a ∧
      assembledDrift I.drift u q s' (.inr (.inr (.inl (i, b, a)))) -
          assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) =
        I.presence (mindTrace s i) * I.η b * (I.response (assembledResidual I.drift u s' a) b -
          I.response (assembledResidual I.drift u s a) b)) ∧
    (∀ i, i ≠ o → ∀ (O : ℝ × (Fin n → T → ℝ) → ℝ) (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ),
      HasFDerivAt O D (mindActivity s i, fun b a ↦ mindValue s i b a) →
      ∀ (p p' : ℝ → MindState (Fin N) n T Λ), p 0 = s → p' 0 = s' →
      HasDerivWithinAt p (assembledDrift I.drift u q s) (Ici 0) 0 →
      HasDerivWithinAt p' (assembledDrift I.drift u q s') (Ici 0) 0 →
      O (mindActivity (p' 0) i, fun b a ↦ mindValue (p' 0) i b a) -
          O (mindActivity (p 0) i, fun b a ↦ mindValue (p 0) i b a) = 0 ∧
      HasDerivWithinAt (fun t ↦ O (mindActivity (p t) i, fun b a ↦ mindValue (p t) i b a))
        (dO i D s) (Ici 0) 0 ∧
      HasDerivWithinAt (fun t ↦ O (mindActivity (p' t) i, fun b a ↦ mindValue (p' t) i b a))
        (dO i D s') (Ici 0) 0) ∧
    (∀ i, i ≠ o → ∀ D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ,
      dO i D s' - dO i D s = vote i D ∧ (dO i D s' - dO i D s ≠ 0 ↔ vote i D ≠ 0)) ∧
    (∀ i j, i ≠ o → j ≠ o → ∀ Di Dj : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ,
      (dO i Di s' - dO j Dj s') - (dO i Di s - dO j Dj s) = vote i Di - vote j Dj) ∧
    (∀ ψi P dS : ℝ, P ≠ 0 → P + dS ≠ 0 → ψi / (P + dS) - ψi / P = -(ψi * dS) / (P * (P + dS))) ∧
    (∀ {f P : ℝ → ℝ} {f' P' p : ℝ}, HasDerivAt f f' p → HasDerivAt P P' p → P p ≠ 0 →
      HasDerivAt (fun p ↦ f p / P p) ((f' * P p - f p * P') / P p ^ 2) p) ∧
    ((2:ℝ) / 5 - 1 / 10 - 1 / 10 / 1 = 1 / 5 ∧
      (2:ℝ) * (1 / 10) * (1 / 5) * (1 / 10) = 1 / 250) := by
  exact result_12_30_clause_7 I u q s s' o hs
end

section
open DevaluationComparison

/-- 12.32 clauses 4; L43. P: C, D, i, weight, d, H, t are the primitive application, comparison data
and read; dimensions, finite spectra, source and probability structures are primitive. E: ht,
hH. ht/hH are the test interval domain. C/D are verified references of the complete drift, so
their I and III integral equations are proved components, not additional hypotheses. Derives
LI3.2 on the full verified continuing references: complete I target convolution, entering value
differences and integrals of the ACTUAL full III credits throughout test. No abstract credit
path or unproved value evolution is supplied. It also proves the exact first-native-event
equivalence at every arm's computed actual release, including qualification, exclusion of
earlier hits, all rival scores and native priority at equality; the common-time deficit tests
are proved equivalent to the devalued threshold/rival inequalities. Different releases use their
own first-hit rules. -/
@[clause "12.32" 4]
theorem result_12_32_comparison_L43 {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (C D : LearningReference d H) (i : Fin N) (weight : Fin n → T → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H) :
    let O := fun (R : LearningReference d H) w ↦ mindActivity (R.realPath w).val i+
      ∑ b, ∑ a, weight b a*mindValue (R.realPath w).val i b a
    (O D t-O C t=
      Real.exp (-d.activity.ν*t)*(mindActivity (D.realPath 0).val i-mindActivity (C.realPath 0).val i)+
      d.activity.ν*(∫ s in (0:ℝ)..t, Real.exp (-d.activity.ν*(t-s))*(D.target i s-C.target i s))+
      (∑ b, ∑ a, weight b a*(mindValue (D.realPath 0).val i b a-mindValue (C.realPath 0).val i b a))+
      ∑ b, ∑ a, weight b a*(∫ s in (0:ℝ)..t, credit D i b a s-credit C i b a s) ) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) (Htest : ℝ) (k : ℕ) (u : ℝ),
      ((G.native Htest false).search k).event=some (u,i) ↔
        (G.native Htest false).release k ≤ u ∧ u ≤ Htest ∧
        0 ≤ G.reads.guards false (G.realPath u) i ∧
        (∀ s, (G.native Htest false).release k ≤ s → s < u →
          ∀ j, G.reads.guards false (G.realPath s) j < 0) ∧
        (∀ j, 0 ≤ G.reads.guards false (G.realPath u) j →
          PracticeSequence.score G u j ≤ PracticeSequence.score G u i) ∧
        (∀ j, 0 ≤ G.reads.guards false (G.realPath u) j →
          PracticeSequence.score G u j=PracticeSequence.score G u i → i ≤ j)) ∧
    (∀ c v omega : ℝ, c-omega ≥ c-v ↔ omega ≤ v) ∧
    (∀ ci cj di dj : ℝ, ci-cj ≥ (ci-di)-(cj-dj) ↔ dj ≤ di) := by
  exact DevaluationComparison.native C D i weight ht hH
end

section
open EvaluatedPractice

/-- 12.32 clauses 5; L43. P: G, g, Gamma, chiC, chiD, base, cue, wi, delta, rate are the primitive
application, comparison data and read; dimensions, finite spectra, source and probability
structures are primitive. E: hG, hg, hGamma, hcue, hC, hCD, hD, hdelta, hr, hroot.
hG/hg/hGamma/hcue/hC/hCD/hD/hdelta/hr/hroot are exactly the positive pool, zero-start query
factor, adverse threshold ordering, branch and attainable scalar-training domains. The scalar
mode is derived from the full II row by result_12_31_row_clock_L43. Evaluates the whole-pool
LI3.3 relation thresholds and LI3.4 training thresholds; proves WC<WD and NC<ND, then
sensitivity at EVERY integer NC<=N<ND and post-devaluation qualification at EVERY integer N>=ND.
This is the named held-pattern/query/read calibration, not a claim that all moving runs have one
scalar training clock. -/
@[clause "12.32" 5]
theorem result_12_32_training_L43 {G g Gamma chiC chiD base cue wi delta rate : ℝ}
    (hG : 0 < G) (hg : 0 ≤ g) (hGamma : 0 < Gamma) (hcue : 0 < cue)
    (hC : 0 < chiC) (hCD : chiC < chiD) (hD : g+chiD/Gamma < 1)
    (hdelta : 0 < delta) (hr : 0 < rate)
    (hroot : (PracticeThresholds.required G g (chiD/Gamma)-base)/cue < wi) :
    let WC := (PracticeThresholds.required G g (chiC/Gamma)-base)/cue
    let WD := (PracticeThresholds.required G g (chiD/Gamma)-base)/cue
    let W := fun N ↦ wi-delta*Real.exp (-rate*N)
    let NC := (1/rate)*Real.log (delta/(wi-WC))
    let ND := (1/rate)*Real.log (delta/(wi-WD))
    WC < WD ∧ NC < ND ∧
    (∀ N, chiC ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g ↔ NC ≤ N) ∧
    (∀ N, chiD ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g ↔ ND ≤ N) ∧
    (∀ N : ℕ, NC ≤ N → (N:ℝ) < ND →
      chiC ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g ∧
      ¬chiD ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g) ∧
    (∀ N : ℕ, ND ≤ N → chiD ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g) := by
  exact EvaluatedPractice.devaluation hG hg hGamma hcue hC hCD hD hdelta hr hroot
end

section
open CompletePracticeCounts
variable [Fintype A]

/-- 12.33 clauses 10; L43. P: C, mu, length, label, center, radius, phase, output, reference are the
primitive application, comparison data and read; dimensions, finite spectra, source and
probability structures are primitive. E: hC, hu, hmu, hcap, hr, hp, hl, hH, hout, before,
winner, rivals, initial, next, quiet, calibrate. hC/hu/hmu are application corridor closure and
common preparation measure. hcap/hr/hp/hl/hH/hout are finite calendar/output domains.
before/winner/rivals/quiet are paragraph 4's complete raw score enclosure margins, including ALL
possible post-pattern opportunities. initial/next are calendar bounds from which releases are
derived. calibrate computes reference counts from the reference label arrays, not actual native
counts. Derives the entire finite native pattern INCLUDING deferral tails and zero-count tests,
then full report counts, own-noise joint probability, mean error K*epsilon, separate count
differences, and the exact suppression-ratio bill with a strictly positive denominator. Arms may
be press, control, devalued, food rejection or suppression periods; no press count is reused as
a rejection certificate. Count/equality/chance are conclusions. -/
@[clause "12.33" 10]
theorem result_12_33_counts_L43 (C : A → StateLearning Ω N n T Λ J)
    (hC : ∀ a, (C a).Contained) (hu : ∀ a, (C a).control.εu=0)
    (mu : Measure Ω) [IsProbabilityMeasure mu] (hmu : ∀ a, (C a).run.data.μ=mu)
    (length : A → Ω → ℕ) (label : A → Ω → ℕ → Fin N)
    (center radius phase : A → Ω → ℕ → ℝ) (output : A → Fin N) (reference : A → ℝ)
    (hcap : ∀ a z, length a z ≤ cap (C a))
    (hr : ∀ a z q, q<length a z → 0 ≤ radius a z q)
    (hp : ∀ a z q, q<length a z → 0 ≤ phase a z q)
    (hl : ∀ a z q, q<length a z → 0 ≤ center a z q-radius a z q)
    (hH : ∀ a z q, q<length a z → center a z q+radius a z q ≤ (C a).horizon)
    (hout : ∀ a z q, q<length a z → (C a).run.data.reads.outputs (label a z q)=true)
    (before : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z, ∀ j,
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Ico (phase a z q) (center a z q-radius a z q),
      (C a).run.score z j t+(C a).run.error<(C a).run.data.reads.actionBar)
    (winner : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z,
      (C a).run.data.reads.actionBar+(C a).run.error ≤
        (C a).run.score z (label a z q) (center a z q+radius a z q))
    (rivals : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z, ∀ j, j≠label a z q →
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Icc (center a z q-radius a z q) (center a z q+radius a z q),
      (C a).run.score z j t+(C a).run.error<(C a).run.score z (label a z q) t-(C a).run.error)
    (initial : ∀ a z, 0<length a z → phase a z 0 ≤ 0)
    (next : ∀ a z q, q+1<length a z →
      phase a z (q+1) ≤ center a z q-radius a z q+(C a).run.data.pause false ∧
      center a z q+radius a z q+(C a).run.data.pause false ≤ center a z (q+1)+radius a z (q+1))
    (quiet : ∀ a, ∀ z ∈ (C a).run.good,
      ∀ t ∈ Icc (quietStart (C a) (length a z) (center a z) (radius a z)) ((C a).horizon:ℝ), ∀ j,
      (C a).run.data.reads.outputs j=true → (C a).run.score z j t+(C a).run.error<(C a).run.data.reads.actionBar)
    (calibrate : ∀ a z, number (length a z) (label a z) (output a)=reference a) :
    let good := ⋂ a, (C a).run.good
    let read := fun a z ↦ (C a).run.reportCount (output a) 0 (C a).horizon z
    let bill := fun a ↦ (cap (C a):ℝ)*(C a).run.control.failure
    MeasurableSet good ∧ 1-(∑ a, (C a).run.control.failure) ≤ mu.real good ∧
    (∀ a, ∀ᵐ z ∂mu, z ∈ (C a).run.good → (C a).experiment.OnOwnNoise z (C a).horizon) ∧
    (∀ z ∈ good, ∀ a, read a z=reference a) ∧
    (∀ a, |(∫ z, read a z ∂mu)-reference a| ≤ bill a) ∧
    (∀ a, reference a*(1-(C a).run.control.failure) ≤ ∫ z, read a z ∂mu) ∧
    (∀ a b, |((∫ z, read a z ∂mu)-(∫ z, read b z ∂mu))-(reference a-reference b)| ≤ bill a+bill b) ∧
    (∀ a b, reference a*(1-(C a).run.control.failure)-(reference b+bill b) ≤
      (∫ z, read a z ∂mu)-(∫ z, read b z ∂mu)) ∧
    (∀ a b, 0<reference b → bill b<reference b →
      0<(∫ z, read b z ∂mu) ∧
      |(1-(∫ z, read a z ∂mu)/(∫ z, read b z ∂mu))-(1-reference a/reference b)| ≤
        bill a/(reference b-bill b)+reference a*bill b/(reference b*(reference b-bill b))) := by
  exact CompletePracticeCounts.finite C hC hu mu hmu length label center radius phase output reference hcap hr hp hl hH hout before winner rivals initial next quiet calibrate
end

section
open DevaluationCounts CompletePracticeCounts
variable [Fintype A]

/-- 12.32 clauses 6; L43. P: C, mu, length, label, center, radius, phase, output, reference, longC,
longD, shortC, shortD, foodAccept, foodReject, longCount, shortCount, foodCount are the
primitive application, comparison data and read; dimensions, finite spectra, source and
probability structures are primitive. E: hC, hu, hmu, hcap, hr, hp, hl, hH, hout, before,
winner, rivals, initial, next, quiet, calibrate, hlong, hfood, long_control, long_devalued,
short_control, short_devalued, food_accept, food_reject. hC/hu/hmu and
hcap/hr/hp/hl/hH/hout/before/winner/rivals/initial/next/quiet/calibrate are exactly the original
full finite-pattern application and raw enclosure conditions. hlong/hfood are positive
reference-count domains.
long_control/long_devalued/short_control/short_devalued/food_accept/food_reject calibrate the
distinct REFERENCE label patterns to their declared press/food test readings. All actual
releases, counts and mean inequalities are derived. Derives the distinct long-control/devalued,
short-control/devalued and food-acceptance/rejection native counts. On the joint event long
pressing stays positive while acceptance is zero and rejection positive. It proves the long
mean-difference bill, short mean separation and separate food mean bounds; the event has
positive mass whenever its derived failure sum is below one. No count, act, deferral or chance
is a hypothesis. -/
@[clause "12.32" 6]
theorem result_12_32_counts_L43 (C : A → StateLearning Ω N n T Λ J)
    (hC : ∀ a, (C a).Contained) (hu : ∀ a, (C a).control.εu=0)
    (mu : Measure Ω) [IsProbabilityMeasure mu] (hmu : ∀ a, (C a).run.data.μ=mu)
    (length : A → Ω → ℕ) (label : A → Ω → ℕ → Fin N)
    (center radius phase : A → Ω → ℕ → ℝ) (output : A → Fin N) (reference : A → ℝ)
    (hcap : ∀ a z, length a z ≤ cap (C a))
    (hr : ∀ a z q, q<length a z → 0 ≤ radius a z q)
    (hp : ∀ a z q, q<length a z → 0 ≤ phase a z q)
    (hl : ∀ a z q, q<length a z → 0 ≤ center a z q-radius a z q)
    (hH : ∀ a z q, q<length a z → center a z q+radius a z q ≤ (C a).horizon)
    (hout : ∀ a z q, q<length a z → (C a).run.data.reads.outputs (label a z q)=true)
    (before : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z, ∀ j,
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Ico (phase a z q) (center a z q-radius a z q),
      (C a).run.score z j t+(C a).run.error<(C a).run.data.reads.actionBar)
    (winner : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z,
      (C a).run.data.reads.actionBar+(C a).run.error ≤
        (C a).run.score z (label a z q) (center a z q+radius a z q))
    (rivals : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z, ∀ j, j≠label a z q →
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Icc (center a z q-radius a z q) (center a z q+radius a z q),
      (C a).run.score z j t+(C a).run.error<(C a).run.score z (label a z q) t-(C a).run.error)
    (initial : ∀ a z, 0<length a z → phase a z 0 ≤ 0)
    (next : ∀ a z q, q+1<length a z →
      phase a z (q+1) ≤ center a z q-radius a z q+(C a).run.data.pause false ∧
      center a z q+radius a z q+(C a).run.data.pause false ≤ center a z (q+1)+radius a z (q+1))
    (quiet : ∀ a, ∀ z ∈ (C a).run.good,
      ∀ t ∈ Icc (quietStart (C a) (length a z) (center a z) (radius a z)) ((C a).horizon:ℝ), ∀ j,
      (C a).run.data.reads.outputs j=true → (C a).run.score z j t+(C a).run.error<(C a).run.data.reads.actionBar)
    (calibrate : ∀ a z, number (length a z) (label a z) (output a)=reference a)
    (longC longD shortC shortD foodAccept foodReject : A) (longCount shortCount foodCount : ℝ)
    (hlong : 0 < longCount) (hfood : 0 < foodCount)
    (long_control : reference longC=longCount) (long_devalued : reference longD=longCount)
    (short_control : reference shortC=shortCount) (short_devalued : reference shortD=0)
    (food_accept : reference foodAccept=0) (food_reject : reference foodReject=foodCount) :
    let good := ⋂ a, (C a).run.good
    let read := fun a z ↦ (C a).run.reportCount (output a) 0 (C a).horizon z
    let mean := fun a ↦ ∫ z, read a z ∂mu
    let bill := fun a ↦ (cap (C a):ℝ)*(C a).run.control.failure
    MeasurableSet good ∧ 1-(∑ a, (C a).run.control.failure) ≤ mu.real good ∧
    (∀ a, ∀ᵐ z ∂mu, z ∈ (C a).run.good → (C a).experiment.OnOwnNoise z (C a).horizon) ∧
    (∀ z ∈ good, read longC z=longCount ∧ read longD z=longCount ∧ 0 < read longD z ∧
      read shortC z=shortCount ∧ read shortD z=0 ∧ read foodAccept z=0 ∧
      read foodReject z=foodCount ∧ 0 < read foodReject z) ∧
    longCount*(1-(C longD).run.control.failure) ≤ mean longD ∧
    |mean longD-mean longC| ≤ bill longD+bill longC ∧
    shortCount*(1-(C shortC).run.control.failure)-bill shortD ≤ mean shortC-mean shortD ∧
    mean foodAccept ≤ bill foodAccept ∧ foodCount*(1-(C foodReject).run.control.failure) ≤ mean foodReject ∧
    ((∑ a, (C a).run.control.failure)<1 → 0 < mu.real good) ∧
    ((C longD).run.control.failure<1 → 0 < mean longD) := by
  exact DevaluationCounts.devaluation C hC hu mu hmu length label center radius phase output reference hcap hr hp hl hH hout before winner rivals initial next quiet calibrate longC longD shortC shortD foodAccept foodReject longCount shortCount foodCount hlong hfood long_control long_devalued short_control short_devalued food_accept food_reject
end

section
open ResponseRecovery

/-- 12.33 clauses 1, 2, 9; L43. P: R, E, label, center, radius, phase, qtest, i, cue, context,
outcome, K, unpairedFrom, L, tR, tE are the primitive application, comparison data and read;
dimensions, finite spectra, source and probability structures are primitive. E: hR, huR, hE,
huE, hmu, hr, hp, hl, hH, hout, before, winner, rivals, initial, next, hL, hU, test, mapped,
upper, htR, htE, opponentR, opponentE, surviving, sender, unreinforced. hR/huR/hE/huE/hmu close
the two verified application corridors on the common preparation space.
hr/hp/hl/hH/hout/hL/hU/test/mapped/htR/htE are domains and test/read calibration.
before/winner/rivals/initial/next are the complete reference sequence/calendar margins; upper is
the extinction test's complete all-eligible-time upper enclosure.
opponentR/opponentE/surviving/sender are the entry's separate coordinate enclosures WITH
innovation allowances, not assumed actual signs. unpairedFrom denotes the end of extinction; hU
places it before the test. unreinforced is the primitive input protocol excluding a new
cue/outcome pairing throughout the pause/context-return and test interval, not only at the final
event. For arbitrary state-dependent applications, derives the restored correct native response
and extinction absence on a joint good event, the response probability gap
>=1-epsilonR-epsilonE, actual acquired opposition and surviving cue support, and the exact
product decomposition with its positive activity-loss term. No new reinforced pairing occurs on
the restoration test. All other writes, values, rivals, releases and returned inputs stay in the
full score tests; R can encode pause or context return. -/
@[clause "12.33" 1 2 9]
theorem result_12_33_recovery_L43 (R E : StateLearning Ω N n T Λ J)
    (hR : R.Contained) (huR : R.control.εu=0) (hE : E.Contained) (huE : E.control.εu=0)
    (hmu : R.run.data.μ=E.run.data.μ)
    {K : ℕ} (label : Ω → Fin K → Fin N) (center : Ω → Fin K → ℝ)
    (radius phase : Fin K → ℝ) (hr : ∀ q, 0 ≤ radius q) (hp : ∀ q, 0 ≤ phase q)
    (hl : ∀ z q, 0 ≤ center z q-radius q) (hH : ∀ z q, center z q+radius q ≤ R.horizon)
    (hout : ∀ z q, R.run.data.reads.outputs (label z q)=true)
    (before : ∀ z ∈ R.run.good, ∀ q j, R.run.data.reads.outputs j=true →
      ∀ t ∈ Ico (phase q) (center z q-radius q), R.run.score z j t+R.run.error < R.run.data.reads.actionBar)
    (winner : ∀ z ∈ R.run.good, ∀ q, R.run.data.reads.actionBar+R.run.error ≤
      R.run.score z (label z q) (center z q+radius q))
    (rivals : ∀ z ∈ R.run.good, ∀ q j, j ≠ label z q → R.run.data.reads.outputs j=true →
      ∀ t ∈ Icc (center z q-radius q) (center z q+radius q),
      R.run.score z j t+R.run.error < R.run.score z (label z q) t-R.run.error)
    (initial : ∀ h : 0<K, phase ⟨0,h⟩ ≤ 0)
    (next : ∀ z (q : Fin K) (h : q.val+1<K),
      phase ⟨q.val+1,h⟩ ≤ center z q-radius q+R.run.data.pause false ∧
      center z q+radius q+R.run.data.pause false ≤ center z ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩)
    (qtest : Fin K) (i cue context outcome : Fin N) {unpairedFrom L tR tE : ℝ}
    (hL : 0 ≤ L) (hU : unpairedFrom ≤ L) (test : ∀ z, L ≤ center z qtest-radius qtest)
    (mapped : ∀ z, label z qtest=i)
    (upper : ∀ z ∈ E.run.good, ∀ t ∈ Icc L E.horizon,
      E.run.score z i t+E.run.error < E.run.data.reads.actionBar)
    (htR : tR ∈ Icc 0 (R.horizon:ℝ)) (htE : tE ∈ Icc 0 (E.horizon:ℝ))
    (opponentR : ∀ z, mindRelation ((R.reference z).realPath tR).val i context < -R.run.control.error)
    (opponentE : ∀ z, mindRelation ((E.reference z).realPath tE).val i context < -E.run.control.error)
    (surviving : ∀ z, R.run.control.error < mindRelation ((R.reference z).realPath tR).val i cue)
    (sender : ∀ z, mindActivity ((R.reference z).realPath tR).val context+R.run.control.error <
      mindActivity ((E.reference z).realPath tE).val context-E.run.control.error)
    (unreinforced : ∀ z, ∀ t ∈ Icc unpairedFrom R.horizon,
      (R.run.data.toPhysicalNoiseData.globalData z).input t cue*
      (R.run.data.toPhysicalNoiseData.globalData z).input t outcome=0) :
    MeasurableSet (R.run.good ∩ E.run.good) ∧
    1-R.run.control.failure-E.run.control.failure ≤ R.run.data.μ.real (R.run.good ∩ E.run.good) ∧
    (∀ᵐ z ∂ R.run.data.μ, z ∈ R.run.good → R.experiment.OnOwnNoise z R.horizon) ∧
    (∀ᵐ z ∂ E.run.data.μ, z ∈ E.run.good → E.experiment.OnOwnNoise z E.horizon) ∧
    (∀ z ∈ R.run.good ∩ E.run.good,
      z ∈ response R i L ∧ z ∉ response E i L ∧
      let sR := (R.run.data.toPhysicalNoiseData.globalData z).state tR
      let sE := (E.run.data.toPhysicalNoiseData.globalData z).state tE
      mindRelation sR i context < 0 ∧ mindRelation sE i context < 0 ∧
      0 < mindRelation sR i cue ∧ mindActivity sR context < mindActivity sE context ∧
      0 < mindRelation sR i context*(mindActivity sR context-mindActivity sE context) ∧
      mindRelation sR i context*mindActivity sR context-mindRelation sE i context*mindActivity sE context=
        mindActivity sE context*(mindRelation sR i context-mindRelation sE i context)+
        mindRelation sR i context*(mindActivity sR context-mindActivity sE context) ∧
      (∀ t ∈ Icc L R.horizon, (R.run.data.toPhysicalNoiseData.globalData z).input t cue*
        (R.run.data.toPhysicalNoiseData.globalData z).input t outcome=0) ∧
      (∀ t ∈ Icc unpairedFrom R.horizon, (R.run.data.toPhysicalNoiseData.globalData z).input t cue*
        (R.run.data.toPhysicalNoiseData.globalData z).input t outcome=0)) ∧
    1-R.run.control.failure-E.run.control.failure ≤
      R.run.data.μ.real (response R i L)-E.run.data.μ.real (response E i L) := by
  exact ResponseRecovery.recovery R E hR huR hE huE hmu label center radius phase hr hp hl hH hout before winner rivals initial next qtest i cue context outcome hL hU test mapped upper htR htE opponentR opponentE surviving sender unreinforced
end

section
open ExtinctionAcquisition ExtinctionWriter

/-- 12.33 clauses 3; L43. P: I, A, R, i, k, J, H, t are the primitive application, comparison data
and read; dimensions, finite spectra, source and probability structures are primitive. E: ht,
hH, hL, hF. ht/hH are the interval domain; hL/hF are the stated integrability conditions for the
verified reference coefficients. Positivity and beta<1 are tested inside the strict forcing
equivalence, not assumed as an acquired negative relation. Derives the full LI4.1 writer, its
integrating-factor solution, the exact negative-coordinate criterion and the strict forcing
condition from all other predictions. Gain, presence, drive, focus and all other contents may
vary. Both prediction and binding losses remain; mere nonreinforcement is not substituted for
the full condition. -/
@[clause "12.33" 3]
theorem result_12_33_acquisition_L43 {J : Type*} [Fintype J] (I : EquationInstance N n T Λ J)
    (A : InstanceAdmission I) {H : ℝ≥0}
    (R : LearningReference I.drift H) (i k : Fin N) {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hL : IntervalIntegrable (fun w ↦ loss I.drift (R.input w) (R.realPath w).val i k) volume 0 t)
    (hF : IntervalIntegrable (fun w ↦ force I.drift (R.input w) (R.mode w) (R.realPath w).val i k) volume 0 t) :
    let L := fun w ↦ loss I.drift (R.input w) (R.realPath w).val i k
    let F := fun w ↦ force I.drift (R.input w) (R.mode w) (R.realPath w).val i k
    let W := fun w ↦ mindRelation (R.realPath w).val i k
    W t=Real.exp (-(∫ w in (0:ℝ)..t, L w))*(W 0+∫ w in (0:ℝ)..t,
      Real.exp (∫ u in (0:ℝ)..w, L u)*F w) ∧
    (W t<0 ↔ W 0+∫ w in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..w,L u)*F w<0) ∧
    (∀ w, assembledDrift I.drift (R.input w) (R.mode w) (R.realPath w).val (.inl (i,k))=
      F w-L w*W w) ∧
    (∀ w, I.drift.β<1 → 0<currentGain I.drift (R.input w) (R.realPath w).val →
      0<I.drift.presence (mindTrace (R.realPath w).val k) →
      (F w<0 ↔ other I.drift (R.realPath w).val i k>
        I.drift.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)+
          I.drift.β*mindActivity (R.realPath w).val i/(1-I.drift.β))) ∧
    (∀ w, 0 ≤ L w) := by
  exact ExtinctionAcquisition.acquisition I A R i k ht hH hL hF
end

section
open ExtinctionAcquisition ExtinctionWriter

/-- 12.33 clauses 4; L43. P: I, A, R, i, k, J, H, t are the primitive application, comparison data
and read; dimensions, finite spectra, source and probability structures are primitive. E: ht,
hH, hL, hF, initial, bounded_other. ht/hH/hL/hF give the reference interval/integrability
domain. initial and bounded_other are the proof's nonnegative-start and throughout
other-prediction control. Admission supplies gain positivity and physical presence; forcing sign
is derived, not assumed. Proves the source's throughout control: an initially nonnegative
context relation remains nonnegative when other predictions stay below the full forcing
threshold. Also supplies its OWN nondegenerate admitted omission state with positive context
write from zero. This refutes the forced-opposition implication at the entry's write/reference
level, without building a worked stochastic run. -/
@[clause "12.33" 4]
theorem result_12_33_omission_L43 {J : Type*} [Fintype J] (I : EquationInstance N n T Λ J)
    (A : InstanceAdmission I) {H : ℝ≥0} (R : LearningReference I.drift H) (i k : Fin N)
    {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hL : IntervalIntegrable (fun w ↦ loss I.drift (R.input w) (R.realPath w).val i k) volume 0 t)
    (hF : IntervalIntegrable (fun w ↦ force I.drift (R.input w) (R.mode w) (R.realPath w).val i k) volume 0 t)
    (initial : 0 ≤ mindRelation (R.realPath 0).val i k)
    (bounded_other : ∀ w ∈ Icc 0 t, other I.drift (R.realPath w).val i k ≤
      I.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)+
        I.β*mindActivity (R.realPath w).val i/(1-I.β)) :
    0 ≤ mindRelation (R.realPath t).val i k ∧
    ∃ (I' : EquationInstance 3 1 Unit Unit Unit), InstanceAdmission I' ∧
      ∃ s : PhysicalState 3 1 Unit Unit,
        ExtinctionCases.input 0=0 ∧ mindRelation s.val 0 2=0 ∧
        0<assembledDrift I'.drift ExtinctionCases.input ExtinctionCases.focus s.val (.inl (0,2)) := by
  exact ExtinctionAcquisition.omission_control I A R i k ht hH hL hF initial bounded_other
end

section
open ExtinctionAcquisition

/-- 12.33 clauses 5; L43. P:  are the primitive application, comparison data and read; dimensions,
finite spectra, source and probability structures are primitive. There are no hypotheses: the
instance, physical state, omission input and focused other content are constructed from data.
Supplies the proof's OWN admitted omission case with acquired-context negative write, an already
positive old cue relation and a strictly negative old-cue write. Every admission field is proved
from RationalMind data with nonzero I/II/III loadings and gain depending on value residuals.
Thus extinction need not preserve that relation at the stated write level; no worked run is
asserted. -/
@[clause "12.33" 5]
theorem result_12_33_weakening_L43 :
    ∃ (I : EquationInstance 3 1 Unit Unit Unit), InstanceAdmission I ∧
      ∃ s : PhysicalState 3 1 Unit Unit,
        ExtinctionCases.input 0=0 ∧
        assembledDrift I.drift ExtinctionCases.input ExtinctionCases.focus s.val (.inl (0,2))<0 ∧
        0 < mindRelation s.val 0 1 ∧
        assembledDrift I.drift ExtinctionCases.input ExtinctionCases.focus s.val (.inl (0,1))<0 := by
  exact ExtinctionAcquisition.weakening_case
end

section
open HeldPracticeRace

/-- 12.33 clauses 7; L43. P: R, G, i, d, H, V, base, Q, x, Gload, g, omega are the primitive
application, comparison data and read; dimensions, finite spectra, source and probability
structures are primitive. E: hH, hn, hG, hg, hchi, hbranch, hbar, hout, path, read, initial,
held, rivals. hH/hn/hG/hg/hchi/hbranch are the exact deadline/pool/interior domains.
hbar/hout/path/read/initial/held are the named comparison calibrations. rivals is the full
no-other-native-winner score condition. Initial release zero is derived from the existing
schedule. Derives I's complete held-query score and the full native by-deadline equivalence in
LI4.2, retaining the whole other pool and every rival. This is explicitly the named
held-support, held-value/query, noise-free comparison corner; it is not the moving noisy
recovery theorem. -/
@[clause "12.33" 7]
theorem result_12_33_context_L43 {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {V base Q x Gload g omega : ℝ} (hH : 0 < (H:ℝ))
    (hn : 0 < d.activity.ν) (hG : 0 < Gload) (hg : 0 ≤ g)
    (hchi : 0 < omega-V)
    (hbranch : g+(omega-V)/(1-Real.exp (-d.activity.ν*H)) < 1)
    (hbar : G.reads.actionBar=omega) (hout : G.reads.outputs i=true)
    (path : ∀ t ∈ Icc 0 (H:ℝ), G.realPath t=R.realPath t)
    (read : ∀ s : PhysicalState N n T Λ, G.reads.scores false s i=mindActivity s.val i+V)
    (initial : mindActivity (R.realPath 0).val i=0)
    (held : ∀ s ∈ Ioc 0 (H:ℝ), R.target i s=PracticeThresholds.target (base-Q*x) Gload g)
    (rivals : ∀ t ∈ Icc 0 (H:ℝ), ∀ j, j≠i → G.reads.outputs j=true →
      omega ≤ PracticeSequence.score G t j →
      PracticeSequence.score G t j < PracticeSequence.score G t i) :
    (∀ t ∈ Icc 0 (H:ℝ), PracticeSequence.score G t i=
      V+(1-Real.exp (-d.activity.ν*t))*PracticeThresholds.target (base-Q*x) Gload g) ∧
    ((∃ t ∈ Icc 0 (H:ℝ), ((G.native H false).search 0).event=some (t,i)) ↔
      PracticeThresholds.required Gload g ((omega-V)/(1-Real.exp (-d.activity.ν*H))) ≤ base-Q*x) := by
  exact HeldPracticeRace.context R G i hH hn hG hg hchi hbranch hbar hout path read initial held rivals
end

section
open HeldPracticeRace

/-- 12.33 clauses 8; L43. P: pauseH, B, R, G, i, context, d, H, V, base, Q, x0, Gload, g, omega are
the primitive application, comparison data and read; dimensions, finite spectra, source and
probability structures are primitive. E: hH, hn, hG, hg, hQ, hdelay, context_initial,
context_zero, hchi, hbranch, hbar, hout, path, read, initial, held, rivals.
hdelay/context_initial/context_zero are the pause horizon, entering context and zero-target
holds, from which context decay is derived. hH/hn/hG/hg/hQ/hchi/hbranch are deadline, pool and
strictly positive opposing-product domains. hbar/hout/path/read/initial/held are precisely the
same named comparison holds for every delay. rivals is the complete rival test, not a
chosen-event hypothesis. For the ENTIRE nonnegative delay family derives LI4.3's exact native
response cutoff, its positive-cutoff branch, and absence at every finite delay when
base<=required. This is the named held-support/query corner. The zero-target context decay used
to calibrate this comparison is independently derived from I by result_12_33_fading_L43. -/
@[clause "12.33" 8]
theorem result_12_33_delay_L43 {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (pauseH : ℝ → ℝ≥0) (B : ∀ delay, LearningReference d (pauseH delay))
    (R : ℝ → LearningReference d H) (G : ℝ → PhysicalGlobalData N n T Λ) (i context : Fin N)
    {V base Q x0 Gload g omega : ℝ} (hH : 0 < (H:ℝ))
    (hn : 0 < d.activity.ν) (hG : 0 < Gload) (hg : 0 ≤ g) (hQ : 0 < Q*x0)
    (hdelay : ∀ delay ∈ Ici (0:ℝ), delay ≤ pauseH delay)
    (context_initial : ∀ delay ∈ Ici (0:ℝ), mindActivity ((B delay).realPath 0).val context=x0)
    (context_zero : ∀ delay ∈ Ici (0:ℝ), ∀ s ∈ Ioc 0 delay, (B delay).target context s=0)
    (hchi : 0 < omega-V)
    (hbranch : g+(omega-V)/(1-Real.exp (-d.activity.ν*H)) < 1)
    (hbar : ∀ delay ∈ Ici (0:ℝ), (G delay).reads.actionBar=omega)
    (hout : ∀ delay ∈ Ici (0:ℝ), (G delay).reads.outputs i=true)
    (path : ∀ delay ∈ Ici (0:ℝ), ∀ t ∈ Icc 0 (H:ℝ), (G delay).realPath t=(R delay).realPath t)
    (read : ∀ delay ∈ Ici (0:ℝ), ∀ s : PhysicalState N n T Λ,
      (G delay).reads.scores false s i=mindActivity s.val i+V)
    (initial : ∀ delay ∈ Ici (0:ℝ), mindActivity ((R delay).realPath 0).val i=0)
    (held : ∀ delay ∈ Ici (0:ℝ), ∀ s ∈ Ioc 0 (H:ℝ), (R delay).target i s=
      PracticeThresholds.target (base-Q*mindActivity ((B delay).realPath delay).val context) Gload g)
    (rivals : ∀ delay ∈ Ici (0:ℝ), ∀ t ∈ Icc 0 (H:ℝ), ∀ j,
      j≠i → (G delay).reads.outputs j=true → omega ≤ PracticeSequence.score (G delay) t j →
        PracticeSequence.score (G delay) t j < PracticeSequence.score (G delay) t i) :
    let req := PracticeThresholds.required Gload g ((omega-V)/(1-Real.exp (-d.activity.ν*H)))
    let cut := (1/d.activity.ν)*Real.log ((Q*x0)/(base-req))
    (∀ delay ∈ Ici (0:ℝ),
      (∃ t ∈ Icc 0 (H:ℝ), (((G delay).native H false).search 0).event=some (t,i)) ↔
        req ≤ base-Q*(x0*Real.exp (-d.activity.ν*delay))) ∧
    (req<base → ∀ delay ∈ Ici (0:ℝ),
      (∃ t ∈ Icc 0 (H:ℝ), (((G delay).native H false).search 0).event=some (t,i)) ↔ cut≤delay) ∧
    (0<base-req → base-req<Q*x0 → 0<cut) ∧
    (base≤req → ∀ delay ∈ Ici (0:ℝ),
      ¬∃ t ∈ Icc 0 (H:ℝ), (((G delay).native H false).search 0).event=some (t,i)) := by
  exact HeldPracticeRace.context_delay pauseH B R G i context hH hn hG hg hQ hdelay context_initial context_zero hchi hbranch hbar hout path read initial held rivals
end

section
open HeldPracticeRace

/-- 12.33 comparison bridge; L43. P: R, k, d, H, t are the primitive application, comparison data
and read; dimensions, finite spectra, source and probability structures are primitive. E: ht,
hH, zero_target. ht/hH are the interval domain; zero_target is the explicit pause comparison
target hold. Derives the context's exponential decay directly from I; only its target is held at
zero. II, III, gain, attention and the other I rows continue. This is an entry-level bridge to
the delay corner. -/
@[clause "12.33"]
theorem result_12_33_fading_L43 {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (zero_target : ∀ s ∈ Ioc 0 t, R.target k s=0) :
    mindActivity (R.realPath t).val k=mindActivity (R.realPath 0).val k*Real.exp (-d.activity.ν*t) := by
  exact HeldPracticeRace.fading R k ht hH zero_target
end

end
end MindFormal
