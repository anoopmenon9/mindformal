import MindFormal.Chapters.Ch06.ClauseProofs
import MindFormal.Chapters.Ch06.MovingTargetComparison
import MindFormal.Chapters.Ch06.ReferenceRates
import MindFormal.Chapters.Ch06.CorridorTransfer
import MindFormal.Chapters.Ch06.AccumulatedReserve
import MindFormal.Chapters.Ch06.SymmetricLaunch
import MindFormal.Chapters.Ch06.HistoryIntegration
import MindFormal.Chapters.Ch06.GradedRoute
import MindFormal.Chapters.Ch06.HeldCoefficient
import MindFormal.Chapters.Ch06.SymmetricPhaseLine
import MindFormal.Chapters.Ch06.BreakMembers
import MindFormal.Chapters.Ch06.BreakRates
import MindFormal.Chapters.Ch06.SearchMembers
import MindFormal.Chapters.Ch06.DormantFace
import MindFormal.Chapters.Ch06.ShortfallBound
import MindFormal.Chapters.Ch06.NoiseThreshold
import MindFormal.Run.StateAdapter
import MindFormal.Run.OwnCorridor
import MindFormal.Run.OwnRun
import MindTag
import MindFormal.Example.ResponsiveSearch.SmoothBranch
import MindFormal.Example.ResponsiveSearch.PreCrossing
import MindFormal.Example.ResponsiveSearch.Mixture
import MindFormal.Example.ResponsiveSearch.SettlingLimit
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Continuation
import MindFormal.Chapters.Ch06.ResponsiveConsequences.ProfileClocks
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Accumulation
import MindFormal.Chapters.Ch06.ResponsiveConsequences.ProfileDerivation
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Rates
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Boundary
import MindFormal.Chapters.Ch06.ResponsiveConsequences.NativeProbability
import MindFormal.Chapters.Ch06.ResponsiveConsequences.NativeSharpening
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 6's statements: every theorem tagged for a chapter 6 entry, with its reading (its docstring)
and its tag. A theorem about noise applies its general form (`…_general`, for any case of noise
meeting the interface) at constant noise, and the `…_state` theorems at the experiment on the mind's
own noise (`StateExperiment`). The general forms, and the definitions and lemmas the clause theorems
use, are in `Chapters/Ch06/ClauseProofs`.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-! ### 11.10 -/

/-- 11.10 clause 1 (paragraph 6: both directions occur, with acquired links and native attention);
ORDER O18. Admission-and-adapter: a completed Brownian ground G of eight sources; nothing else. Two
search members built from data and admitted by kernel-decided checks (`searchExperiment` on
`searchClose_facts` and `searchWiden_facts`, the data in `Example/SearchCloseCertificate` and
`Example/SearchWidenCertificate`): two contents, the sought 0 and the cue 1, one trace (λ = 1/100),
ψ = [z]₊, R = 0, c(r) = r, D(u,q,v) = u + q/1000, M = 1, β = 1/2, σ = g = 1/100, ν = 1/10000, value
rate 1/10, identity response, no primary delivery, Y = O = x with ι = 29/100, eight independent
innovations of one positive size. Every relation starts at zero; the activities start at their
search values (the cue at 3/10, aware and qualifying, so IV selects it at every release from the
first), the traces at 7/25, the values at zero. A training input u = (1,1) writes both rows by both
terms of II; the search then holds u₀ = 0 and a fixed cue input, unaffected by actions. Each
member's own reference is enclosed by a certificate the kernel checks and carried to the actual run
by the corridor at error 10⁻⁵, the actual run's own native focus derived to be the cue's alone
throughout. Paragraph 6 prepares its entry states through a positive-probability Brownian tube from
a symmetric training with identical rows; here the slow activity rate holds the entering activities
through a short training instead, so the two rows are acquired from zero but not identical. The
closing member: sought activity 3/100, bar α = 29/250, training on [0,1/4), search input u₁ =
49/1000 on [1/4,9/4). The widening member: sought activity 1/5, α = 21/100, training on [0,3/20), u₁
= 1/20 on [3/20,43/20). Supplied step: none. Conclusion, for each member, an event of probability at
least 99/100 on which: every relation starts at zero; throughout the run the sought's activity is
below its bar and the native focus pulse is the cue's alone (the sought never attended); the world
input is the training input and then the constant search input; and the sought's complete target
(I's normalized share less g, at the actual state, input and native focus) is, in the closing
member, above the bar at the search's start 1/4 and below it at 2 (the margin closes), and in the
widening member below the bar at the search's start 3/20 and above it at 19/10 (the margin widens).
-/
@[clause "11.10" 1]
theorem result_11_10_clause_1 (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    (∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (searchExperiment searchClose_facts G hG).data.toPhysicalBrownianData
      (∀ i j, mindRelation ((S.globalData z).state 0) i j = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (9/4), mindActivity ((S.globalData z).state t) 0 < S.reads.awarenessBar ∧
        (S.globalData z).pulse t = ![0, 1]) ∧
      (∀ t ∈ Ico (0 : ℝ) (1/4), (S.globalData z).input t = ![1, 1]) ∧
      (∀ t ∈ Ico (1/4 : ℝ) (9/4), (S.globalData z).input t = ![0, 49/1000]) ∧
      S.reads.awarenessBar < actualTarget S 0 z (1/4) ∧
      actualTarget S 0 z 2 < S.reads.awarenessBar) ∧
    (∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (searchExperiment searchWiden_facts G hG).data.toPhysicalBrownianData
      (∀ i j, mindRelation ((S.globalData z).state 0) i j = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (43/20),
        mindActivity ((S.globalData z).state t) 0 < S.reads.awarenessBar ∧
        (S.globalData z).pulse t = ![0, 1]) ∧
      (∀ t ∈ Ico (0 : ℝ) (3/20), (S.globalData z).input t = ![1, 1]) ∧
      (∀ t ∈ Ico (3/20 : ℝ) (43/20), (S.globalData z).input t = ![0, 1/20]) ∧
      actualTarget S 0 z (3/20) < S.reads.awarenessBar ∧
      S.reads.awarenessBar < actualTarget S 0 z (19/10)) := by
  obtain ⟨g1, m1, p1, h1⟩ := searchClose_witness G hG
  refine ⟨⟨g1, m1, p1, fun z hz ↦ ?_⟩, searchWiden_witness G hG⟩
  obtain ⟨a, b, c, d, e, f, -⟩ := h1 z hz
  exact ⟨a, b, c, d, e, f⟩

/-- 11.10 clause 6 (an unreturned receiver keeps its link; a strengthening link with a closing
margin); ORDER O18. Admission-and-adapter: a completed Brownian ground G of eight sources; nothing
else. The closing search member of clause 1 (`searchExperiment searchClose_facts`): two contents,
the sought 0 and the cue 1, one trace (λ = 1/100), ψ = [z]₊, R = 0, c(r) = r, D(u,q,v) = u + q/1000,
M = 1, β = 1/2, σ = g = 1/100, ν = 1/10000, value rate 1/10, identity response, no primary delivery,
Y = O = x with ι = 29/100, eight independent innovations of one positive size. Every relation starts
at zero; the activities start at their search values (the cue at 3/10, aware and qualifying, so IV
selects it at every release from the first), the traces at 7/25, the values at zero. A training
input u = (1,1) writes both rows by both terms of II; the search then holds u₀ = 0 and a fixed cue
input, unaffected by actions. Each member's own reference is enclosed by a certificate the kernel
checks and carried to the actual run by the corridor at error 10⁻⁵, the actual run's own native
focus derived to be the cue's alone throughout. Paragraph 6 prepares its entry states through a
positive-probability Brownian tube from a symmetric training with identical rows; here the slow
activity rate holds the entering activities through a short training instead, so the two rows are
acquired from zero but not identical. Sought activity 3/100, bar α = 29/250, training on [0,1/4),
search input u₁ = 49/1000 on [1/4,9/4). Supplied step: none. Conclusion: an event of probability at
least 99/100 on which the sought receiver is never returned (its activity below the bar and its
native focus pulse zero throughout), its cue link W₀₁, acquired from zero, is larger at 2 than at
the search's start 1/4 (it keeps and strengthens its link), while its complete target falls from
above the bar at 1/4 to below it at 2: the strengthening link does not increase its share, and the
margin is lost before the sought's activity reaches the bar. -/
@[clause "11.10" 6]
theorem result_11_10_clause_6 (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (searchExperiment searchClose_facts G hG).data.toPhysicalBrownianData
      (∀ i j, mindRelation ((S.globalData z).state 0) i j = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (9/4), mindActivity ((S.globalData z).state t) 0 < S.reads.awarenessBar ∧
        (S.globalData z).pulse t 0 = 0) ∧
      mindRelation ((S.globalData z).state (1/4)) 0 1 <
        mindRelation ((S.globalData z).state 2) 0 1 ∧
      S.reads.awarenessBar < actualTarget S 0 z (1/4) ∧
      actualTarget S 0 z 2 < S.reads.awarenessBar := by
  obtain ⟨g1, m1, p1, h1⟩ := searchClose_witness G hG
  refine ⟨g1, m1, p1, fun z hz ↦ ?_⟩
  obtain ⟨a, b, -, -, e, f, w⟩ := h1 z hz
  refine ⟨a, fun t ht ↦ ⟨(b t ht).1, ?_⟩, w, e, f⟩
  rw [(b t ht).2]; rfl

/-- 11.10 clause 2 (SW6); ORDER O13. Admission-and-adapter: experiment (its floor σ, gate g) and
a verified continuing reference R of its drift on horizon H, all writers and traces continuing.
Own conditions: the sought content i, a required level need, a time t at which the useful
transformed input J=R.useful i (positive there) and the rest of the pool L=R.rest i have
derivatives dJ, dL (the stated differentiable branch, or the a.e. derivative of the absolutely
continuous version). Supplied step: none. Conclusion, with k=dJ/J-dL/L: above the clipping
threshold (share J/(J+L)>g) the margin T_i-need has derivative JL/(J+L)²·k, positive exactly when
dL/L<dJ/J and negative exactly when dJ/J<dL/L; below it (share<g) the margin is locally constant;
at equality its right derivative is the positive part of JL/(J+L)²·k; the log reserve
log((1-q)J/(qL)) has derivative k for every q in (0,1); and with q=g+need<1, need>0, the log
reserve is positive exactly when the target exceeds need. -/
@[clause "11.10" 2]
theorem result_11_10_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N) (need : ℝ)
    {t dJ dL : ℝ} (hJ : HasDerivAt (R.useful i) dJ t) (hL : HasDerivAt (R.rest i) dL t)
    (hpos : 0 < R.useful i t) :
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    let Jt := R.useful i t
    let Lt := R.rest i t
    let rate := Jt * Lt / (Jt + Lt) ^ 2 * (dJ / Jt - dL / Lt)
    (g < Jt / (Jt + Lt) → HasDerivAt (fun s ↦ R.target i s - need) rate t ∧
        (0 < rate ↔ dL / Lt < dJ / Jt) ∧ (rate < 0 ↔ dJ / Jt < dL / Lt)) ∧
    (Jt / (Jt + Lt) < g → HasDerivAt (fun s ↦ R.target i s - need) 0 t) ∧
    (Jt / (Jt + Lt) = g →
      HasDerivWithinAt (fun s ↦ R.target i s - need) (max rate 0) (Ici t) t) ∧
    (∀ q, 0 < q → q < 1 → HasDerivAt
      (fun s ↦ Real.log ((1 - q) * R.useful i s / (q * R.rest i s))) (dJ / Jt - dL / Lt) t) ∧
    (0 < need → g + need < 1 →
      (0 < Real.log ((1 - (g + need)) * Jt / ((g + need) * Lt)) ↔ need < R.target i t)) :=
  result_11_10_clause_2_general experiment.toNoise R i need hJ hL hpos

/-- 11.10 clause 3 (SW7); ORDER O13. Admission-and-adapter: experiment and a verified
continuing reference R on horizon H, all of I-III and D4 continuing. Own conditions: an interval
(a,b) in [0,H] of fixed world input u and fixed focus mode q (the reference's input and mode
there). Supplied step: none; the coordinate rates are derived from the reference's own
integral equation. Conclusion, at almost every t in (a,b): every activity drift is ν(T_j-x_j) with
the complete target T_j; and whenever the drive has derivative Dv_l in the value array and the
residue derivative Dr_l in the traces (the stated branches), each complete raw input I_l has
derivative Dv_l(v̇_l)+Dr_l(ṙ_l)+Σ_j(Ẇ_lj x_j+W_lj ẋ_j), Ẇ the full II drift with both writers,
v̇ the full III drift, ṙ the D4 drift; with ψ' the transform's derivative at each input, the
useful input J_i has derivative ψ'_iİ_i and the rest of the pool Σ_{l≠i}ψ'_lİ_l, the whole
outgoing column of every returned competitor included. -/
@[clause "11.10" 3]
theorem result_11_10_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ H) (u q : Fin N → ℝ) (fixed : ∀ s ∈ Ioo a b, R.input s = u ∧ R.mode s = q) :
    let d := experiment.data.toPhysicalBrownianData.data
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let drift := fun s ↦ assembledDrift d u q (st s)
    let I := fun (l : Fin N) (s : ℝ) ↦ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue (st s) j))
      (fun j ↦ d.residue (mindTrace (st s) j)) (mindRelation (st s)) (mindActivity (st s)) l
    ∀ᵐ t, t ∈ Ioo a b →
      (∀ j, drift t (.inr (.inl j)) = d.activity.ν * (R.target j t - mindActivity (st t) j)) ∧
      ∀ (Dv : Fin N → (Fin n → T → ℝ) →L[ℝ] ℝ) (Dr : Fin N → (Λ → ℝ) →L[ℝ] ℝ) (ψ' : Fin N → ℝ),
      (∀ l, HasFDerivAt (d.drive (u l) (q l)) (Dv l) (mindValue (st t) l)) →
      (∀ l, HasFDerivAt d.residue (Dr l) (mindTrace (st t) l)) →
      (∀ l, HasDerivAt (I l) (Dv l (fun b τ ↦ drift t (.inr (.inr (.inl (l, b, τ))))) +
          Dr l (fun r ↦ drift t (.inr (.inr (.inr (l, r))))) +
          ∑ j, (drift t (.inl (l, j)) * mindActivity (st t) j +
            mindRelation (st t) l j * drift t (.inr (.inl j)))) t) ∧
      ((∀ l, HasDerivAt d.transform.ψ (ψ' l) (I l t)) → ∀ i,
        HasDerivAt (R.useful i) (ψ' i * (Dv i (fun b τ ↦ drift t (.inr (.inr (.inl (i, b, τ))))) +
          Dr i (fun r ↦ drift t (.inr (.inr (.inr (i, r))))) +
          ∑ j, (drift t (.inl (i, j)) * mindActivity (st t) j +
            mindRelation (st t) i j * drift t (.inr (.inl j))))) t ∧
        HasDerivAt (R.rest i) (∑ l ∈ Finset.univ.erase i, ψ' l *
          (Dv l (fun b τ ↦ drift t (.inr (.inr (.inl (l, b, τ))))) +
          Dr l (fun r ↦ drift t (.inr (.inr (.inr (l, r))))) +
          ∑ j, (drift t (.inl (l, j)) * mindActivity (st t) j +
            mindRelation (st t) l j * drift t (.inr (.inl j))))) t) :=
  result_11_10_clause_3_general experiment.toNoise R ha hb u q fixed

/-- 11.10 clause 3 (SW6-SW7, the absolutely continuous version); ORDER O15. Admission-and-adapter:
experiment (its admitted Lipschitz bounds on bounded sets) and a verified continuing reference R
on horizon H, all of I-III and D4 continuing. Own conditions: an interval [a,b] in [0,H] whose
interior has fixed world input u and fixed focus mode q (the reference's own between events),
and a content i. Supplied step: none; no derivative of the drive, residue or transform is
assumed. Conclusion: on (a,b) the useful input J_i and the rest of the pool H_i are their
fixed-input, fixed-mode versions; every complete raw input, J_i and H_i are absolutely
continuous on [a,b] (merely Lipschitz branches included); at almost every t in (a,b) J_i and
H_i have derivatives, the a.e. rates whose integrals are their changes, carrying both writers,
III and D4 through the reference's complete drift; and when J_i>0 on [a,b], for every θ in (0,1)
the log reserve log((1-θ)J_i/(θH_i)) has derivative J̇_i/J_i-Ḣ_i/H_i at almost every t in (a,b)
(SW6) and changes by the integral of that difference. -/
@[clause "11.10" 3]
theorem result_11_10_clause_3_ac (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) (u q : Fin N → ℝ)
    (fixed : ∀ s ∈ Ioo a b, R.input s = u ∧ R.mode s = q) (i : Fin N) :
    let Jf := R.fixedUseful u q i
    let Hf := R.fixedRest u q i
    (∀ s ∈ Ioo a b, R.useful i s = Jf s ∧ R.rest i s = Hf s) ∧
    (∀ l, AbsolutelyContinuousOnInterval (R.fixedInput u q l) a b) ∧
    AbsolutelyContinuousOnInterval Jf a b ∧ AbsolutelyContinuousOnInterval Hf a b ∧
    (∀ᵐ t, t ∈ Ioo a b →
      HasDerivAt (R.useful i) (deriv Jf t) t ∧ HasDerivAt (R.rest i) (deriv Hf t) t) ∧
    (∀ t ∈ Icc a b, Jf t = Jf a + (∫ s in a..t, deriv Jf s) ∧
      Hf t = Hf a + ∫ s in a..t, deriv Hf s) ∧
    ((∀ t ∈ Icc a b, 0 < Jf t) → ∀ θ, 0 < θ → θ < 1 →
      (∀ᵐ t, t ∈ Ioo a b →
        HasDerivAt (fun s ↦ Real.log ((1 - θ) * R.useful i s / (θ * R.rest i s)))
          (deriv Jf t / Jf t - deriv Hf t / Hf t) t) ∧
      ∀ t ∈ Icc a b, Real.log ((1 - θ) * Jf t / (θ * Hf t)) =
        Real.log ((1 - θ) * Jf a / (θ * Hf a)) +
          ∫ s in a..t, (deriv Jf s / Jf s - deriv Hf s / Hf s)) :=
  result_11_10_clause_3_ac_general experiment.toNoise R ha hab hb u q fixed i

/-- 11.10 clause 4 (SW8); ORDER O15. Admission-and-adapter: none (the log reserves of a cue
family are scalar functions of time). Own conditions: a finite nonempty cue family s, each
member's log reserve absolutely continuous on [0,H] (no uncharged mode jump; merely Lipschitz
branches included) with certified almost-everywhere rate bounds -d⁺_j≤l̇_j≤-d⁻_j, d⁻_j>0, on the
whole interval. Supplied step: none. Conclusion: at every time of [0,H] before
max_j[l_j(0)]₊/d⁺_j some cue still has a positive reserve, and at every time from
max_j[l_j(0)]₊/d⁻_j every reserve is nonpositive: the first loss of all target margins lies
between the two clocks; initially nonpositive members stay nonpositive. -/
@[clause "11.10" 4]
theorem result_11_10_clause_4_loss {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (reserve : I → ℝ → ℝ) (dlo dhi : I → ℝ) {H : ℝ}
    (hac : ∀ j ∈ s, AbsolutelyContinuousOnInterval (reserve j) 0 H)
    (hb : ∀ j ∈ s, ∀ᵐ u, u ∈ Icc 0 H →
      -dhi j ≤ deriv (reserve j) u ∧ deriv (reserve j) u ≤ -dlo j)
    (hlo : ∀ j ∈ s, 0 < dlo j) :
    (∀ t ∈ Icc 0 H, t < s.sup' hs (fun j ↦ max (reserve j 0) 0 / dhi j) →
      ∃ j ∈ s, 0 < reserve j t) ∧
    (∀ t ∈ Icc 0 H, s.sup' hs (fun j ↦ max (reserve j 0) 0 / dlo j) ≤ t →
      ∀ j ∈ s, reserve j t ≤ 0) :=
  reserve_family_loss_ac s hs reserve dlo dhi hac hb hlo

/-- 11.10 clauses 4 and 5 (SW10, the surviving-support test); ORDER O13. Admission-and-adapter:
experiment (gate g) and a verified continuing reference R. Own conditions: content i, need>0
with g+need<1 (ϑ=g+need), and on [0,Hb] the complete envelopes J⁻≤J_i≤J⁺ of useful input and
H^∞⁻+H^ex⁻e^{-χ⁺t}≤H_i≤H^∞⁺+H^ex⁺e^{-χ⁻t} of the rest of the pool, excess bounds nonnegative and
decay rates positive. Supplied step: none. Conclusion, with S₋=(1-ϑ)J⁻/ϑ-H^∞⁺ and
S₊=(1-ϑ)J⁺/ϑ-H^∞⁻: if S₋>0 the target exceeds need at every time after
log₊(H^ex⁺/S₋)/χ⁻ (return guaranteed); if S₊>0 the target is at most need at every time before
log₊(H^ex⁻/S₊)/χ⁺ (return excluded); if S₊≤0 return is excluded throughout. -/
@[clause "11.10" 4 5]
theorem result_11_10_clause_4 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {need Hb Jlo Jhi Ilo Ihi Elo Ehi χlo χhi : ℝ}
    (hn : 0 < need) (hq : experiment.data.toPhysicalBrownianData.data.activity.g + need < 1)
    (hElo : 0 ≤ Elo) (hEhi : 0 ≤ Ehi) (hχlo : 0 < χlo) (hχhi : 0 < χhi)
    (envelope : ∀ t ∈ Icc 0 Hb, Jlo ≤ R.useful i t ∧ R.useful i t ≤ Jhi ∧
      Ilo + Elo * Real.exp (-χhi * t) ≤ R.rest i t ∧
      R.rest i t ≤ Ihi + Ehi * Real.exp (-χlo * t)) :
    let ϑ := experiment.data.toPhysicalBrownianData.data.activity.g + need
    let Sm := (1 - ϑ) * Jlo / ϑ - Ihi
    let Sp := (1 - ϑ) * Jhi / ϑ - Ilo
    (0 < Sm → ∀ t ∈ Icc 0 Hb, max 0 (Real.log (Ehi / Sm)) / χlo < t → need < R.target i t) ∧
    (0 < Sp → ∀ t ∈ Icc 0 Hb, t < max 0 (Real.log (Elo / Sp)) / χhi → R.target i t ≤ need) ∧
    (Sp ≤ 0 → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) :=
  result_11_10_clause_4_general experiment.toNoise R i hn hq hElo hEhi hχlo hχhi envelope

/-- 11.10 clause 5 (SW9, SW2); ORDER O13. Admission-and-adapter: experiment and a verified
continuing reference R on horizon H. Own conditions: content ℓ and times 0≤t0≤t≤H. Supplied
step: none. Conclusion: every relation changes from t0 to t by exactly the integral of its full
II drift with both writers (no autonomous return to an earlier value); and if ℓ's complete target
is zero throughout (t0,t] its activity is x(t0)e^{-ν(t-t0)} and each trace is
r(t0)e^{-λ(t-t0)}+λx(t0)(e^{-ν(t-t0)}-e^{-λ(t-t0)})/(λ-ν) (λx(t0)(t-t0)e^{-λ(t-t0)} at λ=ν):
load fades only as the complete equations make it fade. -/
@[clause "11.10" 5]
theorem result_11_10_clause_5 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (ℓ : Fin N) {t0 t : ℝ}
    (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ H) :
    let d := experiment.data.toPhysicalBrownianData.data
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    (∀ i j, mindRelation (st t) i j = mindRelation (st t0) i j +
      ∫ s in t0..t, assembledDrift d (R.input s) (R.mode s) (st s) (.inl (i, j))) ∧
    ((∀ s ∈ Ioc t0 t, R.target ℓ s = 0) →
      mindActivity (st t) ℓ = mindActivity (st t0) ℓ * Real.exp (-d.activity.ν * (t - t0)) ∧
      ∀ l, mindTrace (st t) ℓ l = traceDecay (d.rate l) d.activity.ν (mindTrace (st t0) ℓ l)
        (mindActivity (st t0) ℓ) (t - t0)) :=
  result_11_10_clause_5_general experiment.toNoise R ℓ h0 ht hH

/-- 11.10 clause 7 (SW16); ORDER O15. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control (every writer continuing in the
reference; the control charges the integrated mismatch of the actual native focus history and
the reference's mode, Δq, whatever the entering clocks, pulse histories and selection delays).
Own conditions: the sought content i, the world input constant u for the actual run and the
reference, and L≥0 bounding the state sensitivity of i's complete target at input u and every
binary mode on the corridor's box. Supplied step: none. Conclusion: with probability at least
1-ε, every release whose cue has the native margins at its actual (possibly delayed) release
time selects that cue there; and at every t in [0,H] every coordinate is within E of the
reference, the actual complete target is within L·E of the target the actual mode gives at the
reference state, and within L·E+D_q of the reference target, D_q the target difference between
the actual and the reference mode at the reference state (zero where the modes agree); so a
reference margin beyond L·E+D_q on either side gives the actual mind the same side of need; for
every finite cue family (a changed family included) the best cue target moves by at most L·E;
and a reference activity beyond E on either side transfers. -/
@[clause "11.10" 7]
theorem result_11_10_clause_7 (C : AdmittedLearning Ω N n T Λ J) (i : Fin N)
    (u : Fin N → ℝ) {L need : ℝ} (hL : 0 ≤ L)
    (world : ∀ z, ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      (C.run.data.toPhysicalNoiseData.globalData z).input t = u)
    (referenceWorld : ∀ z, ∀ t ∈ Icc 0 (C.run.horizon : ℝ), (C.run.reference z).input t = u)
    (sensitivity : ∀ q x y, (∀ j, q j ∈ ({0, 1} : Set ℝ)) →
      ‖x‖ ≤ C.run.control.B + C.run.control.C → ‖y‖ ≤ C.run.control.B + C.run.control.C →
      |normalizedTarget C.run.data.toPhysicalNoiseData.data.activity.σ
          C.run.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs C.run.data.toPhysicalNoiseData.data u q x) i -
        normalizedTarget C.run.data.toPhysicalNoiseData.data.activity.σ
          C.run.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs C.run.data.toPhysicalNoiseData.data u q y) i| ≤ L * ‖x - y‖) :
    let d := C.run.data.toPhysicalNoiseData.data
    let Tq := fun (q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) ↦
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q x) i
    let xr := fun z t ↦ (C.run.reference z).path.IccExtend C.run.horizon.coe_nonneg t
    let Dq := fun z t ↦ |Tq ((C.run.data.toPhysicalNoiseData.globalData z).pulse t) (xr z t) -
      (C.run.reference z).target i t|
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k c, (C.run.focus z).release k ∈ Icc 0 (C.run.horizon : ℝ) →
        LearningFocusMargin C.run C.experiment.admission.attention_lipschitz z c
          ((C.run.focus z).release k) →
        ((C.run.focus z).search k).event = some ((C.run.focus z).release k, c)) ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (∀ j, |C.run.coordinate z j t - C.run.refCoordinate z j t| ≤ C.run.control.error) ∧
        |actualTarget C.run.data.toPhysicalNoiseData i z t -
          Tq ((C.run.data.toPhysicalNoiseData.globalData z).pulse t) (xr z t)| ≤
          L * C.run.control.error ∧
        ((C.run.data.toPhysicalNoiseData.globalData z).pulse t = (C.run.reference z).mode t →
          Dq z t = 0) ∧
        |actualTarget C.run.data.toPhysicalNoiseData i z t - (C.run.reference z).target i t| ≤
          L * C.run.control.error + Dq z t ∧
        (need + L * C.run.control.error + Dq z t < (C.run.reference z).target i t →
          need < actualTarget C.run.data.toPhysicalNoiseData i z t) ∧
        ((C.run.reference z).target i t < need - L * C.run.control.error - Dq z t →
          actualTarget C.run.data.toPhysicalNoiseData i z t < need) ∧
        (∀ F : Finset (Fin N), ∀ hF : F.Nonempty,
          |F.sup' hF (fun c ↦ Tq (attendedMode c)
              ((C.run.data.toPhysicalNoiseData.globalData z).state t)) -
            F.sup' hF (fun c ↦ Tq (attendedMode c) (xr z t))| ≤ L * C.run.control.error) ∧
        (need + C.run.control.error ≤ C.run.refCoordinate z (.inr (.inl i)) t →
          need ≤ C.run.coordinate z (.inr (.inl i)) t) ∧
        (C.run.refCoordinate z (.inr (.inl i)) t < need - C.run.control.error →
          C.run.coordinate z (.inr (.inl i)) t < need)} :=
  result_11_10_clause_7_general C.toNoise i u hL world referenceWorld sensitivity

/-- 11.10 clause 8 (SW1); ORDER O15. Admission-and-adapter: experiment (rate ν) and a verified
continuing reference R. Own conditions: content i and times 0≤t0≤t≤H, t0 the entry to a hold
(the native cue-access time, with the reference's activity and learned state there). Supplied
step:
none. Conclusion: (i) a complete target held at c on (t0,t] gives activity c+(x(t0)-c)e^{-ν(t-t0)},
reaching need exactly from the logarithmic time ν⁻¹log((c-x(t0))/(c-need)) when x(t0)<need<c;
(ii) targets at most c keep the activity at most that held curve (no switching beats holding the
best level), so a ceiling c≤need never brings a below-need activity to need; (iii) a target at
least need+2ε for ν⁻¹log((need+2ε)/ε) after t0 brings activity to need+ε, even from zero;
(iv) for evolving targets the activity at t is the convolution
e^{-ν(t-t0)}x(t0)+ν∫_{t0}^{t}e^{-ν(t-s)}T_i(s)ds of the complete target from the entry state. -/
@[clause "11.10" 8]
theorem result_11_10_clause_8 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {t0 t c need : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ H) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    ((∀ s ∈ Ioc t0 t, R.target i s = c) →
      x t = referenceActivity ν c (x t0) (t - t0) ∧
      (x t0 < need → need < c → (need ≤ x t ↔ passageTime ν c (x t0) need ≤ t - t0))) ∧
    ((∀ s ∈ Ioc t0 t, R.target i s ≤ c) →
      x t ≤ referenceActivity ν c (x t0) (t - t0) ∧ (x t0 < need → c ≤ need → x t < need)) ∧
    (∀ ε, 0 < ε → 0 ≤ need → t = t0 + Real.log ((need + 2 * ε) / ε) / ν →
      (∀ s ∈ Ioc t0 t, need + 2 * ε ≤ R.target i s) → need + ε ≤ x t) ∧
    x t = Real.exp (-ν * (t - t0)) * x t0 +
      ν * ∫ s in t0..t, Real.exp (-ν * (t - s)) * R.target i s :=
  result_11_10_clause_8_general experiment.toNoise R i h0 ht hH

/-- 11.10 clause 8 (SW1, native cue access, the actual mind); ORDER O17. Admission-and-adapter:
C, an admitted application with a continuing-learning reference and its corridor control.
Own conditions: the sought content i, a cue, and t_access (the native cue-access time, its own
awareness, score race and refractory wait included); for each realization on the corridor event,
some search k of the actual native schedule whose release is no later than a time t≤t_access at
which the cue has the native margins (aware and qualifying with the computed errors), the cue
also having them, and outranking by twice the score error, at every earlier time of that search
at which a rival could qualify (`LearningSearchAccess`: the cue may first qualify later within
the search than its release); need>0, ε>0; along the reference every writer continues and the
complete target of i is at least need+2ε on (t_access,t_access+ν⁻¹log((need+2ε)/ε)], within the
horizon; and the corridor error at most ε. Supplied step: none. Conclusion: with probability at
least 1-ε_prob the cue is natively selected in some search at a time from its release to
t_access, and i's actual activity reaches need by t_access+ν⁻¹log((need+2ε)/ε): actual awareness
pays the access time plus the activity integral. -/
@[clause "11.10" 8]
theorem result_11_10_clause_8_access (C : AdmittedLearning Ω N n T Λ J) (i cue : Fin N)
    {taccess need ε : ℝ} (hacc : 0 ≤ taccess) (hn : 0 < need) (hε : 0 < ε)
    (hreach : taccess + Real.log ((need + 2 * ε) / ε) /
      C.run.data.toPhysicalNoiseData.data.activity.ν ≤ C.run.horizon)
    (clearance : C.run.control.error ≤ ε)
    (access : ∀ z ∈ C.run.good, ∃ k, ∃ t ∈ Icc 0 taccess, (C.run.focus z).release k ≤ t ∧
      LearningSearchAccess C.run C.experiment.admission.attention_lipschitz z cue k t)
    (support : ∀ z ∈ C.run.good, ∀ s ∈ Ioc taccess (taccess + Real.log ((need + 2 * ε) / ε) /
      C.run.data.toPhysicalNoiseData.data.activity.ν),
        need + 2 * ε ≤ (C.run.reference z).target i s) :
    let Haware := taccess + Real.log ((need + 2 * ε) / ε) /
      C.run.data.toPhysicalNoiseData.data.activity.ν
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∃ k, ∃ s ∈ Icc ((C.run.focus z).release k) taccess,
        ((C.run.focus z).search k).event = some (s, cue)) ∧
      ∃ s ∈ Icc taccess Haware, need ≤ C.run.coordinate z (.inr (.inl i)) s} :=
  result_11_10_clause_8_access_general C.toNoise i cue hacc hn hε hreach clearance access support

/-! ### 11.11 -/

/-- 11.11 clause 1 (SE2-SE3); ORDER O15. Admission-and-adapter: experiment (the admitted mind's
constructed run: its world, native attention, every writer, value and trace, and its noise).
Own conditions: horizon H, content i, level a, two deterministic target functions lo, hi
(interval integrable on [0,H]; the least and greatest complete targets the continuing writes,
traces, values, pool and native events allow, which may change in time), and an event E
(measurable) of failure at most ε on which, at every time before the first actual hit of a, the
actual complete target of i, read from the rest of the mind, lies in [lo(t),hi(t)]. Supplied
step: none. Conclusion: with F[c] the probability that the reflected comparison with target
function c, the actual start and the actual activity innovation, hits a by H, the actual hit
probability by H lies between max(F[0],F[lo]-ε) and min(F[1-g],F[hi]+ε) (0 and 1-g the
universal constant targets); no conditioning on E. -/
@[clause "11.11" 1]
theorem result_11_11_clause_1 (experiment : AdmittedExperiment Ω N n T Λ J)
    (H : ℝ≥0) (i : Fin N) {a ε : ℝ} (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 H)
    (hhi : IntervalIntegrable hi volume 0 H) (E : Set Ω) (hE : MeasurableSet E)
    (hfail : experiment.data.μ.real Eᶜ ≤ ε)
    (enclosure : StoppedTargetPathEnclosure experiment.data.toPhysicalBrownianData H E i a lo hi) :
    let S := experiment.data.toPhysicalBrownianData
    let F := fun (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) ↦
      S.μ.real {z | scalarHit a (actualScalarOUPath S H i c hc z)}
    let P := S.μ.real {z | ∃ t ∈ Icc 0 (H : ℝ), a ≤ mindActivity ((S.globalData z).state t) i}
    max (F (fun _ ↦ 0) intervalIntegrable_const) (F lo hlo - ε) ≤ P ∧
      P ≤ min (F (fun _ ↦ 1 - S.data.activity.g) intervalIntegrable_const) (F hi hhi + ε) :=
  result_11_11_clause_1_general experiment.toNoise H i lo hi hlo hhi E hE hfail enclosure

/-- 11.11 clause 2 (SE14); ORDER O13. Admission-and-adapter: experiment and its constructed run.
Own conditions: content i, level a, and probability bounds P_low(t)≤Pr{hit by t}≤P_high(t) valid
at every t≥0 (the universal ones after any finite certificate ends). Supplied step: none; the
awareness time is the actual uncensored first time, infinite when never, and its measurability
is proved. Conclusion: ∫₀^∞(1-P_high)≤E t_hit≤∫₀^∞(1-P_low) (infinite values included), and the
first time the actual probability reaches π lies between the first times P_high and P_low reach
it (empty infima infinite). -/
@[clause "11.11" 2]
theorem result_11_11_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) (i : Fin N)
    (a : ℝ) (Plow Phigh : ℝ → ℝ)
    (bounds : ∀ t : ℝ, 0 ≤ t →
      Plow t ≤ experiment.data.μ.real {z | ∃ s ∈ Icc 0 t,
        a ≤ mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) i} ∧
      experiment.data.μ.real {z | ∃ s ∈ Icc 0 t,
        a ≤ mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) i} ≤
        Phigh t)
    (π : ℝ) :
    let τ := awarenessTime experiment.data.toPhysicalBrownianData i a
    let F := fun t : ℝ ↦ experiment.data.μ.real {z | ∃ s ∈ Icc 0 t,
      a ≤ mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) i}
    (∫⁻ t in Ioi 0, ENNReal.ofReal (1 - Phigh t)) ≤ ∫⁻ z, τ z ∂experiment.data.μ ∧
    ∫⁻ z, τ z ∂experiment.data.μ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (1 - Plow t) ∧
    (⨅ (t : ℝ≥0) (_ : π ≤ Phigh t), (t : ℝ≥0∞)) ≤ ⨅ (t : ℝ≥0) (_ : π ≤ F t), (t : ℝ≥0∞) ∧
    (⨅ (t : ℝ≥0) (_ : π ≤ F t), (t : ℝ≥0∞)) ≤ ⨅ (t : ℝ≥0) (_ : π ≤ Plow t), (t : ℝ≥0∞) :=
  result_11_11_clause_2_general experiment.toNoise i a Plow Phigh bounds π

/-- 11.11 clause 4 (SE7), on the mind's own noise on every draw; ORDER O25 (O23 at one
truncation). Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an
admitted instance whose noise amplitude reads its state, input and focus, C3, with its ground,
world and square-integrable start; its truncation is only the first of the levels) and the run on
the mind's own driver (`StateExperiment.own`: the limit of the levels' drivers, on almost every draw
a level's driver whose exit is beyond the experiment's horizon, so that the run is that level's run
on its own noise through that horizon, `StateExperiment.own_run`; after it the own driver is
constant). Own conditions: a horizon H > 0 (the innovation is the mind's own up to the
experiment's horizon); the sought
content i, its starting activity x⁰ on every draw; a level a; a nonnegative deterministic target
function c, interval integrable on [0,H]; and G > 0 bounding the Euclidean norm of i's activity
loading row at every admissible argument (general bounded activity loading, C1). Supplied step:
none. Conclusion, with x̄ the deterministic convolution of c from x⁰,
x̄(z) = x⁰e^{−νz} + ν∫₀^z e^{−ν(z−w)}c(w)dw, D its largest value on [0,H],
𝒱_G(H) = G²(e^{2νH} − 1)/(2ν), and F[c] the probability that the reflected comparison with target c,
the actual start and the mind's own activity innovation hits a by H:
[1 − 2e^{−[D−a]₊²/(8𝒱_G(H))}]₊ ≤ F[c] ≤ min{1, 2e^{−[a−D]₊²/(8𝒱_G(H))}}, SE7's F^lo and F^hi. The
comparison stays within twice its innovation's running maximum of x̄, and the own innovation reaches
b/2 by H with probability at most 2e^{−b²/(8G²H)} ≤ 2e^{−b²/(8𝒱_G(H))} (each level's innovation
has that tail, its integrand being at most G, and the chance that a level's exit falls before the
horizon tends to zero, `StateExperiment.own_tail`); no constant noise is substituted. -/
@[clause "11.11" 4]
theorem result_11_11_clause_4_state (experiment : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (hH : 0 < H) (i : Fin N) {a x0 G : ℝ} (hG : 0 < G)
    (hx0 : ∀ z, mindActivity (experiment.start.state z).val i = x0)
    (hrow : ∀ z ∈ instanceArgumentDomain,
      ∑ k, (experiment.mind.amplitude z (.inr (.inl i)) k) ^ 2 ≤ G ^ 2)
    (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 H) (hc0 : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ c t) :
    let S := experiment.own.data.toPhysicalNoiseData
    let ν := S.data.activity.ν
    let F := S.μ.real {z | scalarHit a (actualScalarOUPath S H i c hc z)}
    let D := sSup ((fun t ↦ expConv ν x0 c t) '' Icc 0 (H : ℝ))
    let V := G ^ 2 * (Real.exp (2 * ν * H) - 1) / (2 * ν)
    max 0 (1 - 2 * Real.exp (-(max (D - a) 0 ^ 2 / (8 * V)))) ≤ F ∧
      F ≤ min 1 (2 * Real.exp (-(max (a - D) 0 ^ 2 / (8 * V)))) := by
  intro S ν F D V
  have : IsProbabilityMeasure S.μ := experiment.ground.probability
  have hν : 0 < ν := S.data.activity.ν_pos
  have hG2 : 0 < G ^ 2 := by positivity
  -- the convolution attains its largest value D on [0,H]
  have hcont : ContinuousOn (expConv ν x0 c) (Icc 0 H) := by
    have := (expConv_integral (ν := ν) (x₀ := x0) H.coe_nonneg hc).1.continuousOn
    rwa [uIcc_of_le H.coe_nonneg] at this
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr H.coe_nonneg) hcont
  have hD : D = expConv ν x0 c tm := IsGreatest.csSup_eq
    ⟨⟨tm, htm, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  -- on a well-constructed draw, the comparison is within twice the innovation's excursion of x̄
  have hnear : ∀ z, S.Good z → ∀ (t : HorizonTime (H : ℝ)) (b : ℝ),
      (∀ s ≤ H, |experiment.ownPath s z (.inr (.inl i))| < b) →
      |actualScalarOUPath S H i c hc z t - expConv ν x0 c t| < 2 * b := by
    intro z hzG t b hb
    set φ := fun r : ℝ ↦ |(S.globalData z).driver r.toNNReal (.inr (.inl i))|
    have hφ : Continuous φ :=
      ((continuous_apply _).comp ((S.globalData z).driver.continuous.comp
        continuous_real_toNNReal)).abs
    obtain ⟨r0, hr0, hm0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr t.2.1)
      (hφ.continuousOn (s := Icc 0 (t : ℝ)))
    have hφb : ∀ r ∈ Icc 0 (H : ℝ), φ r < b := by
      intro r hr
      change |(S.globalData z).driver r.toNNReal (.inr (.inl i))| < b
      rw [experiment.own_driver_eq hzG]
      exact hb _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    have hδ : φ r0 < b := hφb r0 ⟨hr0.1, hr0.2.trans t.2.2⟩
    have hw : ∀ s, s ≤ t → |actualScalarDriver S H i z s -
        actualScalarDriver S H i z ⟨0, le_rfl, H.coe_nonneg⟩| ≤ φ r0 := by
      intro s hs
      rw [actualScalarDriver_apply, actualScalarDriver_apply]
      have h0 : (S.globalData z).driver ((0 : ℝ).toNNReal) = 0 := by
        rw [Real.toNNReal_zero]; exact (S.globalData z).driver_zero
      rw [h0, Pi.zero_apply, sub_zero]
      exact hm0 ⟨s.2.1, hs⟩
    have hs0 : 0 ≤ x0 := by rw [← hx0 z]; exact (S.start z).property.1 i
    have hdev := scalarOUPath_deviation H.coe_nonneg (actualScalarRate S) c hc hs0
      ((abs_nonneg _).trans (hm0 ⟨le_rfl, t.2.1⟩)) (actualScalarDriver S H i z) t hw
    rw [scalarOUPath_zero H.coe_nonneg _ c hc hc0 hs0] at hdev
    have hx0' : mindActivity (S.start z).val i = x0 := hx0 z
    have he : actualScalarOUPath S H i c hc z t =
        scalarOUPath H.coe_nonneg (actualScalarRate S) c hc x0 (actualScalarDriver S H i z) t := by
      simp only [actualScalarOUPath, hx0']
    rw [he]
    change |_ - expConv (actualScalarRate S : ℝ) x0 c t| < 2 * b
    linarith
  have hgood := physicalBrownian_good_ae S
  have hhitm : MeasurableSet {z | scalarHit a (actualScalarOUPath S H i c hc z)} :=
    scalarHit_measurable (actualScalarOUPath_measurable S H i c hc) a
  have hH' : (0 : ℝ) < H := hH
  constructor
  · refine max_le measureReal_nonneg ?_
    by_cases hDa : D ≤ a
    · rw [max_eq_right (by linarith)]
      have : (0 : ℝ) ^ 2 / (8 * V) = 0 := by simp
      rw [this, neg_zero, Real.exp_zero]
      linarith [measureReal_nonneg (μ := S.μ) (s := {z | scalarHit a
        (actualScalarOUPath S H i c hc z)})]
    · push Not at hDa
      rw [max_eq_left (by linarith)]
      have hb : 0 < (D - a) / 2 := by linarith
      have hsub : {z | scalarHit a (actualScalarOUPath S H i c hc z)}ᶜ ≤ᵐ[S.μ]
          {ω | ∃ s ≤ H, (D - a) / 2 ≤
            |experiment.ownPath s ω (.inr (.inl i))|} := by
        filter_upwards [hgood] with z hzG hz
        by_contra hno
        simp only [not_exists, not_and, not_le] at hno
        have h := hnear z hzG ⟨tm, htm⟩ _ hno
        refine hz ⟨⟨tm, htm⟩, ?_⟩
        have := (abs_lt.mp h).1
        rw [← hD] at this
        change a ≤ actualScalarOUPath S H i c hc z ⟨tm, htm⟩
        linarith
      have hc1 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub (μ := S.μ))
      have hcomp := probReal_add_probReal_compl (μ := S.μ) hhitm
      have hB := (experiment.own_tail (.inr (.inl i)) hG hrow H hb).trans
        (shortfall_exponent_le (d := D - a) hν hH' hG2)
      change S.μ.real _ ≤ _ at hB
      change 1 - 2 * Real.exp (-((D - a) ^ 2 / (8 * V))) ≤ F
      change S.μ.real _ ≤ S.μ.real _ at hc1
      linarith
  · refine le_min measureReal_le_one ?_
    by_cases hAD : a ≤ D
    · rw [max_eq_right (by linarith)]
      have : (0 : ℝ) ^ 2 / (8 * V) = 0 := by simp
      rw [this, neg_zero, Real.exp_zero]
      exact measureReal_le_one.trans (by norm_num)
    · push Not at hAD
      rw [max_eq_left (by linarith)]
      have hb : 0 < (a - D) / 2 := by linarith
      have hsub : {z | scalarHit a (actualScalarOUPath S H i c hc z)} ≤ᵐ[S.μ]
          {ω | ∃ s ≤ H, (a - D) / 2 ≤
            |experiment.ownPath s ω (.inr (.inl i))|} := by
        filter_upwards [hgood] with z hzG hz
        by_contra hno
        simp only [not_exists, not_and, not_le] at hno
        obtain ⟨t, ht⟩ := hz
        have h := hnear z hzG t _ hno
        have hle : expConv ν x0 c t ≤ D := hD ▸ hmax t.2
        have := (abs_lt.mp h).2
        linarith
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub (μ := S.μ))).trans
        ((experiment.own_tail (.inr (.inl i)) hG hrow H hb).trans
          (shortfall_exponent_le (d := a - D) hν hH' hG2))

/-! ### 11.12 -/

/-- 11.12 clause 1 (paragraph 4, the two strict constructions of opposite sign); ORDER O18.
Admission-and-adapter: a completed Brownian ground G of eight sources; nothing else. The two break
members are built from data and admitted by kernel-decided checks (`breakExperiment` on
`breakGrow_facts` and `breakDecay_facts`, the data in `Example/BreakGrowCertificate` and
`Example/BreakDecayCertificate`): two contents, the answer 0 and the cue 1, one trace (λ = 1), ψ =
[z]₊, R = 0, c(r) = r, D(u,q,v) = u + q/100, M = 1, β = 1/2, σ = 1, g = 1/10, ν = 1/100, α = 1/4, Y
= O = x with ι = ω = 1, no primary delivery, identity response, eight independent innovations of one
positive size; the break world u₀ = 0, u₁ = 1, no entering pulse; entering x₀ = 1/10, x₁ = 1/5, r₁ =
1/2, zero values, the answer's trace 1/100 (paragraph 4's 0 raised so the certificate's floor test
applies), every relation zero but W₀₁: 1/10 in the growth member, 1/2 in the decay member. Each
member's own reference is enclosed by a certificate the kernel checks, and carried to the actual run
by the corridor at error 10⁻⁵; the actual run's own native focus pulse is derived, not supplied.
Supplied step: none. Conclusion, for each member, an event of probability at least 99/100 on which:
throughout [0,1] the answer's activity is below the awareness bar and no content has a native focus
pulse (the answer unaware and unattended); the world input on [0,1) is u₀ = 0, u₁ = 1; and the
answer's complete raw input I₀ (drive, residue and every incoming link times its sender's activity,
both II writers acting throughout) is, at 3/4, strictly above its entering 1/50 in the growth
member, the rest of its pool σ + ψ(I₁) having risen too (the growth is not a hidden fall of
competition), and strictly below its entering 1/10 in the decay member. -/
@[clause "11.12" 1]
theorem result_11_12_clause_1 (G : EquationGround Ω (Fin 8)) (hG : CompletedEquationGround G) :
    (∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (breakExperiment breakGrow_facts G hG).data.toPhysicalBrownianData
      (∀ t ∈ Icc (0 : ℝ) 1, mindActivity ((S.globalData z).state t) 0 < S.reads.awarenessBar ∧
        (S.globalData z).pulse t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (S.globalData z).input t = ![0, 1]) ∧
      actualInput S z 0 0 = 1/50 ∧ 1/50 < actualInput S z (3/4) 0 ∧
      S.data.activity.σ + S.data.transform.ψ (actualInput S z 0 1) <
        S.data.activity.σ + S.data.transform.ψ (actualInput S z (3/4) 1)) ∧
    (∃ good : Set Ω, MeasurableSet good ∧ (99/100 : ℝ) ≤ G.μ.real good ∧ ∀ z ∈ good,
      let S := (breakExperiment breakDecay_facts G hG).data.toPhysicalBrownianData
      (∀ t ∈ Icc (0 : ℝ) 1, mindActivity ((S.globalData z).state t) 0 < S.reads.awarenessBar ∧
        (S.globalData z).pulse t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (S.globalData z).input t = ![0, 1]) ∧
      actualInput S z 0 0 = 1/10 ∧ actualInput S z (3/4) 0 < 1/10) :=
  ⟨breakGrow_witness G hG, breakDecay_witness G hG⟩

/-- 11.12 clause 1 (SB1's opposite signs on the two strict constructions); ORDER O20.
Admission-and-adapter: none beyond the two break members of paragraph 4 as rational data
(`breakGrowRational`, `breakDecayRational`, admitted by decided checks, `breakGrow_facts`,
`breakDecay_facts`), as in `result_11_12_clause_1`. Supplied step: none. Conclusion, on each
member's own reference (the data's unique physical solution, every writer, trace and value equation
retained, the break world u₀ = 0, u₁ = 1 with no focus on [0,1)): the answer's complete raw input
I₀ (drive, residue and every incoming link times its sender's activity) has at every time of (0,1)
the derivative 𝒢 = Σⱼ(Ẇ₀ⱼxⱼ + W₀ⱼẋⱼ), Ẇ the full II drift with both writers and ẋⱼ = ν(Tⱼ − xⱼ)
with the complete target (`breakRate`; the drive's rate is zero, the world constant and D(u,q,v) =
u + q/100 reading no value, and the residue is zero); that rate tends at entry to its value at the
start, 16337/5050000 > 0 in the growth member (the table's 3227/1010000 plus 1/25000 from the
answer's entering trace 1/100) and −173/42000 < 0 in the decay member; and for some δ ∈ (0,1) the
rate keeps that sign on [0,δ], on which the input strictly increases in the growth member and
strictly decreases in the decay member: the two constructions realize opposite signs of SB1's
reference rate. -/
@[clause "11.12" 1]
theorem result_11_12_clause_1_rates :
    breakRateQ breakGrowRational = 16337/5050000 ∧ breakRateQ breakDecayRational = -173/42000 ∧
    (let R := breakGrowRational.reference breakGrow_facts.admissible breakGrow_facts.wellPosed
     let st := fun s ↦
       R.path.IccExtend (breakGrowRational.horizon breakGrow_facts.wellPosed).coe_nonneg s
     let I := fun t ↦ rawInput (fun j ↦ (breakGrowRational.drift breakGrow_facts.admissible).drive
        (R.input t j) (R.mode t j) (mindValue (st t) j))
        (fun j ↦ (breakGrowRational.drift breakGrow_facts.admissible).residue (mindTrace (st t) j))
        (mindRelation (st t)) (mindActivity (st t)) 0
     (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt I (breakRate breakGrow_facts t) t) ∧
     Tendsto (breakRate breakGrow_facts) (𝓝[≥] 0) (𝓝 (16337/5050000)) ∧
     ∃ δ, 0 < δ ∧ δ < 1 ∧ (∀ t ∈ Icc 0 δ, 0 < breakRate breakGrow_facts t) ∧
       StrictMonoOn I (Icc 0 δ)) ∧
    (let R := breakDecayRational.reference breakDecay_facts.admissible breakDecay_facts.wellPosed
     let st := fun s ↦
       R.path.IccExtend (breakDecayRational.horizon breakDecay_facts.wellPosed).coe_nonneg s
     let I := fun t ↦ rawInput (fun j ↦ (breakDecayRational.drift breakDecay_facts.admissible).drive
        (R.input t j) (R.mode t j) (mindValue (st t) j))
        (fun j ↦
          (breakDecayRational.drift breakDecay_facts.admissible).residue (mindTrace (st t) j))
        (mindRelation (st t)) (mindActivity (st t)) 0
     (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt I (breakRate breakDecay_facts t) t) ∧
     Tendsto (breakRate breakDecay_facts) (𝓝[≥] 0) (𝓝 (-173/42000)) ∧
     ∃ δ, 0 < δ ∧ δ < 1 ∧ (∀ t ∈ Icc 0 δ, breakRate breakDecay_facts t < 0) ∧
       StrictAntiOn I (Icc 0 δ)) := by
  obtain ⟨hg, hd⟩ := breakRates_entry
  refine ⟨hg, hd, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := breakRate_sign breakGrow_facts
    rw [hg] at h2 h3
    push_cast at h2
    exact ⟨h1, h2, h3 (by norm_num)⟩
  · obtain ⟨h1, h2, -, h4⟩ := breakRate_sign breakDecay_facts
    rw [hd] at h2 h4
    push_cast at h2
    exact ⟨h1, h2, h4 (by norm_num)⟩

/-- 11.12 clause 2 (SB1); ORDER O13. Admission-and-adapter: experiment and a verified
continuing reference R on horizon H, all of I-III and D4 continuing. Own conditions: an interval
(a,b) in [0,H] of fixed world input u and fixed focus mode q (between world and native-mode
events). Supplied step: none. Conclusion, at almost every t in (a,b): each complete raw input
I_l has derivative Dv_l(v̇_l)+Dr_l(ṙ_l)+Σ_d(Ẇ_ld x_d+W_ld ν(T_d-x_d)) wherever the drive and
residue have derivatives Dv_l, Dr_l (the stated branches), Ẇ the full II drift with both writers
and ẋ_d=ν(T_d-x_d) with the complete target; so the answer's input grows, holds or decays exactly
as this complete rate is positive, zero or negative, unaware and unattended included; with the
transform's derivatives the useful input and the rest of the pool have the composed rates. -/
@[clause "11.12" 2]
theorem result_11_12_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ H) (u q : Fin N → ℝ) (fixed : ∀ s ∈ Ioo a b, R.input s = u ∧ R.mode s = q) :
    let d := experiment.data.toPhysicalBrownianData.data
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let drift := fun s ↦ assembledDrift d u q (st s)
    let I := fun (l : Fin N) (s : ℝ) ↦ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue (st s) j))
      (fun j ↦ d.residue (mindTrace (st s) j)) (mindRelation (st s)) (mindActivity (st s)) l
    ∀ᵐ t, t ∈ Ioo a b →
      (∀ j, drift t (.inr (.inl j)) = d.activity.ν * (R.target j t - mindActivity (st t) j)) ∧
      ∀ (Dv : Fin N → (Fin n → T → ℝ) →L[ℝ] ℝ) (Dr : Fin N → (Λ → ℝ) →L[ℝ] ℝ) (ψ' : Fin N → ℝ),
      (∀ l, HasFDerivAt (d.drive (u l) (q l)) (Dv l) (mindValue (st t) l)) →
      (∀ l, HasFDerivAt d.residue (Dr l) (mindTrace (st t) l)) →
      (∀ l, HasDerivAt (I l) (Dv l (fun b τ ↦ drift t (.inr (.inr (.inl (l, b, τ))))) +
          Dr l (fun r ↦ drift t (.inr (.inr (.inr (l, r))))) +
          ∑ j, (drift t (.inl (l, j)) * mindActivity (st t) j +
            mindRelation (st t) l j * drift t (.inr (.inl j)))) t) ∧
      ((∀ l, HasDerivAt d.transform.ψ (ψ' l) (I l t)) → ∀ i,
        HasDerivAt (R.useful i) (ψ' i * (Dv i (fun b τ ↦ drift t (.inr (.inr (.inl (i, b, τ))))) +
          Dr i (fun r ↦ drift t (.inr (.inr (.inr (i, r))))) +
          ∑ j, (drift t (.inl (i, j)) * mindActivity (st t) j +
            mindRelation (st t) i j * drift t (.inr (.inl j))))) t ∧
        HasDerivAt (R.rest i) (∑ l ∈ Finset.univ.erase i, ψ' l *
          (Dv l (fun b τ ↦ drift t (.inr (.inr (.inl (l, b, τ))))) +
          Dr l (fun r ↦ drift t (.inr (.inr (.inr (l, r))))) +
          ∑ j, (drift t (.inl (l, j)) * mindActivity (st t) j +
            mindRelation (st t) l j * drift t (.inr (.inl j))))) t) :=
  result_11_10_clause_3_general experiment.toNoise R ha hb u q fixed

/-- 11.12 clause 2 (SB1-SB2, a changing break world, merely Lipschitz branches); ORDER O15.
Admission-and-adapter: experiment (its admitted Lipschitz bounds on bounded sets) and a verified
continuing reference R on horizon H, all of I-III and D4 continuing. Own conditions: an interval
[a,b] in [0,H] (between world or native-mode events) on whose interior the reference's focus mode
is fixed at q and its world input follows a nonnegative path w absolutely continuous on [a,b] (a
changing break world), and the answer i. Supplied step: none; no derivative of the drive,
residue or transform is assumed. Conclusion: the answer's complete raw input I_i along the path
is absolutely continuous on [a,b] and changes between any two times by the integral of its a.e.
rate 𝒢_i (so it grows, holds or decays exactly as that integral is positive, zero or negative,
unaware and unattended included); and at almost every t in (a,b) it has that rate, every
activity drift is ν(T_d-x_d) with the complete target, and wherever the drive has a joint
derivative D in world input and value and the residue a derivative D_r and w_i a derivative u̇_i,
the rate is D(u̇_i,v̇_i)+D_r(ṙ_i)+Σ_d(Ẇ_id x_d+W_id ẋ_d): the D_u·u̇ term of the changing world,
the full III drift, the D4 drift and both II writers. -/
@[clause "11.12" 2]
theorem result_11_12_clause_2_ac (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) (w : ℝ → Fin N → ℝ) (q : Fin N → ℝ)
    (hw : ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w s j) a b)
    (hwnn : ∀ s ∈ Icc a b, 0 ≤ w s)
    (fixed : ∀ s ∈ Ioo a b, R.input s = w s ∧ R.mode s = q) (i : Fin N) :
    let d := experiment.data.toPhysicalBrownianData.data
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let I := R.pathInput w q i
    let drift := fun s ↦ assembledDrift d (w s) q (st s)
    AbsolutelyContinuousOnInterval I a b ∧
    (∀ t0 t1, a ≤ t0 → t0 ≤ t1 → t1 ≤ b → I t1 - I t0 = ∫ s in t0..t1, deriv I s) ∧
    ∀ᵐ t, t ∈ Ioo a b →
      HasDerivAt I (deriv I t) t ∧
      (∀ j, drift t (.inr (.inl j)) = d.activity.ν * (R.target j t - mindActivity (st t) j)) ∧
      ∀ (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ) (Dr : (Λ → ℝ) →L[ℝ] ℝ) (du : ℝ),
        HasFDerivAt (fun z : ℝ × (Fin n → T → ℝ) ↦ d.drive z.1 (q i) z.2) D
          (w t i, mindValue (st t) i) →
        HasFDerivAt d.residue Dr (mindTrace (st t) i) → HasDerivAt (fun s ↦ w s i) du t →
        HasDerivAt I (D (du, fun b τ ↦ drift t (.inr (.inr (.inl (i, b, τ))))) +
          Dr (fun r ↦ drift t (.inr (.inr (.inr (i, r))))) +
          ∑ j, (drift t (.inl (i, j)) * mindActivity (st t) j +
            mindRelation (st t) i j * drift t (.inr (.inl j)))) t :=
  result_11_12_clause_2_ac_general experiment.toNoise R ha hab hb w q hw hwnn fixed i

/-- 11.12 clause 2 (SB1-SB2 across world and focus events); ORDER O15. Admission-and-adapter:
experiment and a verified continuing reference R. Own conditions: the answer i, events
0=e_0<…<e_K≤H, and on each open piece (e_k,e_(k+1)) a fixed focus mode q_k and a nonnegative world
input w_k absolutely continuous on the closed piece. Supplied step: none. Conclusion: the
reference's complete raw input I_i of the answer has an integrable a.e. rate on [0,e_K], and
inside piece k it equals its value entering the first piece plus the integral of that rate plus
the exact jumps of the drive, and so of the input, at the events up to that piece (each the next
piece's value there less the previous piece's): its change over any interval is its integrated
rate plus its input jumps, never a derivative taken through an event. -/
@[clause "11.12" 2]
theorem result_11_12_clause_2_events (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k) :
    let d := experiment.data.toPhysicalBrownianData.data
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let Iref := fun s ↦ rawInput (fun j ↦ d.drive (R.input s j) (R.mode s j) (mindValue (st s) j))
      (fun j ↦ d.residue (mindTrace (st s) j)) (mindRelation (st s)) (mindActivity (st s)) i
    let G := fun (k : ℕ) (t : ℝ) ↦ R.pathInput (w k) (q k) i t
    IntervalIntegrable (deriv Iref) volume 0 (e K) ∧
    ∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)),
      Iref t = G 0 0 + (∫ s in (0:ℝ)..t, deriv Iref s) +
        ∑ m ∈ Finset.Ioc 0 k, (G m (e m) - G (m - 1) (e m)) :=
  result_11_12_clause_2_events_general experiment.toNoise R i e he0 hlt hK w q hw hwnn fixed

/-- 11.12 clause 3 (SB4); ORDER O13. Admission-and-adapter: experiment (gate g) and a verified
continuing reference R. Own conditions: the answer i, need>0, the break entry t0 and an age t;
ϑ=g+need, shortfall D=ϑH_i(t0)-(1-ϑ)J_i(t0), support contribution U=(1-ϑ)(J_i(t)-J_i(t0)) and
load contribution L=ϑ(H_i(t0)-H_i(t)) along the same full trajectory. Supplied step: none.
Conclusion: the target exceeds need exactly when (1-ϑ)J_i-ϑH_i>0, exactly when U+L>D (zero input
and clipping included); and the four outcomes (load alone suffices, support alone suffices, both
routes, no restoration) are exactly the displayed conditions, disjoint and exhaustive, with the
two meanings of "both" (jointly necessary; either sufficient) kept apart. -/
@[clause "11.12" 3]
theorem result_11_12_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {need t t0 : ℝ} (hn : 0 < need) :
    let ϑ := experiment.data.toPhysicalBrownianData.data.activity.g + need
    let D := ϑ * R.rest i t0 - (1 - ϑ) * R.useful i t0
    let U := (1 - ϑ) * (R.useful i t - R.useful i t0)
    let L := ϑ * (R.rest i t0 - R.rest i t)
    (need < R.target i t ↔ 0 < (1 - ϑ) * R.useful i t - ϑ * R.rest i t) ∧
    (need < R.target i t ↔ D < U + L) ∧
    (breakRoute U L D = .load ↔ D < U + L ∧ D < L ∧ U ≤ D) ∧
    (breakRoute U L D = .support ↔ D < U + L ∧ D < U ∧ L ≤ D) ∧
    (breakRoute U L D = .both ↔ D < U + L ∧ ((U ≤ D ∧ L ≤ D) ∨ (D < U ∧ D < L))) ∧
    (breakRoute U L D = .none ↔ U + L ≤ D) :=
  result_11_12_clause_3_general experiment.toNoise R i hn

/-- 11.12 clause 4 (SB5-SB6); ORDER O13. Admission-and-adapter: experiment (gate g) and a verified
continuing reference R. Own conditions: the answer i, need>0, on [0,Hb] the useful input and rest of
the pool differentiable with certified rate bounds γU⁻≤(1-ϑ)J̇≤γU⁺, γL⁻≤-ϑḢ≤γL⁺ (no omitted jump).
Supplied step: none. Conclusion, with D, U, L from break entry 0: U and L lie between their rate
bounds times t; restoration at t is D<U+L; no restoration before D/(γU⁺+γL⁺) (D≥0, positive sum) and
restoration after D/(γU⁻+γL⁻) (positive sum, either rate may be negative); and the isolated support
and load diagnostics have the brackets D/γ⁺, D/γ⁻. At constant noise this is the corner; on the
mind's own noise, result_11_12_clause_4_state. -/
@[clause "11.12" 4]
theorem result_11_12_clause_4 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {need Hb γUlo γUhi γLlo γLhi : ℝ} (hn : 0 < need) (dJ dH : ℝ → ℝ)
    (hJ : ∀ s ∈ Icc 0 Hb, HasDerivAt (R.useful i) (dJ s) s)
    (hH : ∀ s ∈ Icc 0 Hb, HasDerivAt (R.rest i) (dH s) s)
    (rates : ∀ s ∈ Icc 0 Hb,
      γUlo ≤ (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) * dJ s ∧
      (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) * dJ s ≤ γUhi ∧
      γLlo ≤ -(experiment.data.toPhysicalBrownianData.data.activity.g + need) * dH s ∧
      -(experiment.data.toPhysicalBrownianData.data.activity.g + need) * dH s ≤ γLhi) :
    let ϑ := experiment.data.toPhysicalBrownianData.data.activity.g + need
    let D := ϑ * R.rest i 0 - (1 - ϑ) * R.useful i 0
    let U := fun t ↦ (1 - ϑ) * (R.useful i t - R.useful i 0)
    let L := fun t ↦ ϑ * (R.rest i 0 - R.rest i t)
    (∀ t ∈ Icc 0 Hb, γUlo * t ≤ U t ∧ U t ≤ γUhi * t ∧ γLlo * t ≤ L t ∧ L t ≤ γLhi * t) ∧
    (∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ D < U t + L t)) ∧
    (0 ≤ D → 0 < γUhi + γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / (γUhi + γLhi) → R.target i t ≤ need) ∧
    (0 < γUlo + γLlo → ∀ t ∈ Icc 0 Hb, D / (γUlo + γLlo) < t → need < R.target i t) ∧
    (0 ≤ D → 0 < γUhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γUhi → U t ≤ D) ∧
    (0 < γUlo → ∀ t ∈ Icc 0 Hb, D / γUlo < t → D < U t) ∧
    (0 ≤ D → 0 < γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γLhi → L t ≤ D) ∧
    (0 < γLlo → ∀ t ∈ Icc 0 Hb, D / γLlo < t → D < L t) :=
  result_11_12_clause_4_general experiment.toNoise R i hn dJ dH hJ hH rates

/-- 11.12 clause 4 (SB5-SB6), on the mind's own noise; ORDER O23. Admission-and-adapter: experiment
on the mind's own noise (StateExperiment: an admitted instance whose noise amplitude reads its
state, input and focus, C3, with its ground, world, square-integrable start and the bridge's
truncation radius and input clamp; its run is the bridge's state up to the exit) (gate g) and a
verified continuing reference R. Own conditions: the answer i, need>0, on [0,Hb] the useful input
and rest of the pool differentiable with certified rate bounds γU⁻≤(1-ϑ)J̇≤γU⁺, γL⁻≤-ϑḢ≤γL⁺ (no
omitted jump). Supplied step: none. Conclusion, with D, U, L from break entry 0: U and L lie between
their rate bounds times t; restoration at t is D<U+L; no restoration before D/(γU⁺+γL⁺) (D≥0,
positive sum) and restoration after D/(γU⁻+γL⁻) (positive sum, either rate may be negative); and the
isolated support and load diagnostics have the brackets D/γ⁺, D/γ⁻. -/
@[clause "11.12" 4]
theorem result_11_12_clause_4_state (experiment : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need Hb γUlo γUhi γLlo γLhi : ℝ} (hn : 0 < need) (dJ dH : ℝ → ℝ)
    (hJ : ∀ s ∈ Icc 0 Hb, HasDerivAt (R.useful i) (dJ s) s)
    (hH : ∀ s ∈ Icc 0 Hb, HasDerivAt (R.rest i) (dH s) s)
    (rates : ∀ s ∈ Icc 0 Hb,
      γUlo ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) * dJ s ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) * dJ s ≤ γUhi ∧
      γLlo ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) * dH s ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) * dH s ≤ γLhi) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let D := ϑ * R.rest i 0 - (1 - ϑ) * R.useful i 0
    let U := fun t ↦ (1 - ϑ) * (R.useful i t - R.useful i 0)
    let L := fun t ↦ ϑ * (R.rest i 0 - R.rest i t)
    (∀ t ∈ Icc 0 Hb, γUlo * t ≤ U t ∧ U t ≤ γUhi * t ∧ γLlo * t ≤ L t ∧ L t ≤ γLhi * t) ∧
    (∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ D < U t + L t)) ∧
    (0 ≤ D → 0 < γUhi + γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / (γUhi + γLhi) → R.target i t ≤ need) ∧
    (0 < γUlo + γLlo → ∀ t ∈ Icc 0 Hb, D / (γUlo + γLlo) < t → need < R.target i t) ∧
    (0 ≤ D → 0 < γUhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γUhi → U t ≤ D) ∧
    (0 < γUlo → ∀ t ∈ Icc 0 Hb, D / γUlo < t → D < U t) ∧
    (0 ≤ D → 0 < γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γLhi → L t ≤ D) ∧
    (0 < γLlo → ∀ t ∈ Icc 0 Hb, D / γLlo < t → D < L t) :=
  result_11_12_clause_4_general experiment.toNoise R i hn dJ dH hJ hH rates

/-- 11.12 clause 4 (SB5-SB6, rates, integrated bounds and jumps); ORDER O17. Admission-and-adapter:
experiment (its admitted Lipschitz bounds on bounded sets) and a verified continuing reference R.
Own conditions: the answer i, need>0, ϑ=g+need; event times 0=e_0<e_1<…<e_K≤H, and on each open
piece (e_k,e_(k+1)) the reference's focus mode fixed at q_k and its world input following a
nonnegative path w_k absolutely continuous on the closed piece (an absolutely continuous varying
break world between world or native-mode events; at an event the drive, every input and the pool
jump); integrable rate-bound functions γ (time dependent) with γ_U⁻≤(1-ϑ)J̇_k≤γ_U⁺ and
γ_L⁻≤-ϑḢ_k≤γ_L⁺ almost everywhere on every piece (J_k, H_k the piece's useful input and rest of the
pool along w_k, their a.e. composition rates, the D_u·u̇ route of the moving world inside); and
bounds on the support and load jumps (1-ϑ)(J_k-J_(k-1))(e_k), -ϑ(H_k-H_(k-1))(e_k) at each event.
Supplied step: none. Conclusion, with D the entering shortfall, U and L the support and load
contributions along the same full trajectory: at every time of every closed piece, event times
included, U and L lie between their integrated rate bounds plus their summed jump bounds; the
piece's complete target T_k (world input w_k, mode q_k) exceeds need exactly when D<U+L (SB4); the
upper totals at most D exclude restoration and lower totals above D guarantee it (so the first roots
of the integrated bounds bracket t_back); the reference's own target is T_k at every time its input
and mode are the piece's (every interior time, and at an event time the side whose input and mode
the reference takes there); and the isolated support and load diagnostics have the same brackets
(SB5-SB6). At constant noise this is the corner; on the mind's own noise,
result_11_12_clause_4_events_state. -/
@[clause "11.12" 4]
theorem result_11_12_clause_4_events (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (hLhi : IntervalIntegrable γLhi volume 0 (e K)) (jUlo jUhi jLlo jLhi : ℕ → ℝ)
    (rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ∧
      (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ∧
      -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ≤ γLhi s)
    (jumps : ∀ k, 0 < k → k < K →
      jUlo k ≤ (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jUhi k ∧
      jLlo k ≤ -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jLhi k) :
    let d := experiment.data.toPhysicalBrownianData.data
    let ϑ := d.activity.g + need
    let Tk := fun k t ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k t) (q k) (R.path.IccExtend H.coe_nonneg t)) i
    let J0 := R.pathUseful (w 0) (q 0) i 0
    let H0 := R.pathRest (w 0) (q 0) i 0
    let D := ϑ * H0 - (1 - ϑ) * J0
    let U := fun k t ↦ (1 - ϑ) * (R.pathUseful (w k) (q k) i t - J0)
    let L := fun k t ↦ ϑ * (H0 - R.pathRest (w k) (q k) i t)
    let Ulo := fun k t ↦ (∫ s in (0:ℝ)..t, γUlo s) + ∑ m ∈ Finset.Ioc 0 k, jUlo m
    let Uhi := fun k t ↦ (∫ s in (0:ℝ)..t, γUhi s) + ∑ m ∈ Finset.Ioc 0 k, jUhi m
    let Llo := fun k t ↦ (∫ s in (0:ℝ)..t, γLlo s) + ∑ m ∈ Finset.Ioc 0 k, jLlo m
    let Lhi := fun k t ↦ (∫ s in (0:ℝ)..t, γLhi s) + ∑ m ∈ Finset.Ioc 0 k, jLhi m
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (Ulo k t ≤ U k t ∧ U k t ≤ Uhi k t) ∧ (Llo k t ≤ L k t ∧ L k t ≤ Lhi k t) ∧
      (need < Tk k t ↔ D < U k t + L k t) ∧
      (Uhi k t + Lhi k t ≤ D → Tk k t ≤ need) ∧ (D < Ulo k t + Llo k t → need < Tk k t) ∧
      (R.input t = w k t ∧ R.mode t = q k → R.target i t = Tk k t) ∧
      (Uhi k t ≤ D → U k t ≤ D) ∧ (D < Ulo k t → D < U k t) ∧
      (Lhi k t ≤ D → L k t ≤ D) ∧ (D < Llo k t → D < L k t) :=
  result_11_12_clause_4_events_general experiment.toNoise R i hn e he0 hlt hK w q hw hwnn fixed
    γUlo γUhi γLlo γLhi hUlo hUhi hLlo hLhi jUlo jUhi jLlo jLhi rates jumps

/-- 11.12 clause 4 (SB5-SB6, rates, integrated bounds and jumps), on the mind's own noise; ORDER
O23. Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an admitted
instance whose noise amplitude reads its state, input and focus, C3, with its ground, world,
square-integrable start and the bridge's truncation radius and input clamp; its run is the bridge's
state up to the exit) (its admitted Lipschitz bounds on bounded sets) and a verified continuing
reference R. Own conditions: the answer i, need>0, ϑ=g+need; event times 0=e_0<e_1<…<e_K≤H, and on
each open piece (e_k,e_(k+1)) the reference's focus mode fixed at q_k and its world input following
a nonnegative path w_k absolutely continuous on the closed piece (an absolutely continuous varying
break world between world or native-mode events; at an event the drive, every input and the pool
jump); integrable rate-bound functions γ (time dependent) with γ_U⁻≤(1-ϑ)J̇_k≤γ_U⁺ and
γ_L⁻≤-ϑḢ_k≤γ_L⁺ almost everywhere on every piece (J_k, H_k the piece's useful input and rest of the
pool along w_k, their a.e. composition rates, the D_u·u̇ route of the moving world inside); and
bounds on the support and load jumps (1-ϑ)(J_k-J_(k-1))(e_k), -ϑ(H_k-H_(k-1))(e_k) at each event.
Supplied step: none. Conclusion, with D the entering shortfall, U and L the support and load
contributions along the same full trajectory: at every time of every closed piece, event times
included, U and L lie between their integrated rate bounds plus their summed jump bounds; the
piece's complete target T_k (world input w_k, mode q_k) exceeds need exactly when D<U+L (SB4); the
upper totals at most D exclude restoration and lower totals above D guarantee it (so the first roots
of the integrated bounds bracket t_back); the reference's own target is T_k at every time its input
and mode are the piece's (every interior time, and at an event time the side whose input and mode
the reference takes there); and the isolated support and load diagnostics have the same brackets
(SB5-SB6). -/
@[clause "11.12" 4]
theorem result_11_12_clause_4_events_state (experiment : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (hLhi : IntervalIntegrable γLhi volume 0 (e K)) (jUlo jUhi jLlo jLhi : ℕ → ℝ)
    (rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ≤ γLhi s)
    (jumps : ∀ k, 0 < k → k < K →
      jUlo k ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jUhi k ∧
      jLlo k ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jLhi k) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let Tk := fun k t ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k t) (q k) (R.path.IccExtend H.coe_nonneg t)) i
    let J0 := R.pathUseful (w 0) (q 0) i 0
    let H0 := R.pathRest (w 0) (q 0) i 0
    let D := ϑ * H0 - (1 - ϑ) * J0
    let U := fun k t ↦ (1 - ϑ) * (R.pathUseful (w k) (q k) i t - J0)
    let L := fun k t ↦ ϑ * (H0 - R.pathRest (w k) (q k) i t)
    let Ulo := fun k t ↦ (∫ s in (0:ℝ)..t, γUlo s) + ∑ m ∈ Finset.Ioc 0 k, jUlo m
    let Uhi := fun k t ↦ (∫ s in (0:ℝ)..t, γUhi s) + ∑ m ∈ Finset.Ioc 0 k, jUhi m
    let Llo := fun k t ↦ (∫ s in (0:ℝ)..t, γLlo s) + ∑ m ∈ Finset.Ioc 0 k, jLlo m
    let Lhi := fun k t ↦ (∫ s in (0:ℝ)..t, γLhi s) + ∑ m ∈ Finset.Ioc 0 k, jLhi m
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (Ulo k t ≤ U k t ∧ U k t ≤ Uhi k t) ∧ (Llo k t ≤ L k t ∧ L k t ≤ Lhi k t) ∧
      (need < Tk k t ↔ D < U k t + L k t) ∧
      (Uhi k t + Lhi k t ≤ D → Tk k t ≤ need) ∧ (D < Ulo k t + Llo k t → need < Tk k t) ∧
      (R.input t = w k t ∧ R.mode t = q k → R.target i t = Tk k t) ∧
      (Uhi k t ≤ D → U k t ≤ D) ∧ (D < Ulo k t → D < U k t) ∧
      (Lhi k t ≤ D → L k t ≤ D) ∧ (D < Llo k t → D < L k t) :=
  result_11_12_clause_4_events_general experiment.toNoise R i hn e he0 hlt hK w q hw hwnn fixed
    γUlo γUhi γLlo γLhi hUlo hUhi hLlo hLhi jUlo jUhi jLlo jLhi rates jumps

/-- 11.12 clause 4 (SB5-SB6 at the reference's own read, event points included); ORDER O20.
Admission-and-adapter: experiment (its admitted Lipschitz bounds on bounded sets) and a verified
continuing reference R. Own conditions: the answer i, need>0, ϑ=g+need; event times
0=e_0<e_1<…<e_K≤H, and on each open piece (e_k,e_(k+1)) the reference's focus mode fixed at q_k and
its world input following a nonnegative path w_k absolutely continuous on the closed piece;
integrable rate-bound functions γ with γ_U⁻≤(1-ϑ)J̇_k≤γ_U⁺ and γ_L⁻≤-ϑḢ_k≤γ_L⁺ almost everywhere on
every piece (J_k, H_k the piece's useful input and rest of the pool, the D_u·u̇ route inside); and,
at each event point, bounds on the jump of the support and load contributions out of the reference's
actual read there into the next piece (a_k, k<K) and from the previous piece into the actual read
there (b_k, 0<k≤K): the reference's read at an event is its own value, which need equal neither
side's limit. Supplied step: none. Conclusion, with the entering useful input and rest of the pool
the reference's own reads at 0, D=ϑH_i(0)-(1-ϑ)J_i(0), and U(t)=(1-ϑ)(J_i(t)-J_i(0)),
L(t)=ϑ(H_i(0)-H_i(t)) the support and load contributions of the reference's own read at t: U(0) =
L(0) = 0; at every time the reference's own target exceeds need exactly when D<U+L (SB4); inside
piece k, U and L lie between their integrated rate bounds plus the jump bounds out of e_0,…,e_k and
into e_1,…,e_k, and at the event point e_k between their integrated rate bounds plus the jump bounds
out of e_0,…,e_(k-1) and into e_1,…,e_k; at every such time the upper totals at most D exclude
restoration and lower totals above D guarantee it (so the first roots of the integrated bounds
bracket t_back), and the isolated support and load diagnostics have the same brackets. At constant
noise this is the corner; on the mind's own noise, result_11_12_clause_4_actual_state. -/
@[clause "11.12" 4]
theorem result_11_12_clause_4_actual (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (hLhi : IntervalIntegrable γLhi volume 0 (e K))
    (aUlo aUhi aLlo aLhi bUlo bUhi bLlo bLhi : ℕ → ℝ)
    (rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ∧
      (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ∧
      -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ≤ γLhi s)
    (outJump : ∀ k < K,
      aUlo k ≤ (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.useful i (e k)) ∧
      (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.useful i (e k)) ≤ aUhi k ∧
      aLlo k ≤ -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.rest i (e k)) ∧
      -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.rest i (e k)) ≤ aLhi k)
    (inJump : ∀ k, 0 < k → k ≤ K →
      bUlo k ≤ (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          (R.useful i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (experiment.data.toPhysicalBrownianData.data.activity.g + need)) *
          (R.useful i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ≤ bUhi k ∧
      bLlo k ≤ -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          (R.rest i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(experiment.data.toPhysicalBrownianData.data.activity.g + need) *
          (R.rest i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ≤ bLhi k) :
    let ϑ := experiment.data.toPhysicalBrownianData.data.activity.g + need
    let D := ϑ * R.rest i 0 - (1 - ϑ) * R.useful i 0
    let U := fun t ↦ (1 - ϑ) * (R.useful i t - R.useful i 0)
    let L := fun t ↦ ϑ * (R.rest i 0 - R.rest i t)
    let acc := fun (γ : ℝ → ℝ) (a b : ℕ → ℝ) (kA kB : ℕ) (t : ℝ) ↦
      (∫ s in (0:ℝ)..t, γ s) + ∑ m ∈ Finset.range kA, a m + ∑ m ∈ Finset.Ioc 0 kB, b m
    U 0 = 0 ∧ L 0 = 0 ∧ (∀ t, (need < R.target i t ↔ D < U t + L t)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)),
      (acc γUlo aUlo bUlo (k + 1) k t ≤ U t ∧ U t ≤ acc γUhi aUhi bUhi (k + 1) k t) ∧
      (acc γLlo aLlo bLlo (k + 1) k t ≤ L t ∧ L t ≤ acc γLhi aLhi bLhi (k + 1) k t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t + acc γLhi aLhi bLhi (k + 1) k t ≤ D →
        R.target i t ≤ need) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t + acc γLlo aLlo bLlo (k + 1) k t →
        need < R.target i t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t ≤ D → U t ≤ D) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t → D < U t) ∧
      (acc γLhi aLhi bLhi (k + 1) k t ≤ D → L t ≤ D) ∧
      (D < acc γLlo aLlo bLlo (k + 1) k t → D < L t)) ∧
    (∀ k, 0 < k → k ≤ K →
      (acc γUlo aUlo bUlo k k (e k) ≤ U (e k) ∧ U (e k) ≤ acc γUhi aUhi bUhi k k (e k)) ∧
      (acc γLlo aLlo bLlo k k (e k) ≤ L (e k) ∧ L (e k) ≤ acc γLhi aLhi bLhi k k (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) + acc γLhi aLhi bLhi k k (e k) ≤ D →
        R.target i (e k) ≤ need) ∧
      (D < acc γUlo aUlo bUlo k k (e k) + acc γLlo aLlo bLlo k k (e k) →
        need < R.target i (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) ≤ D → U (e k) ≤ D) ∧
      (D < acc γUlo aUlo bUlo k k (e k) → D < U (e k)) ∧
      (acc γLhi aLhi bLhi k k (e k) ≤ D → L (e k) ≤ D) ∧
      (D < acc γLlo aLlo bLlo k k (e k) → D < L (e k))) :=
  result_11_12_clause_4_actual_general experiment.toNoise R i hn e he0 hlt hK w q hw hwnn fixed
    γUlo γUhi γLlo γLhi hUlo hUhi hLlo hLhi aUlo aUhi aLlo aLhi bUlo bUhi bLlo bLhi rates outJump
    inJump

/-- 11.12 clause 4 (SB5-SB6 at the reference's own read, event points included), on the mind's own
noise; ORDER O23. Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an
admitted instance whose noise amplitude reads its state, input and focus, C3, with its ground,
world, square-integrable start and the bridge's truncation radius and input clamp; its run is the
bridge's state up to the exit) (its admitted Lipschitz bounds on bounded sets) and a verified
continuing reference R. Own conditions: the answer i, need>0, ϑ=g+need; event times
0=e_0<e_1<…<e_K≤H, and on each open piece (e_k,e_(k+1)) the reference's focus mode fixed at q_k and
its world input following a nonnegative path w_k absolutely continuous on the closed piece;
integrable rate-bound functions γ with γ_U⁻≤(1-ϑ)J̇_k≤γ_U⁺ and γ_L⁻≤-ϑḢ_k≤γ_L⁺ almost everywhere on
every piece (J_k, H_k the piece's useful input and rest of the pool, the D_u·u̇ route inside); and,
at each event point, bounds on the jump of the support and load contributions out of the reference's
actual read there into the next piece (a_k, k<K) and from the previous piece into the actual read
there (b_k, 0<k≤K): the reference's read at an event is its own value, which need equal neither
side's limit. Supplied step: none. Conclusion, with the entering useful input and rest of the pool
the reference's own reads at 0, D=ϑH_i(0)-(1-ϑ)J_i(0), and U(t)=(1-ϑ)(J_i(t)-J_i(0)),
L(t)=ϑ(H_i(0)-H_i(t)) the support and load contributions of the reference's own read at t: U(0) =
L(0) = 0; at every time the reference's own target exceeds need exactly when D<U+L (SB4); inside
piece k, U and L lie between their integrated rate bounds plus the jump bounds out of e_0,…,e_k and
into e_1,…,e_k, and at the event point e_k between their integrated rate bounds plus the jump bounds
out of e_0,…,e_(k-1) and into e_1,…,e_k; at every such time the upper totals at most D exclude
restoration and lower totals above D guarantee it (so the first roots of the integrated bounds
bracket t_back), and the isolated support and load diagnostics have the same brackets. -/
@[clause "11.12" 4]
theorem result_11_12_clause_4_actual_state (experiment : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (hLhi : IntervalIntegrable γLhi volume 0 (e K))
    (aUlo aUhi aLlo aLhi bUlo bUhi bLlo bLhi : ℕ → ℝ)
    (rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          deriv (R.pathUseful (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          deriv (R.pathRest (w k) (q k) i) s ≤ γLhi s)
    (outJump : ∀ k < K,
      aUlo k ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.useful i (e k)) ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.pathUseful (w k) (q k) i (e k) - R.useful i (e k)) ≤ aUhi k ∧
      aLlo k ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.rest i (e k)) ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.pathRest (w k) (q k) i (e k) - R.rest i (e k)) ≤ aLhi k)
    (inJump : ∀ k, 0 < k → k ≤ K →
      bUlo k ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.useful i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) *
          (R.useful i (e k) - R.pathUseful (w (k - 1)) (q (k - 1)) i (e k)) ≤ bUhi k ∧
      bLlo k ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.rest i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) *
          (R.rest i (e k) - R.pathRest (w (k - 1)) (q (k - 1)) i (e k)) ≤ bLhi k) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let D := ϑ * R.rest i 0 - (1 - ϑ) * R.useful i 0
    let U := fun t ↦ (1 - ϑ) * (R.useful i t - R.useful i 0)
    let L := fun t ↦ ϑ * (R.rest i 0 - R.rest i t)
    let acc := fun (γ : ℝ → ℝ) (a b : ℕ → ℝ) (kA kB : ℕ) (t : ℝ) ↦
      (∫ s in (0:ℝ)..t, γ s) + ∑ m ∈ Finset.range kA, a m + ∑ m ∈ Finset.Ioc 0 kB, b m
    U 0 = 0 ∧ L 0 = 0 ∧ (∀ t, (need < R.target i t ↔ D < U t + L t)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)),
      (acc γUlo aUlo bUlo (k + 1) k t ≤ U t ∧ U t ≤ acc γUhi aUhi bUhi (k + 1) k t) ∧
      (acc γLlo aLlo bLlo (k + 1) k t ≤ L t ∧ L t ≤ acc γLhi aLhi bLhi (k + 1) k t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t + acc γLhi aLhi bLhi (k + 1) k t ≤ D →
        R.target i t ≤ need) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t + acc γLlo aLlo bLlo (k + 1) k t →
        need < R.target i t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t ≤ D → U t ≤ D) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t → D < U t) ∧
      (acc γLhi aLhi bLhi (k + 1) k t ≤ D → L t ≤ D) ∧
      (D < acc γLlo aLlo bLlo (k + 1) k t → D < L t)) ∧
    (∀ k, 0 < k → k ≤ K →
      (acc γUlo aUlo bUlo k k (e k) ≤ U (e k) ∧ U (e k) ≤ acc γUhi aUhi bUhi k k (e k)) ∧
      (acc γLlo aLlo bLlo k k (e k) ≤ L (e k) ∧ L (e k) ≤ acc γLhi aLhi bLhi k k (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) + acc γLhi aLhi bLhi k k (e k) ≤ D →
        R.target i (e k) ≤ need) ∧
      (D < acc γUlo aUlo bUlo k k (e k) + acc γLlo aLlo bLlo k k (e k) →
        need < R.target i (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) ≤ D → U (e k) ≤ D) ∧
      (D < acc γUlo aUlo bUlo k k (e k) → D < U (e k)) ∧
      (acc γLhi aLhi bLhi k k (e k) ≤ D → L (e k) ≤ D) ∧
      (D < acc γLlo aLlo bLlo k k (e k) → D < L (e k))) :=
  result_11_12_clause_4_actual_general experiment.toNoise R i hn e he0 hlt hK w q hw hwnn fixed
    γUlo γUhi γLlo γLhi hUlo hUhi hLlo hLhi aUlo aUhi aLlo aLhi bUlo bUhi bLlo bLhi rates outJump
    inJump

/-- 11.12 clause 4 (SB3); ORDER O13. Admission-and-adapter: experiment (gate g) and a verified
continuing reference R. Own conditions: the answer i, need>0, on [0,Hb] constant useful input J0 and
rest of the pool H^∞+H^ex e^{-χt} with H^ex>0, χ>0. Supplied step: none. Conclusion: with
A=(1-ϑ)J0/ϑ-H^∞, if A>0 the target exceeds need exactly after t_load=χ⁻¹log(H^ex/A) (the infimum of
positive reach); if A≤0 there is no return in [0,Hb]. At constant noise this is the corner; on the
mind's own noise, result_11_12_clause_4_load_state. -/
@[clause "11.12" 4]
theorem result_11_12_clause_4_load (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {need J0 Hinf Hexc χ Hb : ℝ} (hn : 0 < need) (hexc : 0 < Hexc) (hχ : 0 < χ)
    (profile : ∀ s ∈ Icc 0 Hb, R.useful i s = J0 ∧ R.rest i s = Hinf + Hexc * Real.exp (-χ * s)) :
    let ϑ := experiment.data.toPhysicalBrownianData.data.activity.g + need
    let A := (1 - ϑ) * J0 / ϑ - Hinf
    (0 < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (Hexc / A) / χ < t)) ∧
    (A ≤ 0 → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) :=
  result_11_12_clause_4_load_general experiment.toNoise R i hn hexc hχ profile

/-- 11.12 clause 4 (SB3), on the mind's own noise; ORDER O23. Admission-and-adapter: experiment on
the mind's own noise (StateExperiment: an admitted instance whose noise amplitude reads its state,
input and focus, C3, with its ground, world, square-integrable start and the bridge's truncation
radius and input clamp; its run is the bridge's state up to the exit) (gate g) and a verified
continuing reference R. Own conditions: the answer i, need>0, on [0,Hb] constant useful input J0 and
rest of the pool H^∞+H^ex e^{-χt} with H^ex>0, χ>0. Supplied step: none. Conclusion: with
A=(1-ϑ)J0/ϑ-H^∞, if A>0 the target exceeds need exactly after t_load=χ⁻¹log(H^ex/A) (the infimum of
positive reach); if A≤0 there is no return in [0,Hb]. -/
@[clause "11.12" 4]
theorem result_11_12_clause_4_load_state (experiment : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need J0 Hinf Hexc χ Hb : ℝ} (hn : 0 < need) (hexc : 0 < Hexc) (hχ : 0 < χ)
    (profile : ∀ s ∈ Icc 0 Hb, R.useful i s = J0 ∧ R.rest i s = Hinf + Hexc * Real.exp (-χ * s)) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let A := (1 - ϑ) * J0 / ϑ - Hinf
    (0 < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (Hexc / A) / χ < t)) ∧
    (A ≤ 0 → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) :=
  result_11_12_clause_4_load_general experiment.toNoise R i hn hexc hχ profile

/-- 11.12 clause 4 (SB7); ORDER O13. Admission-and-adapter: experiment (gate g) and a verified
continuing reference R. Own conditions: the answer i, need>0 with g+need<1, on [0,Hb] support
J^∞-J^ex e^{-χs} and load H^∞+H^ex e^{-χs} (J^ex, H^ex ≥0, χ>0), shortfall D≥0. Supplied step: none.
Conclusion: with A=(1-ϑ)J^ex+ϑH^ex, if D<A restoration holds exactly after χ⁻¹log(A/(A-D)); if A≤D
there is none in [0,Hb]. At constant noise this is the corner; on the mind's own noise,
result_11_12_clause_4_closed_state. -/
@[clause "11.12" 4]
theorem result_11_12_clause_4_closed (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {need Jinf Jexc Hinf Hexc χ Hb : ℝ} (hn : 0 < need)
    (hq : experiment.data.toPhysicalBrownianData.data.activity.g + need < 1)
    (hJe : 0 ≤ Jexc) (hHe : 0 ≤ Hexc) (hχ : 0 < χ)
    (profile : ∀ s ∈ Icc 0 Hb, R.useful i s = Jinf - Jexc * Real.exp (-χ * s) ∧
      R.rest i s = Hinf + Hexc * Real.exp (-χ * s)) :
    let ϑ := experiment.data.toPhysicalBrownianData.data.activity.g + need
    let D := ϑ * R.rest i 0 - (1 - ϑ) * R.useful i 0
    let A := (1 - ϑ) * Jexc + ϑ * Hexc
    0 ≤ D → (D < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (A / (A - D)) / χ < t)) ∧
      (A ≤ D → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) :=
  result_11_12_clause_4_closed_general experiment.toNoise R i hn hq hJe hHe hχ profile

/-- 11.12 clause 4 (SB7), on the mind's own noise; ORDER O23. Admission-and-adapter: experiment on
the mind's own noise (StateExperiment: an admitted instance whose noise amplitude reads its state,
input and focus, C3, with its ground, world, square-integrable start and the bridge's truncation
radius and input clamp; its run is the bridge's state up to the exit) (gate g) and a verified
continuing reference R. Own conditions: the answer i, need>0 with g+need<1, on [0,Hb] support
J^∞-J^ex e^{-χs} and load H^∞+H^ex e^{-χs} (J^ex, H^ex ≥0, χ>0), shortfall D≥0. Supplied step: none.
Conclusion: with A=(1-ϑ)J^ex+ϑH^ex, if D<A restoration holds exactly after χ⁻¹log(A/(A-D)); if A≤D
there is none in [0,Hb]. -/
@[clause "11.12" 4]
theorem result_11_12_clause_4_closed_state (experiment : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need Jinf Jexc Hinf Hexc χ Hb : ℝ} (hn : 0 < need)
    (hq : experiment.data.toPhysicalNoiseData.data.activity.g + need < 1)
    (hJe : 0 ≤ Jexc) (hHe : 0 ≤ Hexc) (hχ : 0 < χ)
    (profile : ∀ s ∈ Icc 0 Hb, R.useful i s = Jinf - Jexc * Real.exp (-χ * s) ∧
      R.rest i s = Hinf + Hexc * Real.exp (-χ * s)) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let D := ϑ * R.rest i 0 - (1 - ϑ) * R.useful i 0
    let A := (1 - ϑ) * Jexc + ϑ * Hexc
    0 ≤ D → (D < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (A / (A - D)) / χ < t)) ∧
      (A ≤ D → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) :=
  result_11_12_clause_4_closed_general experiment.toNoise R i hn hq hJe hHe hχ profile

/-- 11.12 clause 5 (SB8); ORDER O13. Admission-and-adapter: experiment (rate ν) and a verified
continuing reference R. Own conditions: the answer i, an age t0≥0 after which a native
continuation supplies the complete target at least T_low>α+ε_x (α, ε_x>0) up to
H_aware=t0+ν⁻¹log(T_low/(T_low-α-ε_x))≤H. Supplied step: none. Conclusion: the reference activity
at H_aware is at least α+ε_x, even from zero entering activity, so the reference first reaches α
no later than H_aware: the extra activity time awareness requires after target return. -/
@[clause "11.12" 5]
theorem result_11_12_clause_5 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {t0 Tlow α εx : ℝ} (h0 : 0 ≤ t0) (hα : 0 < α) (hε : 0 < εx) (hT : α + εx < Tlow)
    (hH : t0 + Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalBrownianData.data.activity.ν ≤ H)
    (support : ∀ s ∈ Ioc t0 (t0 + Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalBrownianData.data.activity.ν), Tlow ≤ R.target i s) :
    let Haware := t0 + Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalBrownianData.data.activity.ν
    α + εx ≤ R.path.IccExtend H.coe_nonneg Haware (.inr (.inl i)) ∧
      ∃ s ∈ Icc t0 Haware, α ≤ R.path.IccExtend H.coe_nonneg s (.inr (.inl i)) :=
  result_11_12_clause_5_general experiment.toNoise R i h0 hα hε hT hH support

/-- 11.12 clause 6 (SB9); ORDER O15. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control (the control charges the integrated
mismatch of world input, Δu, a changed break world included, and of native focus, Δq, every
mismatched pulse interval included). Own conditions: the answer i, need>0, and L≥0 bounding the
state sensitivity of the signed reserve (1-ϑ)J_i-ϑH_i at every bounded nonnegative input and
binary mode on the corridor's box. Supplied step: none. Conclusion: with probability at least
1-ε every release whose cue has the native margins at its actual release time selects it there,
every coordinate is within E of the reference, and at every t in [0,H] the actual reserve is
within L·E+D_w+D_q of the reference reserve, D_w the reserve difference between the actual and
the reference world input at the actual state and D_q that between the actual and the reference
mode at the reference state, each zero where they agree; a reference reserve above L·E+D_w+D_q
puts the actual target above need and one below its negative keeps it at most need, and a
reference activity at least need+E gives actual activity at least need: the reference rate is a
reference rate, not the sign of every noisy increment. -/
@[clause "11.12" 6]
theorem result_11_12_clause_6 (C : AdmittedLearning Ω N n T Λ J) (i : Fin N)
    {L need : ℝ} (hL : 0 ≤ L) (hn : 0 < need)
    (sensitivity : ∀ u q x y, 0 ≤ u → ‖u‖ ≤ C.run.control.U → (∀ j, q j ∈ ({0, 1} : Set ℝ)) →
      ‖x‖ ≤ C.run.control.B + C.run.control.C → ‖y‖ ≤ C.run.control.B + C.run.control.C →
      |((1 - (C.run.data.toPhysicalNoiseData.data.activity.g + need)) *
          assembledInputs C.run.data.toPhysicalNoiseData.data u q x i -
        (C.run.data.toPhysicalNoiseData.data.activity.g + need) *
          (C.run.data.toPhysicalNoiseData.data.activity.σ + ∑ j ∈ Finset.univ.erase i,
            assembledInputs C.run.data.toPhysicalNoiseData.data u q x j)) -
       ((1 - (C.run.data.toPhysicalNoiseData.data.activity.g + need)) *
          assembledInputs C.run.data.toPhysicalNoiseData.data u q y i -
        (C.run.data.toPhysicalNoiseData.data.activity.g + need) *
          (C.run.data.toPhysicalNoiseData.data.activity.σ + ∑ j ∈ Finset.univ.erase i,
            assembledInputs C.run.data.toPhysicalNoiseData.data u q y j))| ≤ L * ‖x - y‖) :
    let d := C.run.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let Rv := fun (u q : Fin N → ℝ) (x : MindState (Fin N) n T Λ) ↦
      (1 - ϑ) * assembledInputs d u q x i -
        ϑ * (d.activity.σ + ∑ j ∈ Finset.univ.erase i, assembledInputs d u q x j)
    let xr := fun z t ↦ (C.run.reference z).path.IccExtend C.run.horizon.coe_nonneg t
    let refReserve := fun z t ↦ (1 - ϑ) * (C.run.reference z).useful i t -
      ϑ * (C.run.reference z).rest i t
    let G := fun z ↦ C.run.data.toPhysicalNoiseData.globalData z
    let Dw := fun z t ↦ |Rv ((G z).input t) ((G z).pulse t) ((G z).state t) -
      Rv ((C.run.reference z).input t) ((G z).pulse t) ((G z).state t)|
    let Dq := fun z t ↦ |Rv ((C.run.reference z).input t) ((G z).pulse t) (xr z t) -
      refReserve z t|
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ k c, (C.run.focus z).release k ∈ Icc 0 (C.run.horizon : ℝ) →
        LearningFocusMargin C.run C.experiment.admission.attention_lipschitz z c
          ((C.run.focus z).release k) →
        ((C.run.focus z).search k).event = some ((C.run.focus z).release k, c)) ∧
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        (∀ j, |C.run.coordinate z j t - C.run.refCoordinate z j t| ≤ C.run.control.error) ∧
        ((G z).input t = (C.run.reference z).input t → Dw z t = 0) ∧
        ((G z).pulse t = (C.run.reference z).mode t → Dq z t = 0) ∧
        |Rv ((G z).input t) ((G z).pulse t) ((G z).state t) - refReserve z t| ≤
          L * C.run.control.error + Dw z t + Dq z t ∧
        (L * C.run.control.error + Dw z t + Dq z t < refReserve z t →
          need < actualTarget C.run.data.toPhysicalNoiseData i z t) ∧
        (refReserve z t < -(L * C.run.control.error + Dw z t + Dq z t) →
          actualTarget C.run.data.toPhysicalNoiseData i z t ≤ need) ∧
        (need + C.run.control.error ≤ C.run.refCoordinate z (.inr (.inl i)) t →
          need ≤ C.run.coordinate z (.inr (.inl i)) t)} :=
  result_11_12_clause_6_general C.toNoise i hL hn sensitivity

/-! ### 11.13 -/

/-- 11.13 clause 1 (foreclosed thoughts exist); ORDERS O18, O20. Admission-and-adapter: none beyond
the two-group member of paragraph 6 as rational data (`dormantRational`, admitted by decided checks
and at every positive noise size by `RationalMind.admission`): four contents in groups {0,1} and
{2,3}, one trace and one value horizon, ψ = [z]₊, R = 0, c(r) = r, D(u,q,v) = u + q, M = 10⁻⁶, β =
1/2, σ = ν = λ = 1, g = 1/20, α = 1/100, Y = O = x, ι = 1/10, ω = 2, ρ = 2, value rate 1/10,
identity response, no primary delivery, no world input, independent innovations; within each group
the two directed links are one, all others zero; a start puts activity and trace 1/2 on one content,
every other activity, trace and value zero. Start A: content 0 active. Supplied step: none.
Conclusion: (i) at every noise size IV's attention guard of a content is nonnegative at a state only
if the content is aware there, so a native pulse on a content starts only at a time it is aware (and
may outlast that awareness for ρ); (ii) for every horizon and every verified continuing reference of
the member's drift (all of I-III and D4, every writer retained) from start A with no world input
whose focus on content 2 or 3 at any time t follows some time s ≤ t at which that content was aware
(every native continuation, a pulse persisting after its selection included), contents 2 and 3 have
zero activity, no focus and zero complete target at every time: no such continuation raises their
target above the bar; (iii) at start A IV's guards admit content 0 alone, so its first release
selects it and its pulse holds for ρ = 2; (iv) the data's own reference over [0,1], with that focus
and no input, is such a continuation, and on it learning is live (II's drift of W₀₁ at the start is
−2.5·10⁻⁷). -/
@[clause "11.13" 1]
theorem result_11_13_clause_1 :
    let D := dormantRational 0
    let d := dormantDrift 0
    (∀ e : ℝ, 0 < e → InstanceAdmission (D.toInstance (dormant_admissible 0) e)) ∧
    (∀ (e : ℝ) (y : PhysicalState 4 1 (Fin 1) (Fin 1)) (k : Fin 4),
      0 ≤ (D.toInstance (dormant_admissible 0) e).reads.guards true y k →
        (D.awarenessBar : ℝ) ≤ mindActivity y.val k) ∧
    (∀ (H : ℝ≥0) (R : LearningReference d H), (∀ c, R.start.val c = D.start c) →
      (∀ t ∈ Icc 0 (H : ℝ), R.input t = 0) →
      (∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({2, 3} : Finset (Fin 4)), R.mode t k ≠ 0 →
        ∃ s ∈ Icc 0 t, (D.awarenessBar : ℝ) ≤
          mindActivity (R.path.IccExtend H.coe_nonneg s) k) →
      ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({2, 3} : Finset (Fin 4)),
        mindActivity (R.path.IccExtend H.coe_nonneg t) k = 0 ∧ R.mode t k = 0 ∧
        normalizedTarget d.activity.σ d.activity.g
          (assembledInputs d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)) k = 0) ∧
    (∀ e : ℝ, ∀ i, 0 ≤ (D.toInstance (dormant_admissible 0) e).reads.guards true
        (D.reference (dormant_admissible 0) (dormant_wellPosed 0)).start i ↔ i = 0) ∧
    (∀ t ∈ Ico (0 : ℝ) 1,
      (D.reference (dormant_admissible 0) (dormant_wellPosed 0)).mode t = dormantFocus 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ k ∈ ({2, 3} : Finset (Fin 4)),
      normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d ((D.reference (dormant_admissible 0) (dormant_wellPosed 0)).input t)
          ((D.reference (dormant_admissible 0) (dormant_wellPosed 0)).mode t)
          ((D.reference (dormant_admissible 0) (dormant_wellPosed 0)).path.IccExtend
            (D.horizon (dormant_wellPosed 0)).coe_nonneg t)) k = 0) ∧
    assembledDrift d (fun _ ↦ 0) (dormantFocus 0) (dormantState 0) (.inl (0, 1)) ≠ 0 :=
  dormant_clause_1

/-- 11.13 clause 8 (two islands from two starting conditions of one instance); ORDERS O18, O20.
Admission-and-adapter: none beyond the two-group member of paragraph 6 as rational data
(`dormantRational`, admitted by decided checks and at every positive noise size by
`RationalMind.admission`): four contents in groups {0,1} and {2,3}, one trace and one value horizon,
ψ = [z]₊, R = 0, c(r) = r, D(u,q,v) = u + q, M = 10⁻⁶, β = 1/2, σ = ν = λ = 1, g = 1/20, α = 1/100,
Y = O = x, ι = 1/10, ω = 2, ρ = 2, value rate 1/10, identity response, no primary delivery, no world
input, independent innovations; within each group the two directed links are one, all others zero; a
start puts activity and trace 1/2 on one content, every other activity, trace and value zero. Start
A: content 0 active; start B: content 2 active; the two data differ only in their start and IV's
first focus, so they are one instance (the same drift). Supplied step: none. Conclusion: IV's
attention guard qualifies a content only while it is aware, so a native pulse starts only at an
aware time and may outlast it; from start A, every verified continuing reference with no world input
whose focus on {2,3} at any time follows some earlier time at which that content was aware (every
native continuation) keeps 2 and 3 at zero activity and zero complete target at every time
(foreclosed), while IV's guards admit content 0 alone and under its focus content 1's complete
target is 3/20, above the bar 1/100, and content 0 is aware: the inaccessible set is {2,3}; from
start B the same holds with the groups exchanged: {0,1} foreclosed, content 2 alone selected,
content 3's target 3/20. -/
@[clause "11.13" 8]
theorem result_11_13_clause_8 :
    dormantDrift 0 = dormantDrift 2 ∧
    (∀ (a : Fin 4) (e : ℝ) (y : PhysicalState 4 1 (Fin 1) (Fin 1)) (k : Fin 4),
      0 ≤ ((dormantRational a).toInstance (dormant_admissible a) e).reads.guards true y k →
        ((dormantRational a).awarenessBar : ℝ) ≤ mindActivity y.val k) ∧
    (∀ (H : ℝ≥0) (R : LearningReference (dormantDrift 0) H),
      (∀ c, R.start.val c = (dormantRational 0).start c) → (∀ t ∈ Icc 0 (H : ℝ), R.input t = 0) →
      (∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({2, 3} : Finset (Fin 4)), R.mode t k ≠ 0 →
        ∃ s ∈ Icc 0 t, ((dormantRational 0).awarenessBar : ℝ) ≤
          mindActivity (R.path.IccExtend H.coe_nonneg s) k) →
      ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({2, 3} : Finset (Fin 4)),
        normalizedTarget (dormantDrift 0).activity.σ (dormantDrift 0).activity.g
          (assembledInputs (dormantDrift 0) (R.input t)
            (R.mode t) (R.path.IccExtend H.coe_nonneg t)) k = 0) ∧
    (∀ e : ℝ, ∀ i, 0 ≤ ((dormantRational 0).toInstance (dormant_admissible 0) e).reads.guards true
        ((dormantRational 0).reference (dormant_admissible 0) (dormant_wellPosed 0)).start i ↔
        i = 0) ∧
    ((dormantRational 0).awarenessBar : ℝ) <
      normalizedTarget (dormantDrift 0).activity.σ (dormantDrift 0).activity.g
        (assembledInputs (dormantDrift 0) (fun _ ↦ 0)
          (dormantFocus 0) (dormantState 0)) 1 ∧
    (∀ (H : ℝ≥0) (R : LearningReference (dormantDrift 2) H),
      (∀ c, R.start.val c = (dormantRational 2).start c) → (∀ t ∈ Icc 0 (H : ℝ), R.input t = 0) →
      (∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({0, 1} : Finset (Fin 4)), R.mode t k ≠ 0 →
        ∃ s ∈ Icc 0 t, ((dormantRational 2).awarenessBar : ℝ) ≤
          mindActivity (R.path.IccExtend H.coe_nonneg s) k) →
      ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({0, 1} : Finset (Fin 4)),
        normalizedTarget (dormantDrift 2).activity.σ (dormantDrift 2).activity.g
          (assembledInputs (dormantDrift 2) (R.input t)
            (R.mode t) (R.path.IccExtend H.coe_nonneg t)) k = 0) ∧
    (∀ e : ℝ, ∀ i, 0 ≤ ((dormantRational 2).toInstance (dormant_admissible 2) e).reads.guards true
        ((dormantRational 2).reference (dormant_admissible 2) (dormant_wellPosed 2)).start i ↔
        i = 2) ∧
    ((dormantRational 2).awarenessBar : ℝ) <
      normalizedTarget (dormantDrift 2).activity.σ (dormantDrift 2).activity.g
        (assembledInputs (dormantDrift 2) (fun _ ↦ 0)
          (dormantFocus 2) (dormantState 2)) 3 :=
  dormant_clause_8

/-- 11.13 clause 2 (SI2-SI3); ORDER O20. Admission-and-adapter: experiment (constant noise, its
loading rows on independent Brownian sources) and its constructed run, all writers continuing. Own
conditions: a horizon H > 0 and the thought i, with start activity at most x⁰ on every draw; the
noise size χ > 0: i's activity loading row of Euclidean norm at most χ and every coordinate's at
most χ·G_d (G_d the unscaled bounds); budgets ϖ_d > 0 and the certificate (the continuing-learning
box and native-event certificate of the Claim): on every good draw whose innovations all stay below
their budgets through H, i's actual complete target stays at most α + ε_T throughout [0,H], ε_T ≥ 0;
the remaining activity gap b_H = (α − x⁰)e^{−νH} − ε_T(1 − e^{−νH}) > 0 (the Claim's ε_T < (α −
x⁰)/(e^{νH} − 1)); 𝒱₀(H) = (e^{2νH} − 1)/(2ν); and any K at most K_H = min{b_H²/(8𝒱₀(H)), min_d
ϖ_d²/(2G_d²H)}, d over the N_ξ coordinates with a nonzero loading row. Supplied step: none.
Conclusion: (SI2) Pr{t_hit ≤ H}, the probability that i's actual activity reaches α by H, is at most
2e^{−b_H²/(8χ²𝒱₀(H))} + Σ_d 2e^{−ϖ_d²/(2χ²G_d²H)}, hence at most 2(N_ξ + 1)e^{−K/χ²}; (SI3) for
every 0 < ε < 1, χ < χ_{ε,H} = √(K/log[2(N_ξ + 1)/ε]) gives Pr{t_hit ≤ H} < ε. The proof bounds i's
own term with χ²H in place of χ²𝒱₀(H), which is at most it. At constant noise this is the corner; on
the mind's own noise, result_11_13_clause_2_state. -/
@[clause "11.13" 2]
theorem result_11_13_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) (H : ℝ≥0)
    (hH : 0 < H) (i : Fin N) {α x0 εT χ K bH V0 : ℝ} (ϖ G : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hϖ : ∀ c, 0 < ϖ c) (hχ : 0 < χ)
    (hact : Real.sqrt (loadNormSq (experiment.constant.matrix (.inr (.inl i)))) ≤ χ)
    (hG : ∀ c, Real.sqrt (loadNormSq (experiment.constant.matrix c)) ≤ χ * G c)
    (hx0 : ∀ z, mindActivity (experiment.data.toPhysicalBrownianData.start z).val i ≤ x0)
    (hεT : 0 ≤ εT)
    (hbHdef : bH =
      (α - x0) * Real.exp (-experiment.data.toPhysicalBrownianData.data.activity.ν * H) -
      εT * (1 - Real.exp (-experiment.data.toPhysicalBrownianData.data.activity.ν * H)))
    (hbH : 0 < bH)
    (hV0 : V0 = (Real.exp (2 * experiment.data.toPhysicalBrownianData.data.activity.ν * H) - 1) /
      (2 * experiment.data.toPhysicalBrownianData.data.activity.ν))
    (hcert : ∀ z, experiment.data.toPhysicalBrownianData.Good z →
      (∀ s ∈ Icc (0 : ℝ) H, ∀ c,
        |(experiment.data.toPhysicalBrownianData.globalData z).driver s.toNNReal c| < ϖ c) →
      ∀ s ∈ Icc (0 : ℝ) H, actualTarget experiment.data.toPhysicalBrownianData i z s ≤ α + εT)
    (hK : K ≤ bH ^ 2 / (8 * V0) ∧
      ∀ c, experiment.constant.matrix c ≠ 0 → K ≤ ϖ c ^ 2 / (2 * G c ^ 2 * H)) :
    experiment.data.μ.real {z | ∃ s : HorizonTime (H : ℝ),
        α ≤ actualScalarPath experiment.data.toPhysicalBrownianData H i z s} ≤
      2 * Real.exp (-(bH ^ 2 / (8 * χ ^ 2 * V0))) +
        ∑ c ∈ Finset.univ.filter (fun c ↦ experiment.constant.matrix c ≠ 0),
          2 * Real.exp (-(ϖ c ^ 2 / (2 * χ ^ 2 * G c ^ 2 * H))) ∧
    experiment.data.μ.real {z | ∃ s : HorizonTime (H : ℝ),
        α ≤ actualScalarPath experiment.data.toPhysicalBrownianData H i z s} ≤
      2 * ((Finset.univ.filter (fun c ↦ experiment.constant.matrix c ≠ 0)).card + 1) *
        Real.exp (-(K / χ ^ 2)) ∧
    ∀ ε, 0 < ε → ε < 1 → χ < Real.sqrt (K / Real.log (2 *
      ((Finset.univ.filter (fun c ↦ experiment.constant.matrix c ≠ 0)).card + 1) / ε)) →
      experiment.data.μ.real {z | ∃ s : HorizonTime (H : ℝ),
        α ≤ actualScalarPath experiment.data.toPhysicalBrownianData H i z s} < ε :=
  noise_threshold_SI2 experiment H hH i ϖ G hϖ hχ hact hG hx0 hεT hbHdef hbH hV0 hcert hK

/-- 11.13 clause 2 (SI2-SI3), on the mind's own noise; ORDER O24 (O23 closed on the certificate's
box). Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an admitted
instance whose noise amplitude reads its state, input and focus, C3, with its ground, world,
square-integrable start, the bridge's truncation radius and input clamp, and each row's loading
bound over the truncation) and its constructed run, all writers continuing. Own conditions: a
horizon H > 0 within the experiment's and the thought i, with start activity at most x⁰ on every
draw; the Claim's box: a set B of states strictly inside the truncation's ball and a set V of
inputs within its clamp; the noise size χ > 0: i's activity loading row of Euclidean norm at most χ
and every coordinate's at most χ·G_d (G_d the unscaled bounds), at every physical state of B, every
nonnegative input of V and every binary focus (the loading bounds on the Claim's box); budgets
ϖ_d > 0 and the certificate (the continuing-learning box and native-event certificate of the
Claim): on every well-constructed draw, up to every time up to which every innovation stays within
its budget the run's state stays in B and its input in V (the box closes), and on every
well-constructed draw whose innovations all stay below their budgets through H, i's actual complete
target stays at most α + ε_T throughout [0,H], ε_T ≥ 0; the remaining activity gap
b_H = (α − x⁰)e^{−νH} − ε_T(1 − e^{−νH}) > 0 (the Claim's ε_T < (α − x⁰)/(e^{νH} − 1));
𝒱₀(H) = (e^{2νH} − 1)/(2ν); and any K at most K_H = min{b_H²/(8𝒱₀(H)), min_d ϖ_d²/(2G_d²H)}, d over
the N_ξ coordinates with a nonzero bound G_d (a row with zero bound drives nothing). Supplied step:
none. Conclusion: (SI2) the probability that the run is not the mind's run on its own noise through
H (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own state, input and
focus) or that i's actual activity reaches α by H is at most 2e^{−b_H²/(8χ²𝒱₀(H))} + Σ_d
2e^{−ϖ_d²/(2χ²G_d²H)}, hence at most 2(N_ξ + 1)e^{−K/χ²}; (SI3) for every 0 < ε < 1,
χ < χ_{ε,H} = √(K/log[2(N_ξ + 1)/ε]) makes it smaller than ε. The innovations are cut where their
loadings exceed the Claim's bounds (`own_of_closure`): on the budgets' event the run stays in the
box, so the truncation's exit lies outside it and the cut is the noise there; i's own term is the
exponential maximal bound of its cut innovation, whose integrand is at most χ, with χ²H in place of
χ²𝒱₀(H), which is at most it. -/
@[clause "11.13" 2]
theorem result_11_13_clause_2_state (experiment : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (hH : 0 < H) (i : Fin N) {α x0 εT χ K bH V0 : ℝ} (ϖ G : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hϖ : ∀ c, 0 < ϖ c) (hχ : 0 < χ) {B : Set (MindState (Fin N) n T Λ)} {V : Set (Fin N → ℝ)}
    (hact : ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x → x ∈ B → ∀ u : Fin N → ℝ,
      0 ≤ u → u ∈ V → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (experiment.mind.amplitude (x, u, q) (.inr (.inl i)) k) ^ 2 ≤ χ ^ 2)
    (hG : ∀ c, ∀ x : MindState (Fin N) n T Λ, PhysicalMindState x → x ∈ B → ∀ u : Fin N → ℝ,
      0 ≤ u → u ∈ V → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
        ∑ k, (experiment.mind.amplitude (x, u, q) c k) ^ 2 ≤ (χ * G c) ^ 2)
    (hHE : H ≤ experiment.horizon) (hB : ∀ x ∈ B, ‖x‖ < experiment.radius)
    (hV : ∀ u ∈ V, ‖u‖ ≤ experiment.inputBound)
    (hx0 : ∀ z, mindActivity (experiment.data.toPhysicalNoiseData.start z).val i ≤ x0)
    (hεT : 0 ≤ εT)
    (hbHdef : bH =
      (α - x0) * Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * H) -
      εT * (1 - Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * H)))
    (hbH : 0 < bH)
    (hV0 : V0 = (Real.exp (2 * experiment.data.toPhysicalNoiseData.data.activity.ν * H) - 1) /
      (2 * experiment.data.toPhysicalNoiseData.data.activity.ν))
    (hclose : ∀ z, experiment.data.toPhysicalNoiseData.Good z → ∀ t ∈ Icc (0 : ℝ) H,
      (∀ s ∈ Icc (0 : ℝ) t, ∀ c,
        |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| ≤ ϖ c) →
      ∀ s ∈ Icc (0 : ℝ) t, (experiment.data.toPhysicalNoiseData.globalData z).state s ∈ B ∧
        (experiment.data.toPhysicalNoiseData.globalData z).input s ∈ V)
    (hcert : ∀ z, experiment.data.toPhysicalNoiseData.Good z →
      (∀ s ∈ Icc (0 : ℝ) H, ∀ c,
        |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| < ϖ c) →
      ∀ s ∈ Icc (0 : ℝ) H, actualTarget experiment.data.toPhysicalNoiseData i z s ≤ α + εT)
    (hK : K ≤ bH ^ 2 / (8 * V0) ∧ ∀ c, G c ≠ 0 → K ≤ ϖ c ^ 2 / (2 * G c ^ 2 * H)) :
    let Fail := {z | ¬ experiment.OnOwnNoise z H ∨ ∃ s : HorizonTime (H : ℝ),
      α ≤ actualScalarPath experiment.data.toPhysicalNoiseData H i z s}
    experiment.data.μ.real Fail ≤
      2 * Real.exp (-(bH ^ 2 / (8 * χ ^ 2 * V0))) +
        ∑ c ∈ Finset.univ.filter (fun c ↦ G c ≠ 0),
          2 * Real.exp (-(ϖ c ^ 2 / (2 * χ ^ 2 * G c ^ 2 * H))) ∧
    experiment.data.μ.real Fail ≤
      2 * ((Finset.univ.filter (fun c ↦ G c ≠ 0)).card + 1) * Real.exp (-(K / χ ^ 2)) ∧
    ∀ ε, 0 < ε → ε < 1 → χ < Real.sqrt (K / Real.log (2 *
      ((Finset.univ.filter (fun c ↦ G c ≠ 0)).card + 1) / ε)) →
      experiment.data.μ.real Fail < ε := by
  classical
  intro Fail
  set S := experiment.data.toPhysicalNoiseData with hSdef
  set μ := experiment.data.μ with hμdef
  have : IsProbabilityMeasure μ := experiment.ground.probability
  have : IsProbabilityMeasure experiment.toNoise.ground.μ := experiment.ground.probability
  set ν := S.data.activity.ν with hνdef
  have hν : 0 < ν := S.data.activity.ν_pos
  have hHr : (0 : ℝ) < H := hH
  set D := Finset.univ.filter (fun c ↦ G c ≠ 0) with hDdef
  have hDeq : Finset.univ.filter (fun c ↦ χ * G c ≠ 0) = D := by
    ext c
    simp [hDdef, hχ.ne']
  set NS := experiment.toNoise.noise.toStateNoise
  -- the budgets' event, on the mind's own noise, with i's row cut at χ
  obtain ⟨good, hgm, -, hgGR, hgμ, hown⟩ := experiment.own_of_closure hHE (B := B) (V := V)
    ϖ (fun c ↦ χ * G c) hϖ hG hB hV (fun _ ↦ H) (fun _ ↦ ⟨H.coe_nonneg, le_rfl⟩) Set.univ
    MeasurableSet.univ (εu := 0) (by have := experiment.ground.probability; simp)
    (fun z _ hz t ht hξ s hs ↦ hclose z hz t ht hξ s hs)
    (NS.driverPath_eq_cutDriver (.inr (.inl i)) χ)
  rw [hDeq] at hgμ
  have hgc : μ.real goodᶜ ≤ ∑ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * (χ * G c) ^ 2 * H))) := by
    have hsum0 : 0 ≤ ∑ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * (χ * G c) ^ 2 * H))) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hc := probReal_add_probReal_compl (μ := μ) hgm
    have hm := min_le_right 1 (0 + ∑ c ∈ D, 2 * Real.exp (-(ϖ c ^ 2 / (2 * (χ * G c) ^ 2 * H))))
    change 1 - min 1 (0 + _) ≤ μ.real good at hgμ
    linarith
  -- the thought's activity innovation reaching b_H/2 on the budgets' event is its cut's
  have hBadμ : μ.real ({z | ∃ s ∈ Icc (0 : ℝ) H,
      bH / 2 ≤ |(S.globalData z).driver s.toNNReal (.inr (.inl i))|} ∩ good) ≤
        2 * Real.exp (-(bH ^ 2 / (8 * χ ^ 2 * V0))) := by
    have hsub : {z | ∃ s ∈ Icc (0 : ℝ) H,
        bH / 2 ≤ |(S.globalData z).driver s.toNNReal (.inr (.inl i))|} ∩ good ⊆
        {ω | ∃ t ≤ H, bH / 2 ≤ |NS.cutDriver (.inr (.inl i)) χ t ω|} := by
      rintro z ⟨⟨r, hr, hb⟩, hz⟩
      obtain ⟨hzG, hcut⟩ := hgGR z hz
      have hload := (hown z hz).2.2 (.inr (.inl i)) χ hact
      rw [Real.toNNReal_coe] at hload
      refine ⟨r.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hr.2, ?_⟩
      rw [← hcut H hHE hload r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
      change bH / 2 ≤ |experiment.toNoise.noise.driverPath _ z _|
      rw [← experiment.driver_eq hzG]
      exact hb
    refine (measureReal_mono hsub).trans ((NS.cutDriver_tail (.inr (.inl i)) hχ.ne' H
      (half_pos hbH)).trans ?_)
    have hHV : (H : ℝ) ≤ V0 := by
      rw [hV0, le_div_iff₀ (by positivity)]
      linarith [Real.add_one_le_exp (2 * ν * H)]
    have hLV : χ ^ 2 * H ≤ χ ^ 2 * V0 := mul_le_mul_of_nonneg_left hHV (sq_nonneg χ)
    have hpos : 0 < 8 * (χ ^ 2 * H) := by positivity
    have hq : bH ^ 2 / (8 * χ ^ 2 * V0) ≤ (bH / 2) ^ 2 / (2 * (χ ^ 2 * H)) := by
      rw [show (bH / 2) ^ 2 / (2 * (χ ^ 2 * H)) = bH ^ 2 / (8 * (χ ^ 2 * H)) by
        field_simp; ring, show 8 * χ ^ 2 * V0 = 8 * (χ ^ 2 * V0) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg bH) hpos (by linarith)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_div]
    linarith
  obtain ⟨h1, h2, h3⟩ := noise_threshold_SI2_of_event experiment.toNoise H hH i ϖ G hχ hx0 hεT
    hbHdef hbH hcert D (fun c hc ↦ (Finset.mem_filter.mp hc).2)
    ⟨hK.1, fun c hc ↦ hK.2 c (Finset.mem_filter.mp hc).2⟩ good (fun z hz ↦ (hgGR z hz).1) hgc
    (fun z hz s hs c ↦ (hown z hz).2.1 s hs c) hBadμ
  -- off the budgets' event, or i reaching α
  have hFail : μ.real Fail ≤ μ.real (goodᶜ ∪ {z | ∃ s : HorizonTime (H : ℝ),
      α ≤ actualScalarPath S H i z s}) := by
    refine measureReal_mono fun z hz ↦ ?_
    rcases hz with hno | hhit
    · left
      intro hzg
      have h := (hown z hzg).1
      rw [Real.toNNReal_coe] at h
      exact hno h
    · exact Or.inr hhit
  exact ⟨hFail.trans h1, hFail.trans h2, fun ε hε hε1 hχε ↦ hFail.trans_lt (h3 ε hε hε1 hχε)⟩

/-- 11.13 clause 3 (SI4); ORDER O17. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control. Own conditions: the thought i, a cue,
t_access, and for each realization on the corridor event natively attained access within some
search by t_access (`LearningSearchAccess` at a time t≤t_access no earlier than the search's
release: the cue's native margins at t, and at every earlier time of that search at which a rival
could qualify; the cue may first qualify later within the search than its release); a sustained
complete target at least T_low>α+ε_x on (t_access,H_reach] along the reference, every writer
continuing, H_reach=t_access+ν⁻¹log(T_low/(T_low-α-ε_x))≤H, α>0, and the corridor error at most
the clearance ε_x. Supplied step: none. Conclusion: with probability at least 1-ε the cue is
natively selected in some search at a time from its release to t_access and i's actual activity
reaches α by H_reach. -/
@[clause "11.13" 3]
theorem result_11_13_clause_3 (C : AdmittedLearning Ω N n T Λ J) (i cue : Fin N)
    {taccess Tlow α εx : ℝ} (hacc : 0 ≤ taccess) (hα : 0 < α) (hT : α + εx < Tlow)
    (hreach : taccess + Real.log (Tlow / (Tlow - (α + εx))) /
      C.run.data.toPhysicalNoiseData.data.activity.ν ≤ C.run.horizon)
    (clearance : C.run.control.error ≤ εx)
    (access : ∀ z ∈ C.run.good, ∃ k, ∃ t ∈ Icc 0 taccess, (C.run.focus z).release k ≤ t ∧
      LearningSearchAccess C.run C.experiment.admission.attention_lipschitz z cue k t)
    (support : ∀ z ∈ C.run.good, ∀ s ∈ Ioc taccess (taccess + Real.log (Tlow / (Tlow - (α + εx))) /
      C.run.data.toPhysicalNoiseData.data.activity.ν), Tlow ≤ (C.run.reference z).target i s) :
    let Hreach := taccess + Real.log (Tlow / (Tlow - (α + εx))) /
      C.run.data.toPhysicalNoiseData.data.activity.ν
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∃ k, ∃ s ∈ Icc ((C.run.focus z).release k) taccess,
        ((C.run.focus z).search k).event = some (s, cue)) ∧
      ∃ s ∈ Icc taccess Hreach, α ≤ C.run.coordinate z (.inr (.inl i)) s} :=
  result_11_13_clause_3_general C.toNoise i cue hacc hα hT hreach clearance access support

/-- 11.13 clause 3 (SI2-SI4, the scaled family); ORDER O17. Admission-and-adapter: the family of
admitted applications C_χ, χ>0, with continuing-learning references and corridor controls, whose
constant loading matrices are χ·G (all innovation amplitudes scaled together by the noise size
χ) and whose source levels are b/χ (b_j>0), on one horizon H, with world-input failures
ε_u(χ)→0. Own conditions, for every χ: the thought i, a cue, natively attained access within some
search by t_access on each realization of the corridor event (`LearningSearchAccess`: the cue may
first qualify later within the search than its release), a sustained complete target at least
T_low>α+ε_x on (t_access,H_reach] along the reference with every writer continuing, H_reach within
the horizon, α>0, and the corridor error at most the clearance ε_x. Supplied step: none.
Conclusion: each coordinate's raw-noise allowance at levels b/χ for the scaled loadings is the
unscaled one at b, so the corridor and its error do not grow as noise shrinks; the probability
that the cue is natively selected in some search by t_access and i's actual activity reaches α by
H_reach is at least 1-min(1,ε_u(χ)+Σ_j2exp(-(b_j/χ)²/(2H))), the native-access and activity
charges in one explicit bill exponential in 1/χ²; and it tends to one as χ→0. -/
@[clause "11.13" 3]
theorem result_11_13_clause_3_family (C : ℝ → AdmittedLearning Ω N n T Λ J) {H : ℝ≥0}
    (G : CoordinateIndex (Fin N) n T Λ → J → ℝ) (b : J → ℝ) (hb : ∀ j, 0 < b j)
    (i cue : Fin N) {taccess Tlow α εx : ℝ} (hacc : 0 ≤ taccess) (hα : 0 < α)
    (hT : α + εx < Tlow)
    (horizon : ∀ χ : ℝ, 0 < χ → (C χ).horizon = H)
    (matrix : ∀ χ : ℝ, 0 < χ → (C χ).experiment.constant.matrix = fun d j ↦ χ * G d j)
    (levels : ∀ χ : ℝ, 0 < χ → (C χ).control.levels = fun j ↦ b j / χ)
    (worldFailure : Tendsto (fun χ ↦ (C χ).control.εu) (𝓝[>] 0) (𝓝 0))
    (hreach : ∀ χ : ℝ, 0 < χ → taccess + Real.log (Tlow / (Tlow - (α + εx))) /
      (C χ).run.data.toPhysicalNoiseData.data.activity.ν ≤ (C χ).run.horizon)
    (clearance : ∀ χ : ℝ, 0 < χ → (C χ).run.control.error ≤ εx)
    (access : ∀ χ : ℝ, 0 < χ → ∀ z ∈ (C χ).run.good, ∃ k, ∃ t ∈ Icc 0 taccess,
      ((C χ).run.focus z).release k ≤ t ∧
      LearningSearchAccess (C χ).run (C χ).experiment.admission.attention_lipschitz z cue k t)
    (support : ∀ χ : ℝ, 0 < χ → ∀ z ∈ (C χ).run.good, ∀ s ∈ Ioc taccess
      (taccess + Real.log (Tlow / (Tlow - (α + εx))) /
        (C χ).run.data.toPhysicalNoiseData.data.activity.ν),
      Tlow ≤ ((C χ).run.reference z).target i s) :
    let P := fun χ ↦ (C χ).run.data.μ.real {z |
      (∃ k, ∃ s ∈ Icc (((C χ).run.focus z).release k) taccess,
        (((C χ).run.focus z).search k).event = some (s, cue)) ∧
      ∃ s ∈ Icc taccess (taccess + Real.log (Tlow / (Tlow - (α + εx))) /
          (C χ).run.data.toPhysicalNoiseData.data.activity.ν),
        α ≤ (C χ).run.coordinate z (.inr (.inl i)) s}
    (∀ χ : ℝ, 0 < χ → ∀ d, ∑ j, |(C χ).experiment.constant.matrix d j| * (C χ).control.levels j =
      ∑ j, |G d j| * b j) ∧
    (∀ χ : ℝ, 0 < χ →
      1 - min 1 ((C χ).control.εu + sourceExcursionFailure H (fun j ↦ b j / χ)) ≤ P χ) ∧
    Tendsto P (𝓝[>] 0) (𝓝 1) :=
  scaled_family_reach C G b hb i cue hacc hα hT horizon matrix levels worldFailure
    hreach clearance access support

/-- 11.13 clause 3 (SI4, noise shrinking); ORDER O13. Admission-and-adapter: experiment (its
constant loading matrix G). Own conditions: a positive horizon H and positive source levels b.
Supplied step: none. Conclusion: scaling every loading by χ>0 and every source level by 1/χ keeps
each coordinate's raw-noise allowance Σ_j|G_dj|b_j, so the corridor and its error are unchanged,
while the sources' union failure Σ_j 2exp(-(b_j/χ)²/(2H)) tends to zero as χ→0: the protected
within-reach probability tends to one as the noise size shrinks. -/
@[clause "11.13" 3]
theorem result_11_13_clause_3_noise (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (hH : 0 < H) (b : J → ℝ) (hb : ∀ j, 0 < b j) :
    (∀ χ : ℝ, 0 < χ → ∀ d, ∑ j, |χ * experiment.constant.matrix d j| * (b j / χ) =
      ∑ j, |experiment.constant.matrix d j| * b j) ∧
    Tendsto (fun χ : ℝ ↦ sourceExcursionFailure H (fun j ↦ b j / χ)) (𝓝[>] 0) (𝓝 0) :=
  scaled_source_failure hH experiment.constant.matrix b hb

/-- 11.13 clause 6 (SI8); ORDER O13. Admission-and-adapter: experiment (floor σ, gate g, transform
ψ). Own conditions: the thought i, need>0 with g+need<1, and any family of continuations γ with
their world inputs, modes and complete states over age s (native cue reads). Supplied step: none.
Conclusion: along every continuation the target exceeds need exactly when the signed reserve
(1-ϑ)J_i-ϑH_i is positive (zero support included), and, with positive support, exactly when the log
reserve is positive; and the target never exceeds need along any continuation at any age exactly
when every such reserve is nonpositive: exclusion under all continuations, distinct from the loss of
the present cue. At constant noise this is the corner; on the mind's own noise,
result_11_13_clause_6_state. -/
@[clause "11.13" 6]
theorem result_11_13_clause_6 (experiment : AdmittedExperiment Ω N n T Λ J)
    {Γ : Type*} (u q : Γ → ℝ → Fin N → ℝ) (state : Γ → ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {need : ℝ} (hn : 0 < need)
    (hq : experiment.data.toPhysicalBrownianData.data.activity.g + need < 1) :
    let d := experiment.data.toPhysicalBrownianData.data
    let ϑ := d.activity.g + need
    let Jv := fun γ s ↦ assembledInputs d (u γ s) (q γ s) (state γ s)
    let rest := fun γ s ↦ d.activity.σ + ∑ j ∈ Finset.univ.erase i, Jv γ s j
    let target := fun γ s ↦ normalizedTarget d.activity.σ d.activity.g (Jv γ s) i
    (∀ γ s, need < target γ s ↔ 0 < (1 - ϑ) * Jv γ s i - ϑ * rest γ s) ∧
    (∀ γ s, 0 < Jv γ s i →
      (need < target γ s ↔ 0 < Real.log ((1 - ϑ) * Jv γ s i / (ϑ * rest γ s)))) ∧
    ((∀ γ s, target γ s ≤ need) ↔ ∀ γ s, (1 - ϑ) * Jv γ s i - ϑ * rest γ s ≤ 0) :=
  result_11_13_clause_6_general experiment.toNoise u q state i hn hq

/-- 11.13 clause 6 (SI8), on the mind's own noise; ORDER O23. Admission-and-adapter: experiment on
the mind's own noise (StateExperiment: an admitted instance whose noise amplitude reads its state,
input and focus, C3, with its ground, world, square-integrable start and the bridge's truncation
radius and input clamp; its run is the bridge's state up to the exit) (floor σ, gate g, transform
ψ). Own conditions: the thought i, need>0 with g+need<1, and any family of continuations γ with
their world inputs, modes and complete states over age s (native cue reads). Supplied step: none.
Conclusion: along every continuation the target exceeds need exactly when the signed reserve
(1-ϑ)J_i-ϑH_i is positive (zero support included), and, with positive support, exactly when the log
reserve is positive; and the target never exceeds need along any continuation at any age exactly
when every such reserve is nonpositive: exclusion under all continuations, distinct from the loss of
the present cue. -/
@[clause "11.13" 6]
theorem result_11_13_clause_6_state (experiment : StateExperiment Ω N n T Λ J)
    {Γ : Type*} (u q : Γ → ℝ → Fin N → ℝ) (state : Γ → ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {need : ℝ} (hn : 0 < need)
    (hq : experiment.data.toPhysicalNoiseData.data.activity.g + need < 1) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let Jv := fun γ s ↦ assembledInputs d (u γ s) (q γ s) (state γ s)
    let rest := fun γ s ↦ d.activity.σ + ∑ j ∈ Finset.univ.erase i, Jv γ s j
    let target := fun γ s ↦ normalizedTarget d.activity.σ d.activity.g (Jv γ s) i
    (∀ γ s, need < target γ s ↔ 0 < (1 - ϑ) * Jv γ s i - ϑ * rest γ s) ∧
    (∀ γ s, 0 < Jv γ s i →
      (need < target γ s ↔ 0 < Real.log ((1 - ϑ) * Jv γ s i / (ϑ * rest γ s)))) ∧
    ((∀ γ s, target γ s ≤ need) ↔ ∀ γ s, (1 - ϑ) * Jv γ s i - ϑ * rest γ s ≤ 0) :=
  result_11_13_clause_6_general experiment.toNoise u q state i hn hq

/-- 11.13 clause 6 (SI9); ORDER O15. Admission-and-adapter: none (the accumulated log reserves of
an exhaustive cue family are scalar functions of age). Own conditions: a finite nonempty family,
each reserve absolutely continuous on [0,H] (no unpaid jump) with almost-everywhere rates in
[-γ⁺_j,-γ⁻_j], γ⁻_j>0. Supplied step: none. Conclusion: some cue keeps a positive reserve before
max_j[l_j(0)]₊/γ⁺_j and every reserve is nonpositive from max_j[l_j(0)]₊/γ⁻_j: the first loss of
all current cues. -/
@[clause "11.13" 6]
theorem result_11_13_clause_6_loss {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (reserve : I → ℝ → ℝ) (dlo dhi : I → ℝ) {H : ℝ}
    (hac : ∀ j ∈ s, AbsolutelyContinuousOnInterval (reserve j) 0 H)
    (hb : ∀ j ∈ s, ∀ᵐ u, u ∈ Icc 0 H →
      -dhi j ≤ deriv (reserve j) u ∧ deriv (reserve j) u ≤ -dlo j)
    (hlo : ∀ j ∈ s, 0 < dlo j) :
    (∀ t ∈ Icc 0 H, t < s.sup' hs (fun j ↦ max (reserve j 0) 0 / dhi j) →
      ∃ j ∈ s, 0 < reserve j t) ∧
    (∀ t ∈ Icc 0 H, s.sup' hs (fun j ↦ max (reserve j 0) 0 / dlo j) ≤ t →
      ∀ j ∈ s, reserve j t ≤ 0) :=
  reserve_family_loss_ac s hs reserve dlo dhi hac hb hlo

/-- 11.13 clause 6 (SI8, the accumulated reserve); ORDER O17. Admission-and-adapter: experiment (its
admitted Lipschitz bounds on bounded sets) and a verified continuing reference R, every writer
continuing. Own conditions: the thought i, need>0, ϑ=g+need, world events 0=e_0<…<e_K≤H with the
reference's world input on each open piece following a nonnegative path w_k absolutely continuous on
the closed piece (a varying world between events). Supplied step: none. Conclusion, for every cue
read j (I evaluated at the reference state with j attended and the current world input) and its
nonsingular signed reserve S_j=(1-ϑ)J_i^[j]-ϑH_i^[j]: the reference's read reserve has an a.e. rate,
the complete writing rate with both writers, III, D4 and the moving world's D_u·u̇, integrable on
[0,e_K]; at every time of the closed piece k, event times included, the piece's read G_j,k (world
input w_k) equals its accumulated form 𝔏_j = S_j(0⁺) + ∫_0^t Ṡ_j + Σ the jumps at the events up to
that piece (SI8, world jumps charged: at an event e_k the post-event read of piece k carries the
jump there, the pre-event read of piece k-1 does not); the read reaches the target exactly when
𝔏_j>0; for every declared family of available cue reads at that time (it may change with time; a
newly available member uses its own entering reserve) current target reach holds exactly when the
family's largest accumulated reserve is positive; and the reference's own read is the piece's at
every time its input is w_k there (every interior time, and the side it takes at an event). At
constant noise this is the corner; on the mind's own noise, result_11_13_clause_6_accumulated_state.
-/
@[clause "11.13" 6]
theorem result_11_13_clause_6_accumulated (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s) :
    let d := experiment.data.toPhysicalBrownianData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let readk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦ assembledInputs d (w k s) (attendedMode j) (st s)
    let targetk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦
      normalizedTarget d.activity.σ d.activity.g (readk j k s) i
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * R.pathUseful (w k) (attendedMode j) i t -
        ϑ * R.pathRest (w k) (attendedMode j) i t
    let Lacc := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦ G j 0 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.Ioc 0 k, (G j m (e m) - G j (m - 1) (e m))
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (∀ j, G j k t = Lacc j k t) ∧ (∀ j, need < targetk j k t ↔ 0 < Lacc j k t) ∧
      (∀ (Q : Finset (Fin N)) (hQ : Q.Nonempty),
        ((∃ j ∈ Q, need < targetk j k t) ↔ 0 < Q.sup' hQ (fun j ↦ Lacc j k t))) ∧
      (R.input t = w k t → ∀ j, S j t = G j k t ∧ target j t = targetk j k t) :=
  result_11_13_clause_6_accumulated_general experiment.toNoise R i hn e he0 hlt hK w hw hwnn world

/-- 11.13 clause 6 (SI8, the accumulated reserve), on the mind's own noise; ORDER O23.
Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an admitted instance
whose noise amplitude reads its state, input and focus, C3, with its ground, world,
square-integrable start and the bridge's truncation radius and input clamp; its run is the bridge's
state up to the exit) (its admitted Lipschitz bounds on bounded sets) and a verified continuing
reference R, every writer continuing. Own conditions: the thought i, need>0, ϑ=g+need, world events
0=e_0<…<e_K≤H with the reference's world input on each open piece following a nonnegative path w_k
absolutely continuous on the closed piece (a varying world between events). Supplied step: none.
Conclusion, for every cue read j (I evaluated at the reference state with j attended and the current
world input) and its nonsingular signed reserve S_j=(1-ϑ)J_i^[j]-ϑH_i^[j]: the reference's read
reserve has an a.e. rate, the complete writing rate with both writers, III, D4 and the moving
world's D_u·u̇, integrable on [0,e_K]; at every time of the closed piece k, event times included,
the piece's read G_j,k (world input w_k) equals its accumulated form 𝔏_j = S_j(0⁺) + ∫_0^t Ṡ_j + Σ
the jumps at the events up to that piece (SI8, world jumps charged: at an event e_k the post-event
read of piece k carries the jump there, the pre-event read of piece k-1 does not); the read reaches
the target exactly when 𝔏_j>0; for every declared family of available cue reads at that time (it may
change with time; a newly available member uses its own entering reserve) current target reach holds
exactly when the family's largest accumulated reserve is positive; and the reference's own read is
the piece's at every time its input is w_k there (every interior time, and the side it takes at an
event). -/
@[clause "11.13" 6]
theorem result_11_13_clause_6_accumulated_state (experiment : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let readk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦ assembledInputs d (w k s) (attendedMode j) (st s)
    let targetk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦
      normalizedTarget d.activity.σ d.activity.g (readk j k s) i
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * R.pathUseful (w k) (attendedMode j) i t -
        ϑ * R.pathRest (w k) (attendedMode j) i t
    let Lacc := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦ G j 0 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.Ioc 0 k, (G j m (e m) - G j (m - 1) (e m))
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (∀ j, G j k t = Lacc j k t) ∧ (∀ j, need < targetk j k t ↔ 0 < Lacc j k t) ∧
      (∀ (Q : Finset (Fin N)) (hQ : Q.Nonempty),
        ((∃ j ∈ Q, need < targetk j k t) ↔ 0 < Q.sup' hQ (fun j ↦ Lacc j k t))) ∧
      (R.input t = w k t → ∀ j, S j t = G j k t ∧ target j t = targetk j k t) :=
  result_11_13_clause_6_accumulated_general experiment.toNoise R i hn e he0 hlt hK w hw hwnn world

/-- 11.13 clause 6 (SI8, the accumulated log reserve); ORDER O17. Admission-and-adapter: experiment
(its admitted Lipschitz bounds on bounded sets) and a verified continuing reference R, every writer
continuing. Own conditions: the thought i, a cue read j (I at the reference state with j attended
and the current world input), need>0 with ϑ=g+need<1, world events 0=e_0<…<e_K≤H with the
reference's world input on each open piece following a nonnegative path w_k absolutely continuous on
the closed piece, and positive useful support of the piece's read on every closed piece. Supplied
step: none. Conclusion: the reference read's log reserve 𝔩=log((1-ϑ)J_i/(ϑH_i)) has an integrable
a.e. rate on [0,e_K], equal on each piece to the proportional-rate difference J̇_i/J_i-Ḣ_i/H_i of
the complete transformed inputs along w_k (both writers, III, D4 and the moving world inside); at
every time of the closed piece k, event times included, the piece's log reserve equals its
accumulated form 𝔏=𝔩(0⁺)+∫_0^t k+Σ the world jumps of the reserve at the events up to that piece
(SI8), and the piece's read reaches the target exactly when 𝔏>0; and the reference's own read is the
piece's at every time its input is w_k there (every interior time, and the side it takes at an
event). At constant noise this is the corner; on the mind's own noise,
result_11_13_clause_6_log_state. -/
@[clause "11.13" 6]
theorem result_11_13_clause_6_log (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i j : Fin N)
    {need : ℝ} (hn : 0 < need)
    (hq1 : experiment.data.toPhysicalBrownianData.data.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < R.pathUseful (w k) (attendedMode j) i t) :
    let d := experiment.data.toPhysicalBrownianData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let targetk := fun (k : ℕ) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k s) (attendedMode j) (st s)) i
    let Jk := fun (k : ℕ) ↦ R.pathUseful (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ R.pathRest (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let Lacc := fun (k : ℕ) (t : ℝ) ↦ Gl 0 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.Ioc 0 k, (Gl m (e m) - Gl (m - 1) (e m))
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), Gl k t = Lacc k t ∧
      (need < targetk k t ↔ 0 < Lacc k t) ∧
      (R.input t = w k t → ℓ t = Gl k t ∧ target t = targetk k t) :=
  result_11_13_clause_6_log_general experiment.toNoise R i j hn hq1 e he0 hlt hK w hw hwnn world
    hpos

/-- 11.13 clause 6 (SI8, the accumulated log reserve), on the mind's own noise; ORDER O23.
Admission-and-adapter: experiment (its admitted Lipschitz bounds on bounded sets) and a verified
continuing reference R, every writer continuing. Own conditions: the thought i, a cue read j (I at
the reference state with j attended and the current world input), need>0 with ϑ=g+need<1, world
events 0=e_0<…<e_K≤H with the reference's world input on each open piece following a nonnegative
path w_k absolutely continuous on the closed piece, and positive useful support of the piece's read
on every closed piece. Supplied step: none. Conclusion: the reference read's log reserve
𝔩=log((1-ϑ)J_i/(ϑH_i)) has an integrable a.e. rate on [0,e_K], equal on each piece to the
proportional-rate difference J̇_i/J_i-Ḣ_i/H_i of the complete transformed inputs along w_k (both
writers, III, D4 and the moving world inside); at every time of the closed piece k, event times
included, the piece's log reserve equals its accumulated form 𝔏=𝔩(0⁺)+∫_0^t k+Σ the world jumps of
the reserve at the events up to that piece (SI8), and the piece's read reaches the target exactly
when 𝔏>0; and the reference's own read is the piece's at every time its input is w_k there (every
interior time, and the side it takes at an event). -/
@[clause "11.13" 6]
theorem result_11_13_clause_6_log_state (experiment : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N)
    {need : ℝ} (hn : 0 < need)
    (hq1 : experiment.data.toPhysicalNoiseData.data.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < R.pathUseful (w k) (attendedMode j) i t) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let targetk := fun (k : ℕ) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k s) (attendedMode j) (st s)) i
    let Jk := fun (k : ℕ) ↦ R.pathUseful (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ R.pathRest (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let Lacc := fun (k : ℕ) (t : ℝ) ↦ Gl 0 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.Ioc 0 k, (Gl m (e m) - Gl (m - 1) (e m))
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), Gl k t = Lacc k t ∧
      (need < targetk k t ↔ 0 < Lacc k t) ∧
      (R.input t = w k t → ℓ t = Gl k t ∧ target t = targetk k t) :=
  result_11_13_clause_6_log_general experiment.toNoise R i j hn hq1 e he0 hlt hK w hw hwnn world
    hpos

/-- 11.13 clause 6 (SI8 at the reference's own read, event points included); ORDER O20.
Admission-and-adapter: experiment and a verified continuing reference R. Own conditions: the sought
content i, need>0, event times 0=e_0<…<e_K≤H, and on each open piece the reference's world input
following a nonnegative path w_k absolutely continuous on the closed piece. Supplied step: none.
Conclusion, for every cue read j (that cue attended) with the reference's own read at every time,
whose signed reserve is S_j(t)=(1-ϑ)J_i(t)-ϑH_i(t): S_j has an integrable a.e. rate on [0,e_K];
inside piece k, S_j(t) is S_j(0) plus the integral of its rate from 0 to t plus the jumps out of the
actual reads at e_0,…,e_k into the next piece and into the actual reads at e_1,…,e_k from the
previous piece; at the event point e_k, the same with the jumps out of e_0,…,e_(k-1) and into
e_1,…,e_k: SI8's accumulated reserve with every jump, the actual event read included even when it
equals neither side's limit; at every time the read's complete target exceeds need exactly when
S_j>0, and some cue of a nonempty family Q has its target above need exactly when the family's
largest S_j is positive. At constant noise this is the corner; on the mind's own noise,
result_11_13_clause_6_actual_state. -/
@[clause "11.13" 6]
theorem result_11_13_clause_6_actual (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s) :
    let d := experiment.data.toPhysicalBrownianData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * R.pathUseful (w k) (attendedMode j) i t -
        ϑ * R.pathRest (w k) (attendedMode j) i t
    let jout := fun (j : Fin N) (m : ℕ) ↦ G j m (e m) - S j (e m)
    let jin := fun (j : Fin N) (m : ℕ) ↦ S j (e m) - G j (m - 1) (e m)
    let Lacc := fun (j : Fin N) (kA kB : ℕ) (t : ℝ) ↦ S j 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.range kA, jout j m + ∑ m ∈ Finset.Ioc 0 kB, jin j m
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ∀ j, S j t = Lacc j (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ∀ j, S j (e k) = Lacc j k k (e k)) ∧
    (∀ j t, need < target j t ↔ 0 < S j t) ∧
    (∀ t (Q : Finset (Fin N)) (hQ : Q.Nonempty),
      (∃ j ∈ Q, need < target j t) ↔ 0 < Q.sup' hQ (fun j ↦ S j t)) :=
  result_11_13_clause_6_actual_general experiment.toNoise R i hn e he0 hlt hK w hw hwnn world

/-- 11.13 clause 6 (SI8 at the reference's own read, event points included), on the mind's own
noise; ORDER O23. Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an
admitted instance whose noise amplitude reads its state, input and focus, C3, with its ground,
world, square-integrable start and the bridge's truncation radius and input clamp; its run is the
bridge's state up to the exit) and a verified continuing reference R. Own conditions: the sought
content i, need>0, event times 0=e_0<…<e_K≤H, and on each open piece the reference's world input
following a nonnegative path w_k absolutely continuous on the closed piece. Supplied step: none.
Conclusion, for every cue read j (that cue attended) with the reference's own read at every time,
whose signed reserve is S_j(t)=(1-ϑ)J_i(t)-ϑH_i(t): S_j has an integrable a.e. rate on [0,e_K];
inside piece k, S_j(t) is S_j(0) plus the integral of its rate from 0 to t plus the jumps out of the
actual reads at e_0,…,e_k into the next piece and into the actual reads at e_1,…,e_k from the
previous piece; at the event point e_k, the same with the jumps out of e_0,…,e_(k-1) and into
e_1,…,e_k: SI8's accumulated reserve with every jump, the actual event read included even when it
equals neither side's limit; at every time the read's complete target exceeds need exactly when
S_j>0, and some cue of a nonempty family Q has its target above need exactly when the family's
largest S_j is positive. -/
@[clause "11.13" 6]
theorem result_11_13_clause_6_actual_state (experiment : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * R.pathUseful (w k) (attendedMode j) i t -
        ϑ * R.pathRest (w k) (attendedMode j) i t
    let jout := fun (j : Fin N) (m : ℕ) ↦ G j m (e m) - S j (e m)
    let jin := fun (j : Fin N) (m : ℕ) ↦ S j (e m) - G j (m - 1) (e m)
    let Lacc := fun (j : Fin N) (kA kB : ℕ) (t : ℝ) ↦ S j 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.range kA, jout j m + ∑ m ∈ Finset.Ioc 0 kB, jin j m
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ∀ j, S j t = Lacc j (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ∀ j, S j (e k) = Lacc j k k (e k)) ∧
    (∀ j t, need < target j t ↔ 0 < S j t) ∧
    (∀ t (Q : Finset (Fin N)) (hQ : Q.Nonempty),
      (∃ j ∈ Q, need < target j t) ↔ 0 < Q.sup' hQ (fun j ↦ S j t)) :=
  result_11_13_clause_6_actual_general experiment.toNoise R i hn e he0 hlt hK w hw hwnn world

/-- 11.13 clause 6 (SI8's log reserve at the reference's own read, event points included); ORDER
O20. Admission-and-adapter: experiment and a verified continuing reference R. Own conditions: the
sought content i, the cue j, need>0 with g+need<1, event times 0=e_0<…<e_K≤H, on each open piece the
reference's world input following a nonnegative path w_k absolutely continuous on the closed piece,
and each piece's useful input of i under j's focus positive on the closed piece. Supplied step:
none. Conclusion, for the log reserve ℓ(t)=log[(1-ϑ)J_i(t)/(ϑH_i(t))] of the reference's own read
under j's focus: ℓ has an integrable a.e. rate on [0,e_K], equal inside piece k a.e. to
J̇_k/J_k-Ḣ_k/H_k; inside piece k, ℓ(t) is ℓ(0) plus the integral of its rate plus the jumps out of
the actual reads at e_0,…,e_k and into those at e_1,…,e_k; at the event point e_k, the same with the
jumps out of e_0,…,e_(k-1) and into e_1,…,e_k (SI8, the actual event read included); and at every
time at which the actual useful input is positive, the target exceeds need exactly when ℓ>0. At
constant noise this is the corner; on the mind's own noise, result_11_13_clause_6_actual_log_state.
-/
@[clause "11.13" 6]
theorem result_11_13_clause_6_actual_log (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i j : Fin N)
    {need : ℝ} (hn : 0 < need)
    (hq1 : experiment.data.toPhysicalBrownianData.data.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < R.pathUseful (w k) (attendedMode j) i t) :
    let d := experiment.data.toPhysicalBrownianData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let Jk := fun (k : ℕ) ↦ R.pathUseful (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ R.pathRest (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let jout := fun (m : ℕ) ↦ Gl m (e m) - ℓ (e m)
    let jin := fun (m : ℕ) ↦ ℓ (e m) - Gl (m - 1) (e m)
    let Lacc := fun (kA kB : ℕ) (t : ℝ) ↦ ℓ 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.range kA, jout m + ∑ m ∈ Finset.Ioc 0 kB, jin m
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ℓ t = Lacc (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ℓ (e k) = Lacc k k (e k)) ∧
    (∀ t, 0 < read t i → (need < target t ↔ 0 < ℓ t)) :=
  result_11_13_clause_6_actual_log_general experiment.toNoise R i j hn hq1 e he0 hlt hK w hw hwnn
    world hpos

/-- 11.13 clause 6 (SI8's log reserve at the reference's own read, event points included); ORDER
O20. Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an admitted
instance whose noise amplitude reads its state, input and focus, C3, with its ground, world,
square-integrable start and the bridge's truncation radius and input clamp; its run is the bridge's
state up to the exit) and a verified continuing reference R. Own conditions: the sought content i,
the cue j, need>0 with g+need<1, event times 0=e_0<…<e_K≤H, on each open piece the reference's world
input following a nonnegative path w_k absolutely continuous on the closed piece, and each piece's
useful input of i under j's focus positive on the closed piece. Supplied step: none. Conclusion, for
the log reserve ℓ(t)=log[(1-ϑ)J_i(t)/(ϑH_i(t))] of the reference's own read under j's focus: ℓ has
an integrable a.e. rate on [0,e_K], equal inside piece k a.e. to J̇_k/J_k-Ḣ_k/H_k; inside piece k,
ℓ(t) is ℓ(0) plus the integral of its rate plus the jumps out of the actual reads at e_0,…,e_k and
into those at e_1,…,e_k; at the event point e_k, the same with the jumps out of e_0,…,e_(k-1) and
into e_1,…,e_k (SI8, the actual event read included); and at every time at which the actual useful
input is positive, the target exceeds need exactly when ℓ>0. -/
@[clause "11.13" 6]
theorem result_11_13_clause_6_actual_log_state (experiment : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N)
    {need : ℝ} (hn : 0 < need)
    (hq1 : experiment.data.toPhysicalNoiseData.data.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < R.pathUseful (w k) (attendedMode j) i t) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let Jk := fun (k : ℕ) ↦ R.pathUseful (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ R.pathRest (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let jout := fun (m : ℕ) ↦ Gl m (e m) - ℓ (e m)
    let jin := fun (m : ℕ) ↦ ℓ (e m) - Gl (m - 1) (e m)
    let Lacc := fun (kA kB : ℕ) (t : ℝ) ↦ ℓ 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.range kA, jout m + ∑ m ∈ Finset.Ioc 0 kB, jin m
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ℓ t = Lacc (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ℓ (e k) = Lacc k k (e k)) ∧
    (∀ t, 0 < read t i → (need < target t ↔ 0 < ℓ t)) :=
  result_11_13_clause_6_actual_log_general experiment.toNoise R i j hn hq1 e he0 hlt hK w hw hwnn
    world hpos

/-- 11.13 clause 7; ORDER O13. Admission-and-adapter: experiment (floor σ, gate g, transform ψ).
Own conditions: the thought i, need>0, any world input u (a new world), any focus mode q (a newly
accessible cue) and any full state s (after either break route). Supplied step: none.
Conclusion: the complete target exceeds need exactly when (g+need)·H_i<(1-g-need)·J_i with the
complete new numerator J_i and the rest of the pool H_i. -/
@[clause "11.13" 7]
theorem result_11_13_clause_7 (experiment : AdmittedExperiment Ω N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) {need : ℝ} (hn : 0 < need) :
    let d := experiment.data.toPhysicalBrownianData.data
    let Jv := assembledInputs d u q s
    need < normalizedTarget d.activity.σ d.activity.g Jv i ↔
      (d.activity.g + need) * (d.activity.σ + ∑ j ∈ Finset.univ.erase i, Jv j) <
        (1 - (d.activity.g + need)) * Jv i :=
  result_11_13_clause_7_general experiment.toNoise u q s i hn

/-- 11.13 clause 7 (the ceiling over continuations); ORDER O15. Admission-and-adapter: experiment
(floor σ, gate g, transform ψ). Own conditions: the thought i, α>0, and a declared family of
native continuations γ (11.12's two routes: a new world input or a newly accessible cue), each a
verified continuing reference R_γ with its own world input, mode and horizon H_γ, every writer
continuing. Supplied step: none. Conclusion: with the complete target ceiling the supremum of
the continuations' targets over all their ages, target reach is restored (some continuation at
some age has target above α) exactly when the ceiling exceeds α, exactly when some continuation
at some age has (g+α)H_i<(1-g-α)J_i with its complete new numerator and pool; and the ceiling
is at most 1-g. Awareness additionally requires the duration of the next theorem. -/
@[clause "11.13" 7]
theorem result_11_13_clause_7_ceiling (experiment : AdmittedExperiment Ω N n T Λ J)
    {Γ : Type*} (H : Γ → ℝ≥0)
    (R : ∀ γ, LearningReference experiment.data.toPhysicalBrownianData.data (H γ)) (i : Fin N)
    {α : ℝ} (hα : 0 < α) :
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    let ϑ := g + α
    let ceiling := sSup {v : ℝ | ∃ γ, ∃ s ∈ Icc 0 (H γ : ℝ), v = (R γ).target i s}
    ((∃ γ, ∃ s ∈ Icc 0 (H γ : ℝ), α < (R γ).target i s) ↔ α < ceiling) ∧
    ((∃ γ, ∃ s ∈ Icc 0 (H γ : ℝ), α < (R γ).target i s) ↔
      ∃ γ, ∃ s ∈ Icc 0 (H γ : ℝ), ϑ * (R γ).rest i s < (1 - ϑ) * (R γ).useful i s) ∧
    ceiling ≤ 1 - g :=
  result_11_13_clause_7_ceiling_general experiment.toNoise H R i hα

/-- 11.13 clause 7 (duration); ORDER O13. Admission-and-adapter: experiment (rate ν) and a
verified continuing reference R. Own conditions: as in 11.12 clause 5: a complete target at least
T_low>α+ε_x from age t0 until H_aware≤H. Supplied step: none. Conclusion: the reference activity
reaches α+ε_x by H_aware, even from zero; restored target reach becomes awareness only after this
duration. -/
@[clause "11.13" 7]
theorem result_11_13_clause_7_duration (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {t0 Tlow α εx : ℝ} (h0 : 0 ≤ t0) (hα : 0 < α) (hε : 0 < εx) (hT : α + εx < Tlow)
    (hH : t0 + Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalBrownianData.data.activity.ν ≤ H)
    (support : ∀ s ∈ Ioc t0 (t0 + Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalBrownianData.data.activity.ν), Tlow ≤ R.target i s) :
    let Haware := t0 + Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalBrownianData.data.activity.ν
    α + εx ≤ R.path.IccExtend H.coe_nonneg Haware (.inr (.inl i)) ∧
      ∃ s ∈ Icc t0 Haware, α ≤ R.path.IccExtend H.coe_nonneg s (.inr (.inl i)) :=
  result_11_12_clause_5_general experiment.toNoise R i h0 hα hε hT hH support

/-! ### 11.14 -/

/-- 11.14 clause 2 (SF2); ORDER O13. Admission-and-adapter: experiment (gate g). Own conditions:
the equal-link held comparison of M new members with common raw cue support I≥0, pair link W>0
(self relations included), external load H>0, required activity need>0 and M(g+need)<1.
Supplied step: none. Conclusion, with ϑ=g+need, T(X) the common clipped target at total new
activity X and R=(ϑH/(1-Mϑ)-I)/(W·need): for every launch size m≤M every target is strictly above
need exactly when the strictly rounded count m*=min(M+1,max(0,1+⌊R⌋)) is at most m; and for seeds
at x_seed above the others at 0≤x_low the least size is one plus the floor of
(ϑH/(1-Mϑ)-I-MWx_low)/(W(x_seed-x_low)). -/
@[clause "11.14" 2]
theorem result_11_14_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) {M : ℕ}
    {Hx I W need : ℝ} (hH : 0 < Hx) (hI : 0 ≤ I) (hW : 0 < W) (hn : 0 < need)
    (hq : (M : ℝ) * (experiment.data.toPhysicalBrownianData.data.activity.g + need) < 1) :
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    let ϑ := g + need
    let Tnew := fun X : ℝ ↦ max ((I + W * X) / (Hx + M * (I + W * X)) - g) 0
    let Rc := (ϑ * Hx / (1 - M * ϑ) - I) / (W * need)
    (∀ m : ℕ, m ≤ M → (need < Tnew (m * need) ↔ criticalCount M Rc ≤ m)) ∧
    (∀ xlow xseed, 0 ≤ xlow → xlow < xseed → ∀ m : ℕ,
      (need < Tnew (M * xlow + m * (xseed - xlow)) ↔
        (ϑ * Hx / (1 - M * ϑ) - I - M * W * xlow) / (W * (xseed - xlow)) < m)) :=
  result_11_14_clause_2_general experiment.toNoise hH hI hW hn hq

/-- 11.14 clause 2 (Mϑ<1 is required); ORDER O13. Admission-and-adapter: experiment (floor σ,
gate g, transform ψ). Own conditions: any input u, mode q and state s, a nonempty set S of
contents and need>0 with every member's complete target above need. Supplied step: none.
Conclusion: |S|(g+need)<1: if M(g+need)≥1 no simultaneous target can exceed need for all M
members, since their shares would sum to at least one despite the positive floor. -/
@[clause "11.14" 2]
theorem result_11_14_clause_2_shares (experiment : AdmittedExperiment Ω N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (S : Finset (Fin N)) (hS : S.Nonempty)
    {need : ℝ} (hn : 0 < need)
    (hall : ∀ i ∈ S, need < normalizedTarget experiment.data.toPhysicalBrownianData.data.activity.σ
      experiment.data.toPhysicalBrownianData.data.activity.g
      (assembledInputs experiment.data.toPhysicalBrownianData.data u q s) i) :
    (S.card : ℝ) * (experiment.data.toPhysicalBrownianData.data.activity.g + need) < 1 :=
  simultaneous_share_bound experiment.data.toPhysicalBrownianData.data.activity.σ_pos _
    (fun _ ↦ experiment.data.toPhysicalBrownianData.data.transform.nonneg _) S hS hn hall

/-- 11.14 clause 3 (SF3-SF4, the phase line); ORDER O13. Admission-and-adapter: experiment (rate
ν, gate g). Own conditions: the symmetric held comparison's mean equation ȳ'=ν(T(Mȳ)-ȳ) with
M≥1 members, cue support I≥0, pair link W>0, external load H>0, SF3's bistability D0>0, D1<0,
D1²>4D2D0 (D2=M²W), and any solution on [0,∞) from a nonnegative start. Supplied step: none.
Conclusion: the roots satisfy 0<x̄₋<x̄₊; a start below x̄₋ converges to zero, a start at x̄₋ stays
there, and a start above x̄₋ converges to x̄₊ (zero and x̄₊ stable, x̄₋ separating), from the
drift's sign on each interval rather than an assumed switching rule. -/
@[clause "11.14" 3]
theorem result_11_14_clause_3_phase (experiment : AdmittedExperiment Ω N n T Λ J)
    {Mr I W Hx : ℝ} (hM : 1 ≤ Mr) (hI : 0 ≤ I) (hW : 0 < W) (hH : 0 < Hx)
    (hD0 : 0 < symD0 Mr I Hx experiment.data.toPhysicalBrownianData.data.activity.g)
    (hD1 : symD1 Mr I W Hx experiment.data.toPhysicalBrownianData.data.activity.g < 0)
    (hdisc : 4 * (Mr ^ 2 * W) *
      symD0 Mr I Hx experiment.data.toPhysicalBrownianData.data.activity.g <
      symD1 Mr I W Hx experiment.data.toPhysicalBrownianData.data.activity.g ^ 2)
    {y : ℝ → ℝ}
    (hy : ScalarSolution (symDrift experiment.data.toPhysicalBrownianData.data.activity.ν
      Mr I W Hx experiment.data.toPhysicalBrownianData.data.activity.g) y) (h0 : 0 ≤ y 0) :
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    0 < symRootLow Mr I W Hx g ∧ symRootLow Mr I W Hx g < symRootHigh Mr I W Hx g ∧
    (y 0 < symRootLow Mr I W Hx g → Tendsto y atTop (𝓝 0)) ∧
    (y 0 = symRootLow Mr I W Hx g → ∀ t, 0 ≤ t → y t = symRootLow Mr I W Hx g) ∧
    (symRootLow Mr I W Hx g < y 0 → Tendsto y atTop (𝓝 (symRootHigh Mr I W Hx g))) :=
  ⟨(sym_roots experiment.data.toPhysicalBrownianData.data.activity.ν_pos hM hI hW hH hD0 hD1
      hdisc).1,
    (sym_roots experiment.data.toPhysicalBrownianData.data.activity.ν_pos hM hI hW hH hD0 hD1
      hdisc).2.1,
    sym_phase_line experiment.data.toPhysicalBrownianData.data.activity.ν_pos hM hI hW hH hD0 hD1
      hdisc hy h0⟩

/-- 11.14 clause 3 (SF4, the exact characterization); ORDER O13. Admission-and-adapter:
experiment (rate ν, gate g). Own conditions: the symmetric held comparison of M≥1 members
x_j'=ν(T(Σx)-x_j) with cue support I≥0, pair link W>0, external load H>0, required activity
need>0, SF3's bistability, and a count 1≤m*≤M. Supplied step: none. Conclusion: every sparse
launch (seeds at need, the rest at zero) has a solution on [0,∞); and SF4's root inequalities
(m*-1)need/M<x̄₋<m*·need/M and need<x̄₊ hold exactly when every solution from a launch of
1≤m<m* seeds has every member converging to zero and every solution from a launch of m*≤m≤M
seeds has every member eventually above need. -/
@[clause "11.14" 3]
theorem result_11_14_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J)
    {I W Hx need : ℝ} {M mstar : ℕ} (hM : 1 ≤ M) (hI : 0 ≤ I) (hW : 0 < W) (hH : 0 < Hx)
    (hn : 0 < need)
    (hD0 : 0 < symD0 M I Hx experiment.data.toPhysicalBrownianData.data.activity.g)
    (hD1 : symD1 M I W Hx experiment.data.toPhysicalBrownianData.data.activity.g < 0)
    (hdisc : 4 * ((M : ℝ) ^ 2 * W) *
      symD0 M I Hx experiment.data.toPhysicalBrownianData.data.activity.g <
      symD1 M I W Hx experiment.data.toPhysicalBrownianData.data.activity.g ^ 2)
    (hm1 : 1 ≤ mstar) (hmM : mstar ≤ M) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    (∀ S : Finset (Fin M), ∃ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x ∧
      ∀ j, x j 0 = sparseLaunch S need j) ∧
    ((((mstar : ℝ) - 1) * need / M < symRootLow M I W Hx g ∧
      symRootLow M I W Hx g < mstar * need / M ∧ need < symRootHigh M I W Hx g) ↔
    ((∀ m : ℕ, 1 ≤ m → m < mstar → ∀ S : Finset (Fin M), S.card = m →
        ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
          (∀ j, x j 0 = sparseLaunch S need j) → ∀ j, Tendsto (x j) atTop (𝓝 0)) ∧
     (∀ m : ℕ, mstar ≤ m → m ≤ M → ∀ S : Finset (Fin M), S.card = m →
        ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
          (∀ j, x j 0 = sparseLaunch S need j) → ∃ T, ∀ t, T ≤ t → ∀ j, need < x j t))) :=
  sym_launch_characterization experiment.data.toPhysicalBrownianData.data.activity.ν_pos hM hI hW
    hH hn hD0 hD1 hdisc hm1 hmM

/-- 11.14 clause 4 (SF2-SF6, the held symmetric launch); ORDER O15. Admission-and-adapter:
experiment (rate ν, gate g). Own conditions: the symmetric held comparison of M≥1 members
x_j'=ν(T(Σx)-x_j) with cue support I≥0, pair link W>0, external load H>0, required activity
need>0 with M(g+need)<1, SF3's bistability, SF2's critical count m* (1≤m*≤M) with SF4's root
inequalities, and any solution from a sparse launch of m seeds. Supplied step: none; the target
bands are derived from the launch through the mean's phase line. Conclusion: if m<m*, the
common target at every later time is at most T_back=T(m·need)<need and every member stays below
the held curve toward T_back (SF5), reaching any level above T_back by
ν⁻¹log((x_j(0)-T_back)/(x_low-T_back)); if m≥m*, the common target at every later time is at
least T_rise=T(m*·need)>need, every member stays above the held curve toward T_rise (SF6), a
member starting below need reaches it by SF6's logarithm, and every member is at or above need
from ν⁻¹log(T_rise/(T_rise-need)), the largest of these logarithms: the deterministic climb
(11.14 clause 13) lasts at most that long. -/
@[clause "11.14" 4 13]
theorem result_11_14_clause_4_launch (experiment : AdmittedExperiment Ω N n T Λ J)
    {I W Hx need : ℝ} {M : ℕ} (hM : 1 ≤ M) (hI : 0 ≤ I) (hW : 0 < W) (hH : 0 < Hx)
    (hn : 0 < need)
    (hq : (M : ℝ) * (experiment.data.toPhysicalBrownianData.data.activity.g + need) < 1)
    (hD0 : 0 < symD0 M I Hx experiment.data.toPhysicalBrownianData.data.activity.g)
    (hD1 : symD1 M I W Hx experiment.data.toPhysicalBrownianData.data.activity.g < 0)
    (hdisc : 4 * ((M : ℝ) ^ 2 * W) *
      symD0 M I Hx experiment.data.toPhysicalBrownianData.data.activity.g <
      symD1 M I W Hx experiment.data.toPhysicalBrownianData.data.activity.g ^ 2)
    (hm1 : 1 ≤ criticalCount M
      (((experiment.data.toPhysicalBrownianData.data.activity.g + need) * Hx /
        (1 - M * (experiment.data.toPhysicalBrownianData.data.activity.g + need)) - I) /
        (W * need)))
    (hmM : criticalCount M
      (((experiment.data.toPhysicalBrownianData.data.activity.g + need) * Hx /
        (1 - M * (experiment.data.toPhysicalBrownianData.data.activity.g + need)) - I) /
        (W * need)) ≤
      M)
    (h1 : ((criticalCount M
      (((experiment.data.toPhysicalBrownianData.data.activity.g + need) * Hx /
        (1 - M * (experiment.data.toPhysicalBrownianData.data.activity.g + need)) - I) /
        (W * need)) : ℝ) - 1) *
      need / M <
      symRootLow M I W Hx experiment.data.toPhysicalBrownianData.data.activity.g)
    (h2 : symRootLow M I W Hx experiment.data.toPhysicalBrownianData.data.activity.g <
      (criticalCount M
      (((experiment.data.toPhysicalBrownianData.data.activity.g + need) * Hx /
        (1 - M * (experiment.data.toPhysicalBrownianData.data.activity.g + need)) - I) /
        (W * need)) : ℝ) *
      need / M)
    (h3 : need < symRootHigh M I W Hx experiment.data.toPhysicalBrownianData.data.activity.g)
    (S : Finset (Fin M)) (x : Fin M → ℝ → ℝ)
    (hx : SymSystemSolution experiment.data.toPhysicalBrownianData.data.activity.ν I W Hx
      experiment.data.toPhysicalBrownianData.data.activity.g x)
    (hs : ∀ j, x j 0 = sparseLaunch S need j) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    let mstar := criticalCount M (((g + need) * Hx / (1 - M * (g + need)) - I) / (W * need))
    let Tback := symTarget M I W Hx g (S.card * need)
    let Trise := symTarget M I W Hx g (mstar * need)
    (S.card < mstar → Tback < need ∧
      (∀ t, 0 ≤ t → symTarget M I W Hx g (∑ k, x k t) ≤ Tback) ∧
      ∀ j t, 0 ≤ t → x j t ≤ Tback + (x j 0 - Tback) * Real.exp (-ν * t) ∧
        ∀ xlow, Tback < xlow → xlow ≤ x j 0 →
          Real.log ((x j 0 - Tback) / (xlow - Tback)) / ν ≤ t → x j t ≤ xlow) ∧
    (mstar ≤ S.card → need < Trise ∧
      (∀ t, 0 ≤ t → Trise ≤ symTarget M I W Hx g (∑ k, x k t)) ∧
      ∀ j t, 0 ≤ t → Trise + (x j 0 - Trise) * Real.exp (-ν * t) ≤ x j t ∧
        (x j 0 < need → passageTime ν Trise (x j 0) need ≤ t → need ≤ x j t) ∧
        (Real.log (Trise / (Trise - need)) / ν ≤ t → need ≤ x j t)) :=
  sym_launch_bands_clocks experiment.data.toPhysicalBrownianData.data.activity.ν_pos hM hI hW hH hn
    hq hD0 hD1 hdisc hm1 hmM h1 h2 h3 S x hx hs

/-- 11.14 clause 4 (SF5-SF6, a band carried to the continuing reference); ORDER O15.
Admission-and-adapter: experiment (rate ν) and a verified continuing reference R. Own
conditions: a member i and times 0≤t0≤t≤H. Supplied step: none (no band is assumed: each part
holds for whatever band the reference's targets keep; the launch theorem above derives the
bands, and 11.14's SF8 envelopes give them for the continuing learner). Conclusion: (SF5)
targets at most T_back on (t0,t] keep the activity at most
T_back+(x(t0)-T_back)e^{-ν(t-t0)}, so from x(t0)≥x_low>T_back it is at most x_low once
t-t0≥ν⁻¹log((x(t0)-T_back)/(x_low-T_back)); (SF6) targets at least T_rise keep it at least
T_rise+(x(t0)-T_rise)e^{-ν(t-t0)}, so from x(t0)<need<T_rise it is at least need once
t-t0≥ν⁻¹log((T_rise-x(t0))/(T_rise-need)). -/
@[clause "11.14" 4]
theorem result_11_14_clause_4 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {t0 t : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ H) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    (∀ Tb, (∀ s ∈ Ioc t0 t, R.target i s ≤ Tb) →
      x t ≤ Tb + (x t0 - Tb) * Real.exp (-ν * (t - t0)) ∧
      ∀ xlow, Tb < xlow → xlow ≤ x t0 →
        Real.log ((x t0 - Tb) / (xlow - Tb)) / ν ≤ t - t0 → x t ≤ xlow) ∧
    (∀ Tr, (∀ s ∈ Ioc t0 t, Tr ≤ R.target i s) →
      Tr + (x t0 - Tr) * Real.exp (-ν * (t - t0)) ≤ x t ∧
      ∀ need, x t0 < need → need < Tr → passageTime ν Tr (x t0) need ≤ t - t0 → need ≤ x t) :=
  result_11_14_clause_4_general experiment.toNoise R i h0 ht hH

/-- 11.14 clause 5 (graded routes); ORDER O13. Admission-and-adapter: experiment (floor σ, gate g,
transform ψ). Own conditions: any input u, mode q and state s, a member i and need>0. Supplied
step: none. Conclusion: the exact next-member test is J_i>(g+need)·P with the whole pool P; and in
any symmetric comparison whose members all sit at a common function of the total (x_j=T(Σx)),
every equilibrium has equal members, so none has only some members above need. -/
@[clause "11.14" 5]
theorem result_11_14_clause_5 (experiment : AdmittedExperiment Ω N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) {need : ℝ} (hn : 0 < need) :
    let d := experiment.data.toPhysicalBrownianData.data
    let Jv := assembledInputs d u q s
    (need < normalizedTarget d.activity.σ d.activity.g Jv i ↔
      (d.activity.g + need) * pool d.activity.σ Jv < Jv i) ∧
    (∀ {M : ℕ} (x : Fin M → ℝ) (Tc : ℝ → ℝ), (∀ j, x j = Tc (∑ k, x k)) →
      (∀ j k, x j = x k) ∧ ¬ ∃ j k, need ≤ x j ∧ x k < need) :=
  result_11_14_clause_5_general experiment.toNoise u q s i hn

/-- 11.14 clause 5 (a graded route: the next member's duration and the reached members'
retention); ORDER O15. Admission-and-adapter: experiment (rate ν) and a verified continuing
reference R, every writer continuing. Own conditions: a member i and a step (t0,t1] in [0,H].
Supplied step: none. Conclusion: (next member) a complete target at least T>need over the step
brings i from below need to need by t1 when the step lasts at least SF6's passage time from
x_i(t0), and with the target held at T over the step it does so exactly then: the necessary
duration; (reached member) i stays at or above need over [t0,t1] exactly when its SF1
convolution e^{-ν(s-t0)}x_i(t0)+ν∫_{t0}^{s}e^{-ν(s-u)}T_i(u)du stays at or above need there. A
graded route is a permutation whose steps pass the first test while every member already
reached passes the second (or the round test of the next theorem). -/
@[clause "11.14" 5]
theorem result_11_14_clause_5_route (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {t0 t1 Tst need : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ H) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    ((∀ s ∈ Ioc t0 t1, Tst ≤ R.target i s) → x t0 < need → need < Tst →
      passageTime ν Tst (x t0) need ≤ t1 - t0 → need ≤ x t1) ∧
    ((∀ s ∈ Ioc t0 t1, R.target i s = Tst) → x t0 < need → need < Tst →
      (need ≤ x t1 ↔ passageTime ν Tst (x t0) need ≤ t1 - t0)) ∧
    ((∀ s ∈ Icc t0 t1, need ≤ x s) ↔ ∀ s ∈ Icc t0 t1,
      need ≤ Real.exp (-ν * (s - t0)) * x t0 +
        ν * ∫ u in t0..s, Real.exp (-ν * (s - u)) * R.target i u) :=
  graded_step R i h0 h01 h1

/-- 11.14 clause 5 (the attention-round retention test, sufficiency); ORDER O15.
Admission-and-adapter: experiment (rate ν) and a verified continuing reference R. Own
conditions: a reached member i at or above need at the rounds' start p; native balanced rounds
in which i is attended for ρ, 0<ρ≤P, from its first selection q0≥p and every period P after
(P=N_held·Δ for N_held members spaced Δ≥ρ, q0-p at most (N_held-1)Δ); lower envelopes: its
complete target at least T_off throughout and at least T_att≥T_off on its pulses. Supplied step:
none. Conclusion: every trough x_i(q0+kP) is at least the periodic trough
T_off+(T_att-T_off)(e^{νρ}-1)/(e^{νP}-1) plus the first trough's excess decayed by e^{-νkP} (later
troughs are convex combinations of the first and the periodic trough); and if the last
initial-wait activity T_off+(x_i(p)-T_off)e^{-ν(q0-p)} and the periodic trough are both at least
need, i stays at or above need throughout [p,H]. -/
@[clause "11.14" 5]
theorem result_11_14_clause_5_rounds (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {p q0 P ρ Toff Tatt need : ℝ} (hp : 0 ≤ p) (hq0 : p ≤ q0) (hρ : 0 < ρ) (hρP : ρ ≤ P)
    (hTT : Toff ≤ Tatt)
    (off : ∀ s ∈ Ioc p (H : ℝ), Toff ≤ R.target i s)
    (att : ∀ k : ℕ, ∀ s ∈ Ioc (q0 + k * P) (q0 + k * P + ρ), s ≤ H → Tatt ≤ R.target i s)
    (hstart : need ≤ R.path.IccExtend H.coe_nonneg p (.inr (.inl i)))
    (wait : need ≤ referenceActivity experiment.data.toPhysicalBrownianData.data.activity.ν Toff
      (R.path.IccExtend H.coe_nonneg p (.inr (.inl i))) (q0 - p))
    (trough : need ≤ Toff + (Tatt - Toff) *
      (Real.exp (experiment.data.toPhysicalBrownianData.data.activity.ν * ρ) - 1) /
      (Real.exp (experiment.data.toPhysicalBrownianData.data.activity.ν * P) - 1)) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    let tr := Toff + (Tatt - Toff) * (Real.exp (ν * ρ) - 1) / (Real.exp (ν * P) - 1)
    let y0 := referenceActivity ν Toff (x p) (q0 - p)
    (∀ k : ℕ, q0 + k * P ≤ H → tr + (y0 - tr) * Real.exp (-ν * P) ^ k ≤ x (q0 + k * P)) ∧
    ∀ s ∈ Icc p (H : ℝ), need ≤ x s :=
  round_retention R i hp hq0 hρ hρP hTT off att hstart wait trough

/-- 11.14 clause 5 (the attention-round test, its obstruction); ORDER O15.
Admission-and-adapter: experiment (rate ν) and a verified continuing reference R. Own
conditions: a member i, rounds as in the previous theorem (start p, first selection q0≥p,
pulses of length ρ every P, 0<ρ≤P); upper envelopes: its complete target at most T_off outside
its pulses and at most T_att on them. Supplied step: none. Conclusion: every trough
x_i(q0+kP) is at most the periodic trough plus the first trough's excess decayed by e^{-νkP}; so
a strict periodic-trough deficit, or a first-trough deficit, obstructs continued holding, and
with both envelopes held exactly the troughs are exactly
T_off+(T_att-T_off)(e^{νρ}-1)/(e^{νP}-1)+(y_0-trough)e^{-νkP}: the exact constant-target round
test. -/
@[clause "11.14" 5]
theorem result_11_14_clause_5_obstruction (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {p q0 P ρ Toff Tatt : ℝ} (hp : 0 ≤ p) (hq0 : p ≤ q0) (hρ : 0 < ρ) (hρP : ρ ≤ P)
    (offU : ∀ s ∈ Ioc p (H : ℝ), (∀ k : ℕ, s ∉ Ioc (q0 + k * P) (q0 + k * P + ρ)) →
      R.target i s ≤ Toff)
    (attU : ∀ k : ℕ, ∀ s ∈ Ioc (q0 + k * P) (q0 + k * P + ρ), s ≤ H → R.target i s ≤ Tatt) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    let tr := Toff + (Tatt - Toff) * (Real.exp (ν * ρ) - 1) / (Real.exp (ν * P) - 1)
    let y0 := referenceActivity ν Toff (x p) (q0 - p)
    ∀ k : ℕ, q0 + k * P ≤ H → x (q0 + k * P) ≤ tr + (y0 - tr) * Real.exp (-ν * P) ^ k :=
  round_troughs_upper R i hp hq0 hρ hρP offU attU

/-- 11.14 clause 6 (SF10); ORDER O15. Admission-and-adapter: experiment and its constructed run,
all writers and noise continuing. Own conditions: horizon H, the new members, a count m, need,
for each member two deterministic target functions lo_i, hi_i (interval integrable on [0,H];
whole-interval envelopes that may change in time), and an event E of failure at most ε on which
every member's actual complete target lies in [lo_i(t),hi_i(t)] throughout [0,H] (whole interval,
not only until that member's hit). Supplied step: none. Conclusion: the probability that at least
m members are at or above need at the same time lies between the quorum probability of the
same-innovation lower moving-target comparisons minus ε and that of the upper comparisons plus
ε; no conditioning on E and no independence. -/
@[clause "11.14" 6]
theorem result_11_14_clause_6 (experiment : AdmittedExperiment Ω N n T Λ J) (H : ℝ≥0)
    (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (lo hi : Fin N → ℝ → ℝ)
    (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H) (E : Set Ω) {ε : ℝ}
    (hfail : experiment.data.μ.real Eᶜ ≤ ε)
    (enclosure : ∀ z ∈ E, ∀ i ∈ members, ∀ t : HorizonTime (H : ℝ),
      lo i t ≤ actualTarget experiment.data.toPhysicalBrownianData i z t ∧
        actualTarget experiment.data.toPhysicalBrownianData i z t ≤ hi i t) :
    let S := experiment.data.toPhysicalBrownianData
    S.μ.real {z | searchQuorum members m need
        (fun i ↦ actualScalarOUPath S H i (lo i) (hlo i) z)} - ε ≤
        S.μ.real {z | searchQuorum members m need (fun i ↦ actualScalarPath S H i z)} ∧
      S.μ.real {z | searchQuorum members m need (fun i ↦ actualScalarPath S H i z)} ≤
        S.μ.real {z | searchQuorum members m need
          (fun i ↦ actualScalarOUPath S H i (hi i) (hhi i) z)} + ε :=
  result_11_14_clause_6_general experiment.toNoise H members m need lo hi hlo hhi E hfail
    enclosure

/-- 11.14 clause 9; ORDER O15. Admission-and-adapter: experiment and its run (the members'
actual activity innovations). Own conditions: horizon H, members, need. Supplied step: none.
Conclusion: for the reflected comparisons with deterministic target functions c_i (interval
integrable on [0,H], pointwise targets that may change in time) and starts s_i, driven by the
actual innovations, the simultaneous-quorum probability cannot increase when the required count
rises, and cannot increase when the starts or the pointwise targets on [0,H] are lowered
(same-noise comparison). -/
@[clause "11.14" 9]
theorem result_11_14_clause_9 (experiment : AdmittedExperiment Ω N n T Λ J) (H : ℝ≥0)
    (members : Finset (Fin N)) (need : ℝ) :
    let S := experiment.data.toPhysicalBrownianData
    let Q := fun (c : Fin N → ℝ → ℝ) (hc : ∀ i, IntervalIntegrable (c i) volume 0 H)
      (st : Fin N → ℝ) (m : ℕ) ↦ S.μ.real {z | searchQuorum members m need
        (fun i ↦ scalarOUPath H.coe_nonneg (actualScalarRate S) (c i) (hc i) (st i)
          (actualScalarDriver S H i z))}
    (∀ c hc st m m', m ≤ m' → Q c hc st m' ≤ Q c hc st m) ∧
    (∀ c c' hc hc' st st' m, (∀ i, ∀ t ∈ Icc 0 (H : ℝ), c i t ≤ c' i t) → (∀ i, 0 ≤ st i) →
      (∀ i, st i ≤ st' i) → Q c hc st m ≤ Q c' hc' st' m) :=
  result_11_14_clause_9_general experiment.toNoise H members need

/-- 11.14 clause 10 (SF12); ORDER O20. Admission-and-adapter: experiment (constant noise, its
loading rows on independent Brownian sources) and its constructed run, all writers and noise
continuing. Own conditions: a deadline t > 0, the members, a count m, need; an upper target function
hi (interval integrable on [0,t]) and an event E of failure at most ε on which every member's actual
complete target is at most hi throughout [0,t] (the upper envelope of (SF10)); every member's start
at most z⁺; the upper comparison's deterministic activity convolution x̄⁺ of hi from z⁺ at most need
− d on [0,t], d > 0 (d_short); every member's activity loading row of Euclidean norm at most χ (like
members); the members' actual activity innovations on [0,t] independent (the independent like-member
case). Supplied step: none. Conclusion: the probability that at least m members are at or above need
at one time by t, Pr{t_m ≤ t}, is at most min{1, ε + C(N,m)(min{1, 2e^{−d²/(8𝒱(t))}})^m}, N the
number of members and 𝒱(t) = χ²(e^{2νt} − 1)/(2ν); the proof gives each member's factor with χ²t in
place of 𝒱(t), which is at most 𝒱(t). At constant noise this is the corner; on the mind's own noise,
result_11_14_clause_10_state. -/
@[clause "11.14" 10]
theorem result_11_14_clause_10 (experiment : AdmittedExperiment Ω N n T Λ J) (t : ℝ≥0)
    (ht : 0 < t) (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (hi : ℝ → ℝ)
    (hhi : IntervalIntegrable hi volume 0 t) {zp d χ ε : ℝ} (hd : 0 < d)
    (hzp : ∀ z, ∀ i ∈ members,
      mindActivity (experiment.data.toPhysicalBrownianData.start z).val i ≤ zp)
    (hshort : ∀ s ∈ Icc (0 : ℝ) t,
      expConv experiment.data.toPhysicalBrownianData.data.activity.ν zp hi s ≤ need - d)
    (E : Set Ω) (hfail : experiment.data.μ.real Eᶜ ≤ ε)
    (enclosure : ∀ z ∈ E, ∀ i ∈ members, ∀ s : HorizonTime (t : ℝ),
      actualTarget experiment.data.toPhysicalBrownianData i z s ≤ hi s)
    (hχ : ∀ i ∈ members,
      Real.sqrt (loadNormSq (experiment.constant.matrix (.inr (.inl i)))) ≤ χ)
    (hind : iIndepFun (fun (i : members) z ↦
      actualScalarDriver experiment.data.toPhysicalBrownianData t i z) experiment.data.μ) :
    experiment.data.μ.real {z | searchQuorum members m need
        (fun i ↦ actualScalarPath experiment.data.toPhysicalBrownianData t i z)} ≤
      min 1 (ε + (members.card.choose m : ℝ) *
        min 1 (2 * Real.exp (-(d ^ 2 / (8 * (χ ^ 2 *
          (Real.exp (2 * experiment.data.toPhysicalBrownianData.data.activity.ν * t) - 1) /
            (2 * experiment.data.toPhysicalBrownianData.data.activity.ν)))))) ^ m) :=
  independent_shortfall_SF12 experiment t ht members m need hi hhi hd hzp hshort E hfail enclosure
    hχ hind

/-- 11.14 clause 10 (SF12), on the mind's own noise on every draw; ORDER O25 (O23 at one
truncation). Admission-and-adapter: experiment on the mind's own noise (StateExperiment: an
admitted instance whose noise amplitude reads its state, input and focus, C3, with its ground,
world and square-integrable start; its truncation is only the first of the levels) and the run on
the mind's own driver (`StateExperiment.own`: the limit of the levels' drivers, on almost every draw
a level's driver whose exit is beyond the experiment's horizon, so that the run is that level's run
on its own noise through that horizon, `StateExperiment.own_run`; after it the own driver is
constant), all writers and noise continuing. Own conditions: a deadline t > 0 (the innovations are
the mind's own up to the experiment's horizon), the members, a count m, need; an upper target
function hi (interval integrable on [0,t]) and an event E of failure at most ε on which every
member's complete target
on that run is at most hi throughout [0,t] (the upper envelope of (SF10)); every member's start at
most z⁺; the upper comparison's deterministic activity convolution x̄⁺ of hi from z⁺ at most
need − d on [0,t], d > 0 (d_short); every member's activity loading row of Euclidean norm at most χ
at every admissible argument (like members; C1's global activity bound); the members' own activity
innovations on [0,t] independent (the independent like-member case). Supplied step: none.
Conclusion: the probability that at least m members are at or above need at one time by t,
Pr{t_m ≤ t}, is at most min{1, ε + C(N,m)(min{1, 2e^{−d²/(8𝒱(t))}})^m}, N the number of members
and 𝒱(t) = χ²(e^{2νt} − 1)/(2ν); each member's factor is the tail of its own innovation, with χ²t in
place of 𝒱(t) (`StateExperiment.own_tail`). -/
@[clause "11.14" 10]
theorem result_11_14_clause_10_state (experiment : StateExperiment Ω N n T Λ J) (t : ℝ≥0)
    (ht : 0 < t) (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (hi : ℝ → ℝ)
    (hhi : IntervalIntegrable hi volume 0 t) {zp d χ ε : ℝ} (hd : 0 < d)
    (hzp : ∀ z, ∀ i ∈ members, mindActivity (experiment.start.state z).val i ≤ zp)
    (hshort : ∀ s ∈ Icc (0 : ℝ) t,
      expConv experiment.own.data.toPhysicalNoiseData.data.activity.ν zp hi s ≤ need - d)
    (E : Set Ω) (hfail : experiment.ground.μ.real Eᶜ ≤ ε)
    (enclosure : ∀ z ∈ E, ∀ i ∈ members, ∀ s : HorizonTime (t : ℝ),
      actualTarget experiment.own.data.toPhysicalNoiseData i z s ≤ hi s)
    (hχ : ∀ i ∈ members, ∀ z ∈ instanceArgumentDomain,
      ∑ k, (experiment.mind.amplitude z (.inr (.inl i)) k) ^ 2 ≤ χ ^ 2)
    (hind : iIndepFun (fun (i : members) z ↦
      actualScalarDriver experiment.own.data.toPhysicalNoiseData t i z) experiment.ground.μ) :
    experiment.ground.μ.real {z | searchQuorum members m need
        (fun i ↦ actualScalarPath experiment.own.data.toPhysicalNoiseData t i z)} ≤
      min 1 (ε + (members.card.choose m : ℝ) *
        min 1 (2 * Real.exp (-(d ^ 2 / (8 * (χ ^ 2 *
          (Real.exp (2 * experiment.own.data.toPhysicalNoiseData.data.activity.ν * t) - 1) /
            (2 * experiment.own.data.toPhysicalNoiseData.data.activity.ν)))))) ^ m) := by
  set S := experiment.own.data.toPhysicalNoiseData
  have : IsProbabilityMeasure S.μ := experiment.ground.probability
  refine shortfall_SF12_of_tail S t members m need hi hhi hzp hshort E hfail enclosure
    (fun i hi' ↦ le_min measureReal_le_one ?_) hind
  by_cases hχ0 : χ ^ 2 = 0
  · have h2 : 2 * Real.exp (-(d ^ 2 / (8 * (χ ^ 2 * (Real.exp (2 * S.data.activity.ν * t) - 1) /
        (2 * S.data.activity.ν))))) = 2 := by
      rw [hχ0]
      simp
    rw [h2]
    exact measureReal_le_one.trans (by norm_num)
  · have hχ2 : 0 < χ ^ 2 := lt_of_le_of_ne (sq_nonneg χ) (Ne.symm hχ0)
    have hG : 0 < |χ| := abs_pos.mpr fun h ↦ hχ0 (by rw [h]; ring)
    have htail := experiment.own_tail (.inr (.inl i)) hG
      (fun z hz ↦ by rw [sq_abs]; exact hχ i hi' z hz) t (half_pos hd)
    have hae : {z | ∃ r : HorizonTime (t : ℝ), d / 2 ≤ |actualScalarDriver S t i z r|} ≤ᵐ[S.μ]
        {ω | ∃ r ≤ t, d / 2 ≤ |experiment.ownPath r ω (.inr (.inl i))|} := by
      filter_upwards [physicalBrownian_good_ae S] with z hzG hz
      obtain ⟨r, hr⟩ := hz
      refine ⟨(r : ℝ).toNNReal, Real.toNNReal_le_iff_le_coe.mpr r.2.2, ?_⟩
      rw [← experiment.own_driver_eq hzG, ← actualScalarDriver_apply]
      exact hr
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)).trans
      (htail.trans ?_)
    rw [sq_abs]
    exact shortfall_exponent_le S.data.activity.ν_pos ht hχ2

/-- 11.14 clause 11 (SF15-SF17); ORDER O13. Admission-and-adapter: experiment (gate g). Own
conditions: M members, need>0, M(g+need)<1. Supplied step: none. Conclusion: (SF15) the exact share
change (PΔJ-JΔP)/(P(P+ΔP)); (SF16) at fixed link the real count changes by
(ϑΔH/(1-Mϑ)-ΔI)/(W·need), and along differentiable H, I, W its rate is
(ϑḢ/(1-Mϑ)-İ)/(W·need)-R·Ẇ/W; (SF17) from zero new activity a higher content with links W_h and
external-load slope L_h makes the target exceed need exactly when (W_h-ϑL_h/(1-Mϑ))x_h exceeds
ϑH0/(1-Mϑ)-I0; and a growing common link W∞+(W0-W∞)e^{-Ωt} passes the required strength exactly
after Ω⁻¹log((W∞-W0)/(W∞-W_req)). -/
@[clause "11.14" 11]
theorem result_11_14_clause_11 (experiment : AdmittedExperiment Ω N n T Λ J) {M : ℕ}
    {need : ℝ} (hn : 0 < need)
    (hq : (M : ℝ) * (experiment.data.toPhysicalBrownianData.data.activity.g + need) < 1) :
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    let ϑ := g + need
    let Rc := fun Hx I W : ℝ ↦ (ϑ * Hx / (1 - M * ϑ) - I) / (W * need)
    (∀ Jv P dJ dP : ℝ, 0 < P → 0 < P + dP →
      (Jv + dJ) / (P + dP) - Jv / P = (P * dJ - Jv * dP) / (P * (P + dP))) ∧
    (∀ Hx I W dH dI : ℝ, 0 < W →
      Rc (Hx + dH) (I + dI) W - Rc Hx I W = (ϑ * dH / (1 - M * ϑ) - dI) / (W * need)) ∧
    (∀ (Hx I W : ℝ → ℝ) (t dH dI dW : ℝ), HasDerivAt Hx dH t → HasDerivAt I dI t →
      HasDerivAt W dW t → 0 < W t →
      HasDerivAt (fun s ↦ Rc (Hx s) (I s) (W s))
        ((ϑ * dH / (1 - M * ϑ) - dI) / (W t * need) - Rc (Hx t) (I t) (W t) * dW / W t) t) ∧
    (∀ H0 I0 Wh Lh xh W : ℝ, 0 < H0 + Lh * xh → 0 ≤ I0 + Wh * xh → 0 < W →
      (need < max ((I0 + Wh * xh + W * 0) / ((H0 + Lh * xh) + M * (I0 + Wh * xh + W * 0)) - g) 0 ↔
        ϑ * H0 / (1 - M * ϑ) - I0 < (Wh - ϑ * Lh / (1 - M * ϑ)) * xh)) ∧
    (∀ W0 Winf Wreq Ω t : ℝ, W0 ≤ Wreq → Wreq < Winf → 0 < Ω →
      (Wreq < Winf + (W0 - Winf) * Real.exp (-Ω * t) ↔
        Real.log ((Winf - W0) / (Winf - Wreq)) / Ω < t)) :=
  result_11_14_clause_11_general experiment.toNoise hn hq

/-- 11.14 clause 11 (SF18); ORDER O13. Admission-and-adapter: experiment (its full II drift).
Own conditions: any input u, mode q, physical state s and relation (i,j). Supplied step: none.
Conclusion: the relation's full II drift is positive (negative) exactly when
(1-β)c_jE_i+βx_i(c_j-W_ij) is, E_i the complete prediction error: a coactive pair need not
strengthen when the correcting writer outweighs binding. -/
@[clause "11.14" 11]
theorem result_11_14_clause_11_sign (experiment : AdmittedExperiment Ω N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i j : Fin N) :
    let d := experiment.data.toPhysicalBrownianData.data
    let E := d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l
    (0 < assembledDrift d u q s (.inl (i, j)) ↔
      0 < (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) ∧
    (assembledDrift d u q s (.inl (i, j)) < 0 ↔
      (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j) < 0) :=
  result_11_14_clause_11_sign_general experiment.toNoise u q s hs i j

/-- 11.14 clause 12 (SF19, the change persists); ORDER O13. Admission-and-adapter: experiment
(floor σ, gate g, rate ν). Own conditions: (SF19) any input u, mode q, state s, an old member i
and its required activity need_old>0; (persistence) the symmetric held comparison of M new
members x_j'=ν(T(Σx)-x_j) with cue support I≥0, link W>0, external load H>0, every member
starting at or above need≥0 and T(M·need)>need (the high faces inward). Supplied step: none.
Conclusion: the old member's target is below need_old exactly when
(1-ϑ_old)J_i<ϑ_old·H_i^post; and the completed change persists: every new member stays at or
above need at every later time under the same (restored) conditions. -/
@[clause "11.14" 12]
theorem result_11_14_clause_12 (experiment : AdmittedExperiment Ω N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) {needOld : ℝ}
    (hold : 0 < needOld) {M : ℕ} {I W Hx need : ℝ} (hI : 0 ≤ I) (hW : 0 < W) (hH : 0 < Hx)
    (hn : 0 ≤ need) (x : Fin M → ℝ → ℝ)
    (hx : ∀ j, ∀ t, 0 ≤ t → HasDerivAt (x j)
      (experiment.data.toPhysicalBrownianData.data.activity.ν *
        (max ((I + W * ∑ k, x k t) / (Hx + M * (I + W * ∑ k, x k t)) -
          experiment.data.toPhysicalBrownianData.data.activity.g) 0 - x j t)) t)
    (hstart : ∀ j, need ≤ x j 0)
    (hhigh : need < max ((I + W * (M * need)) / (Hx + M * (I + W * (M * need))) -
      experiment.data.toPhysicalBrownianData.data.activity.g) 0) :
    let d := experiment.data.toPhysicalBrownianData.data
    let Jv := assembledInputs d u q s
    (normalizedTarget d.activity.σ d.activity.g Jv i < needOld ↔
      (1 - (d.activity.g + needOld)) * Jv i <
        (d.activity.g + needOld) * (d.activity.σ + ∑ j ∈ Finset.univ.erase i, Jv j)) ∧
    ∀ t, 0 ≤ t → ∀ j, need ≤ x j t :=
  ⟨old_view_test experiment.data.toPhysicalBrownianData.data.activity.σ_pos _
      (fun _ ↦ experiment.data.toPhysicalBrownianData.data.transform.nonneg _) i hold,
    symmetric_high_invariant experiment.data.toPhysicalBrownianData.data.activity.ν_pos hI hW hH
      hn x hx hstart hhigh⟩

/-- 11.14 clause 12 (SF19, the old view's decline on the actual mind); ORDER O15.
Admission-and-adapter: C, an admitted application with a continuing-learning reference (every
writer continuing) and its corridor control. Own conditions: an old member i, times
0≤t0≤t≤H, and SF19 supplying a continuing post-flip upper target T_up>0: along the reference,
(1-(g+T_up))J_i≤(g+T_up)H_i^post throughout (t0,t]. Supplied step: none. Conclusion: with
probability at least 1-ε, the reference target stays at most T_up on (t0,t], the reference
activity at t is at most T_up+(x̄(t0)-T_up)e^{-ν(t-t0)} (SF5's decline from its upper start),
the actual activity at most that plus E, and once that bound plus E is below need_old (a strict
deficit allowance for the noisy mind) the actual activity is below need_old: the old member is
lost. -/
@[clause "11.14" 12]
theorem result_11_14_clause_12_actual (C : AdmittedLearning Ω N n T Λ J) (i : Fin N)
    {t0 t Tup needOld : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ C.run.horizon)
    (hTup : 0 < Tup)
    (sf19 : ∀ z ∈ C.run.good, ∀ s ∈ Ioc t0 t,
      (1 - (C.run.data.toPhysicalNoiseData.data.activity.g + Tup)) *
          (C.run.reference z).useful i s ≤
        (C.run.data.toPhysicalNoiseData.data.activity.g + Tup) * (C.run.reference z).rest i s) :
    let ν := C.run.data.toPhysicalNoiseData.data.activity.ν
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      (∀ s ∈ Ioc t0 t, (C.run.reference z).target i s ≤ Tup) ∧
      C.run.refCoordinate z (.inr (.inl i)) t ≤
        Tup + (C.run.refCoordinate z (.inr (.inl i)) t0 - Tup) * Real.exp (-ν * (t - t0)) ∧
      C.run.coordinate z (.inr (.inl i)) t ≤
        Tup + (C.run.refCoordinate z (.inr (.inl i)) t0 - Tup) * Real.exp (-ν * (t - t0)) +
          C.run.control.error ∧
      (Tup + (C.run.refCoordinate z (.inr (.inl i)) t0 - Tup) * Real.exp (-ν * (t - t0)) +
          C.run.control.error < needOld → C.run.coordinate z (.inr (.inl i)) t < needOld)} :=
  result_11_14_clause_12_actual_general C.toNoise i h0 ht hH hTup sf19

/-- 11.14 clause 13; ORDER O13. Admission-and-adapter: experiment, a draw z of its constructed
run and a verified continuing reference R. Own conditions: a content i. Supplied step: none.
Conclusion: the actual activity of i is continuous in time on every draw, and so is its
reference activity: a change of view is a climb, never a jump. -/
@[clause "11.14" 13]
theorem result_11_14_clause_13 (experiment : AdmittedExperiment Ω N n T Λ J) (i : Fin N)
    (z : Ω) {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) :
    Continuous (fun t ↦
      mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state t) i) ∧
    Continuous (fun t ↦ R.path.IccExtend H.coe_nonneg t (.inr (.inl i))) :=
  result_11_14_clause_13_general experiment.toNoise i z R

/-- 11.14 clause 13 (the wait); ORDER O15. Admission-and-adapter: experiment and its
constructed run, all writers and noise continuing. Own conditions: as in clause 6: a deadline H,
the new members, a count m, need, whole-interval deterministic target functions lo_i, hi_i
enclosing the members' actual complete targets on an event of failure at most ε, and a wait
level ε_wait at least the upper comparisons' quorum probability by H plus ε (SF10's upper
trigger bound). Supplied step: none. Conclusion: the wait for m members to be at or above need
at the same time exceeds H with probability at least 1-ε_wait. -/
@[clause "11.14" 13]
theorem result_11_14_clause_13_wait (experiment : AdmittedExperiment Ω N n T Λ J)
    (H : ℝ≥0) (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (lo hi : Fin N → ℝ → ℝ)
    (hlo : ∀ i, IntervalIntegrable (lo i) volume 0 H)
    (hhi : ∀ i, IntervalIntegrable (hi i) volume 0 H) (E : Set Ω) {ε εwait : ℝ}
    (hfail : experiment.data.μ.real Eᶜ ≤ ε)
    (enclosure : ∀ z ∈ E, ∀ i ∈ members, ∀ t : HorizonTime (H : ℝ),
      lo i t ≤ actualTarget experiment.data.toPhysicalBrownianData i z t ∧
        actualTarget experiment.data.toPhysicalBrownianData i z t ≤ hi i t)
    (deadline : experiment.data.μ.real {z | searchQuorum members m need
      (fun i ↦ actualScalarOUPath experiment.data.toPhysicalBrownianData H i (hi i) (hhi i) z)} +
        ε ≤ εwait) :
    1 - εwait ≤ experiment.data.μ.real {z | ¬ searchQuorum members m need
      (fun i ↦ actualScalarPath experiment.data.toPhysicalBrownianData H i z)} :=
  result_11_14_clause_13_wait_general experiment.toNoise H members m need lo hi hlo hhi E hfail
    enclosure deadline

/-- 11.14 clause 14; ORDER O13. Admission-and-adapter: C, an admitted application with a
continuing-learning reference (writers continuing) and its corridor control. Own conditions:
the new members and need. Supplied step: none. Conclusion: with probability at least 1-ε, at
every time of [0,H] the number of members actually at or above need is at least the number whose
reference activity clears need+E and at most the number at or above need-E: the held reference is
not asserted to be the mean, its margins carry a finite-time probability, and thin margins decide
nothing. -/
@[clause "11.14" 14]
theorem result_11_14_clause_14 (C : AdmittedLearning Ω N n T Λ J)
    (members : Finset (Fin N)) (need : ℝ) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      (members.filter (fun i ↦ need + C.run.control.error ≤
          C.run.refCoordinate z (.inr (.inl i)) t)).card ≤
        (members.filter (fun i ↦ need ≤ C.run.coordinate z (.inr (.inl i)) t)).card ∧
      (members.filter (fun i ↦ need ≤ C.run.coordinate z (.inr (.inl i)) t)).card ≤
        (members.filter (fun i ↦ need - C.run.control.error ≤
          C.run.refCoordinate z (.inr (.inl i)) t)).card} :=
  result_11_14_clause_14_general C.toNoise members need

/-- 11.14 clause 14 (the held-coefficient comparison on the actual mind: the low region);
ORDER O15. Admission-and-adapter: C, an admitted application with a continuing-learning
reference (every writer continuing) and its corridor control. Own conditions: the new members S
(nonempty), need, coefficient intervals certified along the reference on [0,H] (SF7: every
within-set link in [W⁻,W⁺], every member's remaining raw support in [I⁻,I⁺], the external load in
[H⁻,H⁺], H⁻>0: the full signed coefficient changes paid), a starting total new activity at most
X_b, SF8's upper envelope T₊ increasing on [0,X_b] and the low region inward,
|S|·T₊(X_b)<X_b. Supplied step: none. Conclusion: with probability at least 1-ε, at every t in
[0,H] the reference total stays at most X_b, each member's actual activity is at most its
SF5 pullback curve T₊(X_b)+(x̄_i(0)-T₊(X_b))e^{-νt} plus the corridor error E, and the number
of members actually at or above need is at most the number whose curve plus E reaches need: the
held-coefficient conclusion holds for the noisy learner only through these enclosures and
margins, not as its mean. -/
@[clause "11.14" 14]
theorem result_11_14_clause_14_low (C : AdmittedLearning Ω N n T Λ J)
    (S : Finset (Fin N)) (hS : S.Nonempty) (need : ℝ) {Wl Wh Il Ih Hl Hh Xb : ℝ} (hHl : 0 < Hl)
    (coeff : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      CoefficientIntervals (C.run.reference z) S Wl Wh Il Ih Hl Hh s)
    (start : ∀ z ∈ C.run.good, (C.run.reference z).total S 0 ≤ Xb)
    (inward : (S.card : ℝ) * sf8Upper C.run.data.toPhysicalNoiseData.data.transform.ψ
      C.run.data.toPhysicalNoiseData.data.activity.g S.card Wl Wh Il Ih Hl Xb < Xb)
    (mono : MonotoneOn (sf8Upper C.run.data.toPhysicalNoiseData.data.transform.ψ
      C.run.data.toPhysicalNoiseData.data.activity.g S.card Wl Wh Il Ih Hl) (Icc 0 Xb)) :
    let d := C.run.data.toPhysicalNoiseData.data
    let Tb := sf8Upper d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hl Xb
    let curve := fun (z : Ω) (i : Fin N) (t : ℝ) ↦
      Tb + (C.run.refCoordinate z (.inr (.inl i)) 0 - Tb) * Real.exp (-d.activity.ν * t)
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      (C.run.reference z).total S t ≤ Xb ∧
      (∀ i ∈ S, C.run.coordinate z (.inr (.inl i)) t ≤ curve z i t + C.run.control.error) ∧
      (S.filter (fun i ↦ need ≤ C.run.coordinate z (.inr (.inl i)) t)).card ≤
        (S.filter (fun i ↦ need ≤ curve z i t + C.run.control.error)).card} :=
  result_11_14_clause_14_low_general C.toNoise S hS need hHl coeff start inward mono

/-- 11.14 clause 14 (the held-coefficient comparison on the actual mind: the high region);
ORDER O15. Admission-and-adapter: C, as in the low region. Own conditions: the new members S,
need, the same certified coefficient intervals (H⁻>0), a starting total new activity at least
X_r, SF8's lower envelope T₋ increasing on [X_r,∞) and the high region inward,
X_r<|S|·T₋(X_r). Supplied step: none. Conclusion: with probability at least 1-ε, at every t in
[0,H] the reference total stays at least X_r, each member's actual activity is at least its SF6
recruitment curve T₋(X_r)+(x̄_i(0)-T₋(X_r))e^{-νt} less E, and the number of members actually at
or above need is at least the number whose curve less E reaches need. -/
@[clause "11.14" 14]
theorem result_11_14_clause_14_high (C : AdmittedLearning Ω N n T Λ J)
    (S : Finset (Fin N)) (hS : S.Nonempty) (need : ℝ) {Wl Wh Il Ih Hl Hh Xr : ℝ} (hHl : 0 < Hl)
    (coeff : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      CoefficientIntervals (C.run.reference z) S Wl Wh Il Ih Hl Hh s)
    (start : ∀ z ∈ C.run.good, Xr ≤ (C.run.reference z).total S 0)
    (inward : Xr < (S.card : ℝ) * sf8Lower C.run.data.toPhysicalNoiseData.data.transform.ψ
      C.run.data.toPhysicalNoiseData.data.activity.g S.card Wl Wh Il Ih Hh Xr)
    (mono : MonotoneOn (sf8Lower C.run.data.toPhysicalNoiseData.data.transform.ψ
      C.run.data.toPhysicalNoiseData.data.activity.g S.card Wl Wh Il Ih Hh) (Ici Xr)) :
    let d := C.run.data.toPhysicalNoiseData.data
    let Tr := sf8Lower d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hh Xr
    let curve := fun (z : Ω) (i : Fin N) (t : ℝ) ↦
      Tr + (C.run.refCoordinate z (.inr (.inl i)) 0 - Tr) * Real.exp (-d.activity.ν * t)
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      Xr ≤ (C.run.reference z).total S t ∧
      (∀ i ∈ S, curve z i t - C.run.control.error ≤ C.run.coordinate z (.inr (.inl i)) t) ∧
      (S.filter (fun i ↦ need ≤ curve z i t - C.run.control.error)).card ≤
        (S.filter (fun i ↦ need ≤ C.run.coordinate z (.inr (.inl i)) t)).card} :=
  result_11_14_clause_14_high_general C.toNoise S hS need hHl coeff start inward mono

/-! ### 11.15 -/

/-- 11.15 clause 1 (the written link, reference); ORDER O13. Admission-and-adapter: experiment
and a verified continuing reference R of the practice arm. Own conditions: the method w, cue j and
a practice time 0≤t≤H. Supplied step: none. Conclusion: with the actual gain, loss rate Ω and
forcing F of full II, W_wj(t)=e^{-∫Ω}(W_wj(0)+∫e^{∫Ω}F); practice raises the link exactly when
that weighted forcing integral exceeds W_wj(0)(e^{∫Ω}-1); and the gain integrand F-ΩW_wj(0) is
M[(1-β)c_j(e_w-S_{w,¬j}-W_wj(0)x_j)+βx_w(c_j-W_wj(0))], self-prediction and traces retained. -/
@[clause "11.15" 1]
theorem result_11_15_clause_1_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (w j : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let d := experiment.data.toPhysicalBrownianData.data
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s) (x s) a b|)
    let μ := fun s ↦ writerLoss d.β (m s) (d.presence (mindTrace (x s) j))
      (mindActivity (x s) j) (mindActivity (x s) w)
    let F := fun s ↦ writerForcing d.β (m s) (d.presence (mindTrace (x s) j))
      (d.drive (R.input s w) (R.mode s w) (mindValue (x s) w))
      (∑ l ∈ Finset.univ.erase j, mindRelation (x s) w l * mindActivity (x s) l)
      (mindActivity (x s) w)
    mindRelation (x t) w j = Real.exp (-∫ u in (0:ℝ)..t, μ u) * (mindRelation (x 0) w j +
      ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) ∧
    (mindRelation (x 0) w j < mindRelation (x t) w j ↔
      mindRelation (x 0) w j * (Real.exp (∫ u in (0:ℝ)..t, μ u) - 1) <
        ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) ∧
    (∀ s, F s - μ s * mindRelation (x 0) w j = m s * ((1 - d.β) *
      d.presence (mindTrace (x s) j) * (d.drive (R.input s w) (R.mode s w) (mindValue (x s) w) -
        ∑ l ∈ Finset.univ.erase j, mindRelation (x s) w l * mindActivity (x s) l -
          mindRelation (x 0) w j * mindActivity (x s) j) +
      d.β * mindActivity (x s) w * (d.presence (mindTrace (x s) j) - mindRelation (x 0) w j))) :=
  result_11_15_clause_1_reference_general experiment.toNoise R w j ht0 htH

/-- 11.15 clause 1 (the written link, actual mind); ORDER O13. Admission-and-adapter: C, the
practice arm's admitted application with its continuing-learning reference and corridor control.
Own conditions: the method w, cue j, times s,t in [0,H] and a reference net practice gain of the
link larger than its two endpoint errors 2E on every draw of the corridor event. Supplied step:
none. Conclusion: with probability at least 1-ε the actual link has risen from s to t. -/
@[clause "11.15" 1]
theorem result_11_15_clause_1 (C : AdmittedLearning Ω N n T Λ J) (w j : Fin N)
    {s t : ℝ} (hs : s ∈ Icc 0 (C.run.horizon : ℝ)) (ht : t ∈ Icc 0 (C.run.horizon : ℝ))
    (netGain : ∀ z ∈ C.run.good, 2 * C.run.control.error <
      C.run.refCoordinate z (.inl (w, j)) t - C.run.refCoordinate z (.inl (w, j)) s) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      C.run.coordinate z (.inl (w, j)) s < C.run.coordinate z (.inl (w, j)) t} :=
  result_11_15_clause_1_general C.toNoise w j hs ht netGain

/-- 11.15 clause 2; ORDER O13. Admission-and-adapter: experiment (gate g, rate ν). Own
conditions: the alternative's complete useful inputs J_t, J_c and rest-of-pool loads H_t, H_c in
the trained and control arms (all positive), with J_t H_c<J_c H_t after every support change.
Supplied step: none. Conclusion: the trained share is strictly below the control share, its
target no higher and strictly lower when both are positive; and with both held targets above
α>0 from a common start below α, the trained arm's first reference arrival is strictly later. -/
@[clause "11.15" 2]
theorem result_11_15_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J)
    {Jt Ht Jc Hc α x0 : ℝ} (hJt : 0 < Jt) (hHt : 0 < Ht) (hJc : 0 < Jc) (hHc : 0 < Hc)
    (comparison : Jt * Hc < Jc * Ht) :
    let g := experiment.data.toPhysicalBrownianData.data.activity.g
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let Tt := max (Jt / (Jt + Ht) - g) 0
    let Tc := max (Jc / (Jc + Hc) - g) 0
    Jt / (Jt + Ht) < Jc / (Jc + Hc) ∧ Tt ≤ Tc ∧ (0 < Tc → 0 < Tt → Tt < Tc) ∧
      (0 < α → x0 < α → α < Tt → passageTime ν Tc x0 α < passageTime ν Tt x0 α) :=
  result_11_15_clause_2_general experiment.toNoise hJt hHt hJc hHc comparison

/-- 11.15 clause 3; ORDER O15. Admission-and-adapter: the control and trained arms' admitted
experiments with their constructed runs. Own conditions: the alternative i and level a; for each
arm a deterministic target function (interval integrable; 11.11's lower or upper comparison,
which may change in time) and an event of failure at most ε on which the actual complete target
is enclosed before the first hit (control above loC(t), below 1, up to a horizon Hc, the Claim's
H-ℓ_report; trained below hiT(t), above 0, up to Ht, the Claim's H); report calibration (a control
hit by Hc fails to give a correct report, by the Claim's H, with probability at most ε_report; a
trained correct report requires a hit by Ht); and the separated
bounds F_t[hiT]+ε_t<F_c[loC]-ε_c-ε_report on the moving-target comparison hit probabilities.
Supplied step: none. Conclusion: the trained arm's correct-report probability is strictly below
the control arm's. -/
@[clause "11.15" 3]
theorem result_11_15_clause_3 (control trained : AdmittedExperiment Ω N n T Λ J)
    (i : Fin N) {Hc Ht : ℝ≥0} {a εc εt εr : ℝ} (loC hiT : ℝ → ℝ)
    (hloC : IntervalIntegrable loC volume 0 Hc) (hhiT : IntervalIntegrable hiT volume 0 Ht)
    (Ec Et : Set Ω) (hEc : MeasurableSet Ec) (hEt : MeasurableSet Et)
    (hfc : control.data.μ.real Ecᶜ ≤ εc) (hft : trained.data.μ.real Etᶜ ≤ εt)
    (enclosureC : StoppedTargetPathEnclosure control.data.toPhysicalBrownianData Hc Ec i a loC
      (fun _ ↦ 1))
    (enclosureT : StoppedTargetPathEnclosure trained.data.toPhysicalBrownianData Ht Et i a
      (fun _ ↦ 0) hiT)
    (reportC reportT : Set Ω)
    (controlReport : control.data.μ.real ({z | ∃ t ∈ Icc 0 (Hc : ℝ), a ≤
        mindActivity ((control.data.toPhysicalBrownianData.globalData z).state t) i} \ reportC) ≤
        εr)
    (trainedReport : reportT ⊆ {z | ∃ t ∈ Icc 0 (Ht : ℝ), a ≤
        mindActivity ((trained.data.toPhysicalBrownianData.globalData z).state t) i})
    (separation : trained.data.μ.real {z | scalarHit a
        (actualScalarOUPath trained.data.toPhysicalBrownianData Ht i hiT hhiT z)} + εt <
      control.data.μ.real {z | scalarHit a
        (actualScalarOUPath control.data.toPhysicalBrownianData Hc i loC hloC z)} - εc - εr) :
    trained.data.μ.real reportT < control.data.μ.real reportC :=
  result_11_15_clause_3_general control.toNoise trained.toNoise i loC hiT hloC hhiT Ec Et hEc hEt
    hfc hft enclosureC enclosureT reportC reportT controlReport trainedReport separation

/-! ### 11.16 -/

/-- 11.16 clause 1 (history integration); ORDER O15. Admission-and-adapter: experiment and a
verified continuing reference R of past experience. Own conditions: the success content, a cue j,
a training time t_p in (0,H], a measurable set of success-feedback times, and positive damping
Ω=M[(1-β)c_jx_j+βx_succ] on [0,t_p]. Supplied step: none. Conclusion, with K=∫Ω, the density
Q=Ωe^{∫_0^sΩ-K}/(1-e^{-K}), the reliability π=∫_success Q and L± the Q-averages of F/Ω over success
and failure (an average of zero weight read as zero): K>0, Q integrates to one, 0≤π≤1, and at
every π, the endpoints included, W_succ,j(t_p)=e^{-K}W_succ,j(0)+(1-e^{-K})(L₋+π(L₊-L₋)), recency,
exposure and both writers kept, since a part of zero weight carries zero forcing; in particular
reliability one, a nonnegative entering link and a positive success-feedback level L₊ make the
learned link positive (the solution cue). -/
@[clause "11.16" 1]
theorem result_11_16_clause_1 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (succ j : Fin N)
    {tp : ℝ} (htp : 0 < tp) (htpH : tp ≤ H) (success : Set ℝ) (hS : MeasurableSet success) :
    let d := experiment.data.toPhysicalBrownianData.data
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s) (x s) a b|)
    let Ω' := fun s ↦ writerLoss d.β (m s) (d.presence (mindTrace (x s) j))
      (mindActivity (x s) j) (mindActivity (x s) succ)
    let F := fun s ↦ writerForcing d.β (m s) (d.presence (mindTrace (x s) j))
      (d.drive (R.input s succ) (R.mode s succ) (mindValue (x s) succ))
      (∑ l ∈ Finset.univ.erase j, mindRelation (x s) succ l * mindActivity (x s) l)
      (mindActivity (x s) succ)
    let K := ∫ u in (0:ℝ)..tp, Ω' u
    let Q := fun s ↦ Ω' s * Real.exp ((∫ u in (0:ℝ)..s, Ω' u) - K) / (1 - Real.exp (-K))
    let π := ∫ s in (0:ℝ)..tp, success.indicator Q s
    let Lp := (∫ s in (0:ℝ)..tp, success.indicator (fun s ↦ Q s * (F s / Ω' s)) s) / π
    let Lm := (∫ s in (0:ℝ)..tp, successᶜ.indicator (fun s ↦ Q s * (F s / Ω' s)) s) / (1 - π)
    (∀ s ∈ Icc 0 tp, 0 < Ω' s) →
    0 < K ∧ (∫ s in (0:ℝ)..tp, Q s) = 1 ∧ 0 ≤ π ∧ π ≤ 1 ∧
    mindRelation (x tp) succ j =
      Real.exp (-K) * mindRelation (x 0) succ j + (1 - Real.exp (-K)) * (Lm + π * (Lp - Lm)) ∧
    (π = 1 → 0 ≤ mindRelation (x 0) succ j → 0 < Lp → 0 < mindRelation (x tp) succ j) :=
  result_11_16_clause_1_general experiment.toNoise R succ j htp htpH success hS

/-- 11.16 clause 1 (matched exposure); ORDER O13. Admission-and-adapter: none (the two cues'
links are compared through the history-integration identity above). Own conditions: matched entering
link W0 and dose K≥0, reliabilities π_a, π_i in [0,1], and each cue's success and failure
averages within ε_L of common levels L₊, L₋. Supplied step: none. Conclusion: the more reliable
cue's link exceeds the other's by at least (1-e^{-K})[(π_a-π_i)(L₊-L₋)-2ε_L], and the link rises
with reliability at rate (1-e^{-K})(L₊-L₋). -/
@[clause "11.16" 1]
theorem result_11_16_clause_1_gap {K W0 πa πi Lp Lm Lpa Lma Lpi Lmi εL : ℝ}
    (hK : 0 ≤ K) (hπa : 0 ≤ πa ∧ πa ≤ 1) (hπi : 0 ≤ πi ∧ πi ≤ 1)
    (hdev : |Lpa - Lp| ≤ εL ∧ |Lma - Lm| ≤ εL ∧ |Lpi - Lp| ≤ εL ∧ |Lmi - Lm| ≤ εL) :
    (1 - Real.exp (-K)) * ((πa - πi) * (Lp - Lm) - 2 * εL) ≤
      (Real.exp (-K) * W0 + (1 - Real.exp (-K)) * (Lma + πa * (Lpa - Lma))) -
        (Real.exp (-K) * W0 + (1 - Real.exp (-K)) * (Lmi + πi * (Lpi - Lmi))) ∧
    ∀ π, HasDerivAt (fun π ↦ Real.exp (-K) * W0 + (1 - Real.exp (-K)) * (Lm + π * (Lp - Lm)))
      ((1 - Real.exp (-K)) * (Lp - Lm)) π :=
  result_11_16_clause_1_gap_general hK hπa hπi hdev

/-- 11.16 clause 2 (held targets); ORDER O13. Admission-and-adapter: experiment (transform ψ,
gate g, rate ν). Own conditions: common cue activity x_c>0, goal input I0, remaining pool H>0 and
learned links W_ins<W_alg with I0+x_cW_ins>0 (positive branch). Supplied step: none. Conclusion:
the success target is no lower with the stronger link and strictly higher when the weaker target
is positive; and between marks at t and t+Δ two held targets from a common start differ in
activity increment by exactly (T_alg-T_ins)e^{-νt}(1-e^{-νΔ}). -/
@[clause "11.16" 2]
theorem result_11_16_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J)
    {I0 xc Hp Wa Wi : ℝ} (hx : 0 < xc) (hH : 0 < Hp) (hWi : 0 < I0 + xc * Wi) (hW : Wi < Wa) :
    let d := experiment.data.toPhysicalBrownianData.data
    let Tg := fun W : ℝ ↦ max (d.transform.ψ (I0 + xc * W) /
      (d.transform.ψ (I0 + xc * W) + Hp) - d.activity.g) 0
    (Tg Wi ≤ Tg Wa ∧ (0 < Tg Wi → Tg Wi < Tg Wa)) ∧
    ∀ Ta Ti x0 t Δ : ℝ,
      (referenceActivity d.activity.ν Ta x0 (t + Δ) - referenceActivity d.activity.ν Ta x0 t) -
        (referenceActivity d.activity.ν Ti x0 (t + Δ) - referenceActivity d.activity.ν Ti x0 t) =
      (Ta - Ti) * Real.exp (-d.activity.ν * t) * (1 - Real.exp (-d.activity.ν * Δ)) :=
  result_11_16_clause_2_general experiment.toNoise hx hH hWi hW

/-- 11.16 clause 2 (continuing references); ORDER O13. Admission-and-adapter: experiment (rate ν)
and the algebra and insight arms' verified continuing references. Own conditions: the success
content, marks at t and t+h within the horizon, a rating slope ℓ≥0, and the reference target
contrast within ε_T of Γ throughout (0,t+h]. Supplied step: none. Conclusion: with entering
difference d0, the rating increment contrast ℓ[(x_a(t+h)-x_a(t))-(x_i(t+h)-x_i(t))] is at least
ℓ(1-e^{-νh})[e^{-νt}(Γ-d0)-ε_T(2-e^{-νt})]. -/
@[clause "11.16" 2]
theorem result_11_16_clause_2_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (Ra Ri : LearningReference experiment.data.toPhysicalBrownianData.data H)
    (succ : Fin N) {t h Γ εT ℓ : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hH : t + h ≤ H) (hℓ : 0 ≤ ℓ)
    (contrast : ∀ s ∈ Ioc 0 (t + h), |(Ra.target succ s - Ri.target succ s) - Γ| ≤ εT) :
    let ν := experiment.data.toPhysicalBrownianData.data.activity.ν
    let xa := fun s ↦ Ra.path.IccExtend H.coe_nonneg s (.inr (.inl succ))
    let xi := fun s ↦ Ri.path.IccExtend H.coe_nonneg s (.inr (.inl succ))
    ℓ * ((1 - Real.exp (-ν * h)) * (Real.exp (-ν * t) * (Γ - (xa 0 - xi 0)) -
        εT * (2 - Real.exp (-ν * t)))) ≤
      ℓ * ((xa (t + h) - xa t) - (xi (t + h) - xi t)) :=
  result_11_16_clause_2_reference_general experiment.toNoise Ra Ri succ ht hh hH hℓ contrast

/-- 11.16 clause 3; ORDER O13. Admission-and-adapter: Ca, Ci, the algebra and insight arms'
admitted applications with continuing-learning references and corridor controls. Own
conditions: the success content, marks t and t+Δ in both horizons, rating reads on a scale
[R_lo,R_lo+R_max] calibrated as R0+ℓx_succ within e_cal on each corridor event, protected
reference rating increments at least r_a (algebra) and at most r_i (insight) on their corridor
events, |r_a|,|r_i|≤R_max, and correct-protocol events of probability at least π_a, π_i>0.
Supplied step: none. Conclusion: the conditional mean rating increment over the algebra protocols
exceeds the insight one by at least (r_a-r_i)-2ε_a-2ε_i-2R_max(ε_A/π_a+ε_I/π_i), ε_b=ℓE_b+e_cal and
ε_A, ε_I the corridor failures, with no independence of protocol and corridor. -/
@[clause "11.16" 3]
theorem result_11_16_clause_3 (Ca Ci : AdmittedLearning Ω N n T Λ J) (succ : Fin N)
    (rateA rateI : Ω → ℝ → ℝ) (Sa Si : Set Ω) {t Δ R0 ℓ ecal Rlo Rmax πa πi ra ri : ℝ}
    (ht : t ∈ Icc 0 (min (Ca.run.horizon : ℝ) (Ci.run.horizon : ℝ)))
    (htΔ : t + Δ ∈ Icc 0 (min (Ca.run.horizon : ℝ) (Ci.run.horizon : ℝ)))
    (hℓ : 0 ≤ ℓ) (hcal : 0 ≤ ecal)
    (hSa : MeasurableSet Sa) (hSi : MeasurableSet Si) (hπa : 0 < πa) (hπi : 0 < πi)
    (protocolA : πa ≤ Ca.run.data.μ.real Sa) (protocolI : πi ≤ Ci.run.data.μ.real Si)
    (measA : ∀ s, Measurable fun z ↦ rateA z s) (measI : ∀ s, Measurable fun z ↦ rateI z s)
    (scaleA : ∀ z s, Rlo ≤ rateA z s ∧ rateA z s ≤ Rlo + Rmax)
    (scaleI : ∀ z s, Rlo ≤ rateI z s ∧ rateI z s ≤ Rlo + Rmax)
    (calibrationA : ∀ z ∈ Ca.run.good, ∀ s ∈ ({t, t + Δ} : Set ℝ),
      |rateA z s - (R0 + ℓ * Ca.run.coordinate z (.inr (.inl succ)) s)| ≤ ecal)
    (calibrationI : ∀ z ∈ Ci.run.good, ∀ s ∈ ({t, t + Δ} : Set ℝ),
      |rateI z s - (R0 + ℓ * Ci.run.coordinate z (.inr (.inl succ)) s)| ≤ ecal)
    (gapA : ∀ z ∈ Ca.run.good, ra ≤ ℓ * (Ca.run.refCoordinate z (.inr (.inl succ)) (t + Δ) -
      Ca.run.refCoordinate z (.inr (.inl succ)) t))
    (gapI : ∀ z ∈ Ci.run.good, ℓ * (Ci.run.refCoordinate z (.inr (.inl succ)) (t + Δ) -
      Ci.run.refCoordinate z (.inr (.inl succ)) t) ≤ ri)
    (hra : |ra| ≤ Rmax) (hri : |ri| ≤ Rmax) :
    let εRa := ℓ * Ca.run.control.error + ecal
    let εRi := ℓ * Ci.run.control.error + ecal
    (ra - ri) - 2 * εRa - 2 * εRi -
        2 * Rmax * (Ca.run.control.failure / πa + Ci.run.control.failure / πi) ≤
      (∫ z in Sa, (rateA z (t + Δ) - rateA z t) ∂Ca.run.data.μ) / Ca.run.data.μ.real Sa -
        (∫ z in Si, (rateI z (t + Δ) - rateI z t) ∂Ci.run.data.μ) / Ci.run.data.μ.real Si :=
  result_11_16_clause_3_general Ca.toNoise Ci.toNoise succ rateA rateI Sa Si ht htΔ hℓ hcal hSa
    hSi hπa hπi protocolA protocolI measA measI scaleA scaleI calibrationA calibrationI gapA gapI
    hra hri

end
end MindFormal




/-! ORDER L68: active responsive-search constructions, pending independent read. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology ResponsiveSearch
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 11.17 clause 1; ORDER L68. Admission-and-adapter: the completed original
Brownian ground and the printed SR15 mind, constructed and fully admitted here.
Own conditions: only the declared source delays and response law appearing below.
Supplied step: none. Gain of full-pool reach at every source-compatible delay, with exact native
returned input, continued IV/V and strict additive gain increase.
P/E/U and full source mapping: Chapters/L68.md. -/
@[clause "11.17" 1]
theorem result_11_17_clause_1_L68 (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (delay : ℝ) (hdly : delay ∈ Icc (1/4:ℝ) (1/2))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :
    let E := experiment χ hχ (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-error χ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        E.own.data.toPhysicalNoiseData.Good ω ∧
        E.supportRecord 1 false 0 ω = (0,Sum.inl 1) ∧
        E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (E.supportHistory ω).input t =
            presentation (if delay ≤ t then if draw ω then 1 else 2 else 0)) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (1/5 < (E.supportHistory ω).target 0 t ↔ draw ω = true ∧ delay ≤ t)) ∧
        (draw ω = false → ∀ t ∈ Icc (0:ℝ) 1,
          mindActivity ((E.supportHistory ω).state t) 0 ≤ 24/1000) ∧
        (draw ω = true → 22/100 < mindActivity ((E.supportHistory ω).state 1) 0) ∧
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation 0) ((E.supportHistory ω).state delay) t b|) <
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation (if draw ω then 1 else 2)) ((E.supportHistory ω).state delay) t b|) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5)
            ((E.supportHistory ω).state t)) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ 1/1000) ∧
        (∀ k r, ((E.supportHistory ω).native 1 false).release k = r →
          r ∈ Icc (0:ℝ) 1 → E.supportRecord 1 false k ω = (r,Sum.inl 1)) ∧
        (∀ k r, ((E.supportHistory ω).native 1 true).release k = r →
          r ∈ Icc (0:ℝ) 1 →
          ∃ w, (((E.supportHistory ω).native 1 true).search k).event = some (r,w) ∧
            0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath r) w ∧
            ∀ j, 0 ≤ (E.supportHistory ω).reads.guards true
              ((E.supportHistory ω).realPath r) j →
              (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) j ≤
                (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) w) ∧
        (delay = 1/4 → draw ω = true →
          30/100 < mindActivity ((E.supportHistory ω).state 1) 0) :=
  complete_delayed χ hχ G hG delay hdly draw hd

/-- 11.17 clause 2; ORDER L68. Admission-and-adapter: the completed original
Brownian ground and the printed SR15 mind, constructed and fully admitted here.
Own conditions: only the declared source delays and response law appearing below.
Supplied step: none. Loss of full-pool reach at one quarter, before awareness, with continued
IV/V and a strict decrease of the nonconstant gain.
P/E/U and full source mapping: Chapters/L68.md. -/
@[clause "11.17" 2]
theorem result_11_17_clause_2_L68 (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := experiment χ hχ (1/4) (4/5) G hG
      (delayedWorld χ G (1/4) true (fun _ ↦ false) measurable_const)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-error χ ≤ G.μ.real good ∧ ∀ ω ∈ good,
      E.own.data.toPhysicalNoiseData.Good ω ∧
      E.supportRecord 1 false 0 ω = (0,Sum.inl 1) ∧
      E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        (E.supportHistory ω).input t = presentation (if t < 1/4 then 1 else 2)) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        (1/5 < (E.supportHistory ω).target 0 t ↔ t < 1/4)) ∧
      ω ∉ hit E ∧
      (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
        (presentation 2) ((E.supportHistory ω).state (1/4)) t b|) <
      (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
        (presentation 1) ((E.supportHistory ω).state (1/4)) t b|) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5)
          ((E.supportHistory ω).state t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ c,
        |(E.supportHistory ω).driver t.toNNReal c| ≤ 1/1000) ∧
        (∀ k r, ((E.supportHistory ω).native 1 false).release k = r →
          r ∈ Icc (0:ℝ) 1 → E.supportRecord 1 false k ω = (r,Sum.inl 1)) ∧
        (∀ k r, ((E.supportHistory ω).native 1 true).release k = r →
          r ∈ Icc (0:ℝ) 1 →
          ∃ w, (((E.supportHistory ω).native 1 true).search k).event = some (r,w) ∧
            0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath r) w ∧
            ∀ j, 0 ≤ (E.supportHistory ω).reads.guards true
              ((E.supportHistory ω).realPath r) j →
              (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) j ≤
                (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) w) :=
  complete_loss χ hχ G hG

/-- 11.17 clause 13; ORDER L68. Admission-and-adapter: the completed original
Brownian ground and the printed SR15 mind, constructed and fully admitted here.
Own conditions: only the declared source delays and response law appearing below.
Supplied step: none. Unshrinking declared response randomness retains its nontrivial awareness
limit, for every delay in the source interval.
P/E/U and full source mapping: Chapters/L68.md. -/
@[clause "11.17" 13]
theorem result_11_17_clause_13_L68 (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (delay : ℝ) (hdly : delay ∈ Icc (1/4:ℝ) (1/2))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw)
    (hπ : G.μ.real {ω | draw ω = true} ∈ Ioo (0:ℝ) 1) :
    G.μ.real {ω | draw ω = true} ≠ 0 ∧ G.μ.real {ω | draw ω = true} ≠ 1 ∧
    Tendsto (fun χ : {χ : ℝ // 0 < χ} ↦ G.μ.real (hit
      (experiment χ χ.property (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd))))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (G.μ.real {ω | draw ω = true})) ∧
    (∀ χ (hχ : 0 < χ),
      |G.μ.real (hit (experiment χ hχ (1/4) (4/5) G hG
        (delayedWorld χ G delay false draw hd)))-G.μ.real {ω | draw ω = true}| ≤ error χ) ∧
    ∀ χ (hχ : 0 < χ),
    let E := experiment χ hχ (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-error χ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        E.own.data.toPhysicalNoiseData.Good ω ∧
        E.supportRecord 1 false 0 ω = (0,Sum.inl 1) ∧
        E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (E.supportHistory ω).input t =
            presentation (if delay ≤ t then if draw ω then 1 else 2 else 0)) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (1/5 < (E.supportHistory ω).target 0 t ↔ draw ω = true ∧ delay ≤ t)) ∧
        (draw ω = false → ∀ t ∈ Icc (0:ℝ) 1,
          mindActivity ((E.supportHistory ω).state t) 0 ≤ 24/1000) ∧
        (draw ω = true → 22/100 < mindActivity ((E.supportHistory ω).state 1) 0) ∧
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation 0) ((E.supportHistory ω).state delay) t b|) <
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation (if draw ω then 1 else 2)) ((E.supportHistory ω).state delay) t b|) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5)
            ((E.supportHistory ω).state t)) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ 1/1000) ∧
        (∀ k r, ((E.supportHistory ω).native 1 false).release k = r →
          r ∈ Icc (0:ℝ) 1 → E.supportRecord 1 false k ω = (r,Sum.inl 1)) ∧
        (∀ k r, ((E.supportHistory ω).native 1 true).release k = r →
          r ∈ Icc (0:ℝ) 1 →
          ∃ w, (((E.supportHistory ω).native 1 true).search k).event = some (r,w) ∧
            0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath r) w ∧
            ∀ j, 0 ≤ (E.supportHistory ω).reads.guards true
              ((E.supportHistory ω).realPath r) j →
              (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) j ≤
                (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) w) ∧
        (delay = 1/4 → draw ω = true →
          30/100 < mindActivity ((E.supportHistory ω).state 1) 0) :=
  active_mixture G hG delay hdly draw hd hπ

/-- 11.17 clause 15; ORDER L68. Admission-and-adapter: the completed original
Brownian ground and the printed SR15 mind, constructed and fully admitted here.
Own conditions: only the declared source delays and response law appearing below.
Supplied step: none. Paragraph 7 active mixture: complete certificate, exact native returns, all
writers and races, finite error, and nontrivial limiting awareness law.
P/E/U and full source mapping: Chapters/L68.md. -/
@[clause "11.17" 15]
theorem result_11_17_clause_15_L68 (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (delay : ℝ) (hdly : delay ∈ Icc (1/4:ℝ) (1/2))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw)
    (hπ : G.μ.real {ω | draw ω = true} ∈ Ioo (0:ℝ) 1) :
    G.μ.real {ω | draw ω = true} ≠ 0 ∧ G.μ.real {ω | draw ω = true} ≠ 1 ∧
    Tendsto (fun χ : {χ : ℝ // 0 < χ} ↦ G.μ.real (hit
      (experiment χ χ.property (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd))))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (G.μ.real {ω | draw ω = true})) ∧
    (∀ χ (hχ : 0 < χ),
      |G.μ.real (hit (experiment χ hχ (1/4) (4/5) G hG
        (delayedWorld χ G delay false draw hd)))-G.μ.real {ω | draw ω = true}| ≤ error χ) ∧
    ∀ χ (hχ : 0 < χ),
    let E := experiment χ hχ (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-error χ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        E.own.data.toPhysicalNoiseData.Good ω ∧
        E.supportRecord 1 false 0 ω = (0,Sum.inl 1) ∧
        E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (E.supportHistory ω).input t =
            presentation (if delay ≤ t then if draw ω then 1 else 2 else 0)) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (1/5 < (E.supportHistory ω).target 0 t ↔ draw ω = true ∧ delay ≤ t)) ∧
        (draw ω = false → ∀ t ∈ Icc (0:ℝ) 1,
          mindActivity ((E.supportHistory ω).state t) 0 ≤ 24/1000) ∧
        (draw ω = true → 22/100 < mindActivity ((E.supportHistory ω).state 1) 0) ∧
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation 0) ((E.supportHistory ω).state delay) t b|) <
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation (if draw ω then 1 else 2)) ((E.supportHistory ω).state delay) t b|) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5)
            ((E.supportHistory ω).state t)) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ 1/1000) ∧
        (∀ k r, ((E.supportHistory ω).native 1 false).release k = r →
          r ∈ Icc (0:ℝ) 1 → E.supportRecord 1 false k ω = (r,Sum.inl 1)) ∧
        (∀ k r, ((E.supportHistory ω).native 1 true).release k = r →
          r ∈ Icc (0:ℝ) 1 →
          ∃ w, (((E.supportHistory ω).native 1 true).search k).event = some (r,w) ∧
            0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath r) w ∧
            ∀ j, 0 ≤ (E.supportHistory ω).reads.guards true
              ((E.supportHistory ω).realPath r) j →
              (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) j ≤
                (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) w) ∧
        (delay = 1/4 → draw ω = true →
          30/100 < mindActivity ((E.supportHistory ω).state 1) 0) :=
  active_mixture G hG delay hdly draw hd hπ

/-- 11.17 clause 16; ORDER L68. Admission-and-adapter: the completed original
Brownian ground and the printed SR15 mind, constructed and fully admitted here.
Own conditions: only the declared source delays and response law appearing below.
Supplied step: none. The source useful and competing streams share complete present state and
all past input, yet have opposite actual awareness verdicts on a common positive-mass event.
P/E/U and full source mapping: Chapters/L68.md. -/
@[clause "11.17" 16]
theorem result_11_17_clause_16_L68 (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := fun b : Bool ↦ experiment (1/10000) (by norm_num) (1/4) (4/5) G hG
      (delayedWorld (1/10000) G (1/4) false (fun _ ↦ b) measurable_const)
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < G.μ.real good ∧ ∀ ω ∈ good,
      ((E true).supportHistory ω).state 0 = ((E false).supportHistory ω).state 0 ∧
      (∀ t ≤ (0:ℝ), ((E true).supportHistory ω).input t =
        ((E false).supportHistory ω).input t) ∧
      ω ∈ hit (E true) ∧ ω ∉ hit (E false) :=
  reach_not_identified G hG

/-- 11.17 clause 17; ORDER L68. Admission-and-adapter: the completed original
Brownian ground and the printed SR15 mind, constructed and fully admitted here.
Own conditions: only the declared source delays and response law appearing below.
Supplied step: none. Every two distinct source delays have identical prior data and different
exact positive-reserve return sets on a common positive-mass event.
P/E/U and full source mapping: Chapters/L68.md. -/
@[clause "11.17" 17]
theorem result_11_17_clause_17_L68 (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (d e : ℝ) (hd : d ∈ Icc (1/4:ℝ) (1/2)) (he : e ∈ Icc (1/4:ℝ) (1/2)) (hde : d ≠ e) :
    let E := fun t : ℝ ↦ experiment (1/10000) (by norm_num) (1/4) (4/5) G hG
      (delayedWorld (1/10000) G t false (fun _ ↦ true) measurable_const)
    ∃ good : Set Ω, MeasurableSet good ∧ 0 < G.μ.real good ∧ ∀ ω ∈ good,
      ((E d).supportHistory ω).state 0 = ((E e).supportHistory ω).state 0 ∧
      (∀ t ≤ (0:ℝ), ((E d).supportHistory ω).input t = ((E e).supportHistory ω).input t) ∧
      {t ∈ Icc (0:ℝ) 1 | 1/5 < ((E d).supportHistory ω).target 0 t} = Icc d 1 ∧
      {t ∈ Icc (0:ℝ) 1 | 1/5 < ((E e).supportHistory ω).target 0 t} = Icc e 1 ∧
      Icc d (1:ℝ) ≠ Icc e 1 :=
  return_not_identified G hG d e hd he hde

/-- 11.17 clause 18; ORDER L68. Admission-and-adapter: the completed original
Brownian ground and the printed SR15 mind, constructed and fully admitted here.
Own conditions: only the declared source delays and response law appearing below.
Supplied step: none. The specified useful and competing additive returns strictly increase the
moving gain, with the full native certificate and both value rates.
P/E/U and full source mapping: Chapters/L68.md. -/
@[clause "11.17" 18]
theorem result_11_17_clause_18_L68 (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (delay : ℝ) (hdly : delay ∈ Icc (1/4:ℝ) (1/2))
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) :
    let E := experiment χ hχ (1/4) (4/5) G hG (delayedWorld χ G delay false draw hd)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-error χ ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        E.own.data.toPhysicalNoiseData.Good ω ∧
        E.supportRecord 1 false 0 ω = (0,Sum.inl 1) ∧
        E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (E.supportHistory ω).input t =
            presentation (if delay ≤ t then if draw ω then 1 else 2 else 0)) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          (1/5 < (E.supportHistory ω).target 0 t ↔ draw ω = true ∧ delay ≤ t)) ∧
        (draw ω = false → ∀ t ∈ Icc (0:ℝ) 1,
          mindActivity ((E.supportHistory ω).state t) 0 ≤ 24/1000) ∧
        (draw ω = true → 22/100 < mindActivity ((E.supportHistory ω).state 1) 0) ∧
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation 0) ((E.supportHistory ω).state delay) t b|) <
        (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
          (presentation (if draw ω then 1 else 2)) ((E.supportHistory ω).state delay) t b|) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5)
            ((E.supportHistory ω).state t)) ∧
        (∀ t ∈ Icc (0:ℝ) 1, ∀ c,
          |(E.supportHistory ω).driver t.toNNReal c| ≤ 1/1000) ∧
        (∀ k r, ((E.supportHistory ω).native 1 false).release k = r →
          r ∈ Icc (0:ℝ) 1 → E.supportRecord 1 false k ω = (r,Sum.inl 1)) ∧
        (∀ k r, ((E.supportHistory ω).native 1 true).release k = r →
          r ∈ Icc (0:ℝ) 1 →
          ∃ w, (((E.supportHistory ω).native 1 true).search k).event = some (r,w) ∧
            0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath r) w ∧
            ∀ j, 0 ≤ (E.supportHistory ω).reads.guards true
              ((E.supportHistory ω).realPath r) j →
              (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) j ≤
                (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) w) ∧
        (delay = 1/4 → draw ω = true →
          30/100 < mindActivity ((E.supportHistory ω).state 1) 0) :=
  complete_delayed χ hχ G hG delay hdly draw hd

/-- 11.17 clause 19; ORDER L68. Admission-and-adapter: the completed original
Brownian ground and the printed SR15 mind, constructed and fully admitted here.
Own conditions: only the declared source delays and response law appearing below.
Supplied step: none. The useful-to-competing switch strictly decreases the moving gain at one
quarter; its offsets and native loss event are derived from the full certificate.
P/E/U and full source mapping: Chapters/L68.md. -/
@[clause "11.17" 19]
theorem result_11_17_clause_19_L68 (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    let E := experiment χ hχ (1/4) (4/5) G hG
      (delayedWorld χ G (1/4) true (fun _ ↦ false) measurable_const)
    ∃ good : Set Ω, MeasurableSet good ∧ 1-error χ ≤ G.μ.real good ∧ ∀ ω ∈ good,
      E.own.data.toPhysicalNoiseData.Good ω ∧
      E.supportRecord 1 false 0 ω = (0,Sum.inl 1) ∧
      E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        (E.supportHistory ω).input t = presentation (if t < 1/4 then 1 else 2)) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        (1/5 < (E.supportHistory ω).target 0 t ↔ t < 1/4)) ∧
      ω ∉ hit E ∧
      (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
        (presentation 2) ((E.supportHistory ω).state (1/4)) t b|) <
      (mind χ).gain (fun t b ↦ |assembledResidual (mind χ).drift
        (presentation 1) ((E.supportHistory ω).state (1/4)) t b|) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        InCorridorBox (start (4/5)).val 1 1 (9/1000) (4/5)
          ((E.supportHistory ω).state t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ c,
        |(E.supportHistory ω).driver t.toNNReal c| ≤ 1/1000) ∧
        (∀ k r, ((E.supportHistory ω).native 1 false).release k = r →
          r ∈ Icc (0:ℝ) 1 → E.supportRecord 1 false k ω = (r,Sum.inl 1)) ∧
        (∀ k r, ((E.supportHistory ω).native 1 true).release k = r →
          r ∈ Icc (0:ℝ) 1 →
          ∃ w, (((E.supportHistory ω).native 1 true).search k).event = some (r,w) ∧
            0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath r) w ∧
            ∀ j, 0 ≤ (E.supportHistory ω).reads.guards true
              ((E.supportHistory ω).realPath r) j →
              (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) j ≤
                (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath r) w) :=
  complete_loss χ hχ G hG

/-- 11.17 clause 21; ORDER L68. Admission-and-adapter: the source one-content
mind is admitted at every positive innovation scale. Own conditions: none.
Supplied step: none. Its bounded act-count response alternates one and four;
V fires natively at each release. Integrating D4 and III on late phase windows
forces any finite complete reference limit to zero, which I excludes. This is
a native zero-driver comparison of an admitted drift, not a noiseless mind.
P/E/U and full source mapping: Chapters/L68.md. -/
@[clause "11.17" 21]
theorem result_11_17_clause_21_L68 :
    (∀ χ, 0 < χ → InstanceAdmission (Settling.mind χ (-3/100))) ∧
    (∀ (H : ℝ) (k : ℕ), (k:ℝ)/5 ≤ H →
      ((Settling.referenceData.native H false).search k).event = some ((k:ℝ)/5,0)) ∧
    (∀ (k : ℕ) (t : ℝ), (k:ℝ)/5 < t → t ≤ ((k+1:ℕ):ℝ)/5 →
      Settling.referenceData.input t 0 = if Even (k+1) then 1 else 4) ∧
    ¬ ∃ s : MindState (Fin 1) 2 Unit Unit,
      Tendsto Settling.referenceData.state atTop (𝓝 s) := by
  exact ⟨fun _ hχ ↦ Settling.admission hχ (-3/100),
    fun H k hk ↦ (Settling.acts H k hk).2,Settling.input_phase,Settling.no_settled_limit⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ResponsiveSearch
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 11.17, ORDER L68, entry-only preliminary result. The deterministic
timestamp world is admitted, its actual initial focus is native, and that
focus persists until the first attention pause. Input before the fixed reply
is the cue-only presentation. The full pre-action coefficient has the required
local C² regularity, and both entry slopes exceed .15. P: the completed ground,
positive noise scale and threshold; no supplied step. This does not establish
the actual Gaussian first variation or the action-time/awareness limit and
does not tag clauses 14 or 23. See Chapters/L68.md for their exact open goal. -/
@[clause "11.17"]
theorem result_11_17_pre_crossing_L68 (χ : ℝ) (hχ : 0 < χ) (a : ℚ)
    (G : EquationGround Ω ResponsiveSearch.Coord) (hG : CompletedEquationGround G)
    (tstar : ℝ) :
    let E := experiment χ hχ a (3/10) G hG (discontinuousWorld χ a G tstar)
    InstanceAdmission (mind χ a) ∧
    ContDiffAt ℝ 2 preDrift (start (3/10)).val ∧
    (let F := assembledDrift (mind χ a).drift
      (presentation 0) ![0,1,0] (start (3/10)).val;
      15/100 < F (.inr (.inl 1)) ∧
      15/100 < F (.inr (.inl 1))+
        (F (.inr (.inr (.inl (1,0,()))))-F (.inr (.inr (.inl (1,1,())))))/100) ∧
    ∀ ω, E.supportRecord 1 true 0 ω = (0,Sum.inl 1) ∧
      (∀ t ∈ Ico (0:ℝ) (1/5), (E.supportHistory ω).pulse t = ![0,1,0]) ∧
      (E.own.data.toPhysicalNoiseData.Good ω →
        ∀ t ∈ Ico (0:ℝ) (1/4), (E.supportHistory ω).input t = presentation 0) := by
  refine ⟨admission hχ a,preDrift_smooth,discontinuous_entry_slope χ a,?_⟩
  intro ω
  exact ⟨discontinuous_first_focus χ hχ a G hG tstar ω 1,
    discontinuous_pulse χ hχ a G hG tstar ω,
    fun hω ↦ discontinuous_input_before χ hχ a G hG tstar ω hω⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open Set
open scoped NNReal

/-- 11.17 SR8, L70b: the complete target ceiling is over native zero-driver
continuations, each recomputing returns from its own V history and focus from
its own IV history. Its signed-reserve test is equivalent to target reach.
A ceiling at or below alpha forecloses awareness from a strictly lower entry,
with the explicit positive finite-horizon convolution gap. The family and
deadline are arbitrary (indexing additionally by deadlines gives the
all-future version). A branch above the ceiling test asserts accessibility;
it supplies no probability of selecting that branch. P: physical primitive
data/family and read. E: zero comparison driver and positive read bar.
There is no supplied state, record, input or outcome. See Chapters/L70b.md. -/
@[clause "11.17" 9]
theorem result_11_17_clause_9_L70b {N n : ℕ} {T Λ Γ : Type*}
    [Fintype T] [Fintype Λ]
    (G : Γ → PhysicalGlobalData N n T Λ) (zero : ∀ γ, (G γ).driver=0)
    (H : Γ → ℝ≥0) (i : Fin N) (α : ℝ) (hα : 0 < α) :
    type_of% (ResponsiveConsequences.native_foreclosure G zero H i α hα) :=
  ResponsiveConsequences.native_foreclosure G zero H i α hα

end
end MindFormal

namespace MindFormal
noncomputable section

/-- 11.17 SR6, L70b: held useful input and an exponentially fading complete
competing pool give the logarithmic infimum of strict target return. The
signed test includes no return for nonpositive allowance, zero excess,
immediate return and the strict endpoint. P: the complete learning reference,
read and constants. E: its useful/pool profiles, positive useful input,
limiting pool and fading rate, nonnegative excess and positive need.
No individual writer is frozen by implication. See Chapters/L70b.md. -/
@[clause "11.17" 7]
theorem result_11_17_clause_7_L70b :
    type_of% (@ResponsiveConsequences.fading_return) :=
  @ResponsiveConsequences.fading_return

/-- 11.17 SR7, L70b: the two complete target holds give the actual reference
activity at the response, absence of earlier awareness, the first awareness
clock, the finite pulse test and the positive response-delay derivative.
The activity remains continuous at the target jump. P: the complete reference,
read, target levels, bar and response time. E: response inside the horizon,
entry strictly below the bar, pre-level at most the bar, post-level above it,
and the named before/after complete target holds. See Chapters/L70b.md. -/
@[clause "11.17" 8]
theorem result_11_17_clause_8_L70b :
    type_of% (@ResponsiveConsequences.awareness_clock) :=
  @ResponsiveConsequences.awareness_clock

end
end MindFormal

namespace MindFormal
noncomputable section

/-- 11.17 SR4, L70b: on the complete reference's piecewise AC returned
inputs and native modes, integrate signed reserves and, on positive useful
branches, log reserves. Entering jumps and actual final event values are
included separately. Reach for any family of currently available reads is
exactly positivity of at least one full reserve at that time, hence at every
time when continued reach is requested. P: admitted experiment, complete
reference, finite partition and read need. E: ordered partition inside its
horizon, AC nonnegative input pieces and their actual mode/input agreement;
logarithms additionally require a share threshold below one and positive
useful input on the closed pieces. See Chapters/L70b.md. -/
@[clause "11.17" 5]
theorem result_11_17_clause_5_L70b :
    type_of% (@ResponsiveConsequences.accumulated_reference) :=
  @ResponsiveConsequences.accumulated_reference

/-- 11.17 SR5, L70b: complete constant proportional-rate holds are integrated
to affine profiles and their actual endpoint-jump recurrence. Available
reads give finite maxima/minima of segment roots, including zero slopes,
empty loss/return sets and the actual final post-event value. The candidate
set equivalences and least loss/strict-return infimum are proved. P: finite
segments, reads, full reserve functions and deadline. E: AC complete rates,
segment coverage, native availability and piece agreement. No first time or
affine trajectory is supplied. See Chapters/L70b.md. -/
@[clause "11.17" 6]
theorem result_11_17_clause_6_L70b :
    type_of% (@ResponsiveConsequences.clocks_from_rates) :=
  @ResponsiveConsequences.clocks_from_rates

/-- 11.17 SR14, L70b: a physical constant state is the native zero-driver
continuation exactly when it is the initial state and every complete drift
vanishes almost everywhere along the compatible native input/mode pair.
The equivalent writer equations retain each value element/rate, positive
gain, the full relation bracket and actual response zero sets. P: admitted
mind, physical continuation with that drift, horizon and physical proposed
state. E: zero comparison driver. An indifferent-world hold is a separate
condition; this theorem asserts no invariant noisy distribution.
See Chapters/L70b.md. -/
@[clause "11.17" 20]
theorem result_11_17_clause_20_L70b :
    type_of% (@ResponsiveConsequences.native_constant_iff_balance) :=
  @ResponsiveConsequences.native_constant_iff_balance

end
end MindFormal

namespace MindFormal
noncomputable section

/-- 11.17 SR2, L70b: full classical interior and AC/a.e. raw, transformed,
pool and reserve rates. Returned-input rates, the whole value vector, D4 and
both II writers remain. Primitive regularity derives forcing continuity;
clipping and zero-useful-input limits are retained. No universal derivative
is asserted. P/E/U and source holds: Chapters/L70b.md. -/
@[clause "11.17" 3]
theorem result_11_17_clause_3_L70b :
    (type_of% @ResponsiveConsequences.continuous_rates) ∧
    (type_of% @ResponsiveConsequences.classical_rates) :=
  ⟨@ResponsiveConsequences.continuous_rates,@ResponsiveConsequences.classical_rates⟩

/-- 11.17 SR3, L70b: actual native-boundary limits at the same continuous
physical state, strict-past returned value and right branch, both clipped
shares and logarithms only on positive useful branches. P: admitted mind and
native data with that drift; E: one-sided returned-input limits and held
focus branches. P/E/U: Chapters/L70b.md. -/
@[clause "11.17" 4]
theorem result_11_17_clause_4_L70b :
    type_of% @ResponsiveConsequences.native_boundary :=
  @ResponsiveConsequences.native_boundary

/-- 11.17 SR9–SR13, L70b: original attainable-mode own-loading enclosure,
finite passage bills and full-state native comparison. Numerical causal
prefix tests derive both completed histories, returned-input/mode charges,
labels, time/release/expiry shifts and the finite refractory event budget.
No desired error, one-step recursion, winner or final discrepancy is a
premise. Complete P/E/U and source spans: Chapters/L70b.md. -/
@[clause "11.17" 10]
theorem result_11_17_clause_10_L70b :
    (type_of% @ResponsiveConsequences.attainable_passage) ∧
    (type_of% @ResponsiveConsequences.native_completed) ∧
    (type_of% @ResponsiveConsequences.responsive_event) :=
  ⟨@ResponsiveConsequences.attainable_passage,@ResponsiveConsequences.native_completed,
    @ResponsiveConsequences.responsive_event⟩

/-- 11.17 SR12–SR13, L70b: all innovations scale by chi with other mind
primitives, ground, world and start fixed. The numerical native certificate
derives the error used with clearance (alpha-x0) exp(-nu H), giving hit/miss
limits zero/one. Stream and entering costs must tend to zero. The complete
statement also retains the separate sustained-target half; an already-close
family is not a premise. P/E/U: Chapters/L70b.md. -/
@[clause "11.17" 11]
theorem result_11_17_clause_11_L70b :
    type_of% @ResponsiveConsequences.native_sharpening :=
  @ResponsiveConsequences.native_sharpening

/-- 11.17 SR9/SR12–SR13, L70b: the same derived certificate with a natively
attained complete target sustained through the explicit logarithmic deadline,
inside the fixed horizon, and clearance dx gives hit probability tending to
one. Stream and entering costs tend to zero. No future branch, unprotected
race or exchanged infinite-time limit is assumed. The complete statement also
retains the compatible ceiling half. P/E/U: Chapters/L70b.md. -/
@[clause "11.17" 12]
theorem result_11_17_clause_12_L70b :
    type_of% @ResponsiveConsequences.native_sharpening :=
  @ResponsiveConsequences.native_sharpening

end
end MindFormal
