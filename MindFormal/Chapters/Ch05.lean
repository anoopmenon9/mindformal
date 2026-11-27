import MindFormal.Chapters.Ch05.Proofs
import MindFormal.Run.ReferenceConvolution
import MindFormal.Run.WritingVariation
import MindTag
import MindFormal.Run.ChapterBundles
import MindFormal.Chapters.Ch04.Reports
import MindFormal.Chapters.Ch05.ConsistentReports
import MindFormal.Chapters.Ch05.LearnedHolding
import MindFormal.Chapters.Ch05.ReadIdentifications
import MindFormal.Equations.Consistency
import MindFormal.Chapters.Ch05.ReportLaws
import MindFormal.Run.StateAdapter
import MindFormal.Run.StateOwn
import MindFormal.Example.Coholding.SourceRealization
import MindFormal.Example.Coholding.SourceDifferential
import MindFormal.Chapters.Ch05.RetellingClauses
import MindFormal.Chapters.Ch05.ValueRetention.Allocation
import MindFormal.Example.Coholding.CH1.CurrentPool
import MindFormal.Example.Coholding.CH1.RowBalance
import MindFormal.Example.Coholding.CH1.SignedGain
import MindFormal.Example.Coholding.CH1.MovingCutoff
import MindFormal.Example.Coholding.CH1.AdmittedClocks
import MindFormal.Example.Coholding.CH1.Family
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeDetailClauses
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueExposure
import MindFormal.Example.Coholding.CH1.TransferLaws
import MindFormal.Example.Coholding.CH1.DeliveryOrder
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeValueClauses
import MindFormal.Example.Coholding.CH1.AttentionOrder
import MindFormal.Example.Coholding.CH1.CutoffTimes
import MindFormal.Example.Coholding.CH1.NoiseOutcomes
import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeRecollectionClauses
import MindFormal.Chapters.Ch05.RetellingSeparation.FirstClauses
import MindFormal.Chapters.Ch05.RetellingSeparation.SeparationClause
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 5's statements: every theorem tagged for a chapter 5 entry, with its reading (its docstring)
and its tag. A theorem about noise applies its general form (`…_general`, for any case of noise
meeting the interface) at constant noise, and the `…_state` theorems at the experiment on the mind's
own noise (`StateExperiment`). The general forms, and the definitions and lemmas the clause theorems
use, are in `Chapters/Ch05/Proofs` and `Chapters/Ch05/ClauseProofs`.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.10 clause 2; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted gate g is used). Own conditions: A, B are the two driven item
inputs, w the common cue weight, b>0 the associate self-gain, r the associate
count, base the floor plus fixed loads, overlaps 0<=k₁<k₂, pools P,Q with
b<P (hP) and b<Q (hQ) on the stated stable branch, w,r>=0, a positive common
associate expression at Q (hactive), the two displayed full-pool identities
(hPeq, hQeq), and both items driven above the gate at the smaller overlap
(hAdriven, hBdriven). Supplied step: none. Conclusion: each driven item's
equilibrium activity [I/P-g]_+ is strictly smaller at the larger overlap,
clipped and unclipped. Branch existence and finite-time attainment are 05.10's
other clauses. -/
@[clause "05.10" 2]
theorem result_05_10_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J)
    {A B w b r base k₁ k₂ P Q : ℝ}
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hb : 0 < b) (hk : 0 ≤ k₁) (hkk : k₁ < k₂)
    (hP : b < P) (hQ : b < Q)
    (hactive : 0 < overlapAssociate A B (experiment.data.data.activity.g) w b Q)
    (hPeq : P = base + r * w * overlapItems A B (experiment.data.data.activity.g) P +
      b * k₁ * overlapAssociate A B (experiment.data.data.activity.g) w b P)
    (hQeq : Q = base + r * w * overlapItems A B (experiment.data.data.activity.g) Q +
      b * k₂ * overlapAssociate A B (experiment.data.data.activity.g) w b Q)
    (hAdriven : 0 < A / P - experiment.data.data.activity.g)
    (hBdriven : 0 < B / P - experiment.data.data.activity.g) :
    (A / Q - experiment.data.data.activity.g < A / P - experiment.data.data.activity.g ∧
      max (A / Q - experiment.data.data.activity.g) 0 <
        max (A / P - experiment.data.data.activity.g) 0) ∧
    (B / Q - experiment.data.data.activity.g < B / P - experiment.data.data.activity.g ∧
      max (B / Q - experiment.data.data.activity.g) 0 <
        max (B / P - experiment.data.data.activity.g) 0) :=
  result_05_10_clause_2_general experiment.toNoise hw hr hb hk hkk hP hQ hactive hPeq hQeq hAdriven
    hBdriven

/-- 05.15 clause 2; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted activity rate ν is used). Own conditions: visit spacing Δ>0, an
encoding level start>=0 common to the set, a cutoff need with start<need
(hfail), a set size M and the last-initial-wait requirement of 05.15's
balanced return with zero unattended target (hwait). Supplied step: none.
Conclusion, stated without any logarithm: M=0. Every positive size already
fails the initial-wait requirement, so no positive number of objects meets
both maintenance inequalities and the exact count is zero below the cutoff. -/
@[clause "05.15" 2]
theorem result_05_15_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J)
    {Δ start need : ℝ} (hΔ : 0 < Δ) (hstart : 0 ≤ start) (hfail : start < need)
    (M : ℕ) (hwait : need ≤ initialWait (experiment.data.data.activity.ν) Δ 0 start M) :
    M = 0 :=
  result_05_15_clause_2_general experiment.toNoise hΔ hstart hfail M hwait

/-- 05.16 clause 1; ORDER O01. Admission-and-adapter: none; this is the
reference count (16.2) at the scope of the 05.16 clause-2 restatement, where the
admitted mind enters no coefficient. Own conditions: finite configuration and
piece types, the expert's retained configurations held with pieces F_c (hd:
pairwise disjoint, hsize: each covers at least one piece, hstrict: one covers
more than one), and a matched atomic player retaining atoms, each a single piece
via an injective piece map (hinj), with the same number of maintained contents
(hmatch). Supplied step: none. Conclusion: the expert's reference count of
correctly reconstructed pieces strictly exceeds the atomic player's. Native
placement acts and their error are clause 6. -/
@[clause "05.16" 1]
theorem result_05_16_clause_1 {I A P : Type*} [DecidableEq P]
    (held : Finset I) (pieces : I → Finset P)
    (hd : Set.PairwiseDisjoint (↑held) pieces)
    (hsize : ∀ i ∈ held, 1 ≤ (pieces i).card)
    (hstrict : ∃ i ∈ held, 1 < (pieces i).card)
    (atoms : Finset A) (atomPiece : A → P) (hinj : Set.InjOn atomPiece ↑atoms)
    (hmatch : atoms.card = held.card) :
    (atoms.biUnion (fun a ↦ {atomPiece a})).card < (held.biUnion pieces).card := by
  have ha : (atoms.biUnion (fun a ↦ ({atomPiece a} : Finset P))) = atoms.image atomPiece := by
    ext x
    simp [eq_comm]
  rw [ha, Finset.card_image_of_injOn hinj, hmatch]
  exact configuration_compression held pieces hd hsize hstrict

/-- 05.16 clause 3; ORDER O01. Admission-and-adapter: none (reference count
(16.2), scope of the clause-2 restatement). Own conditions: retained
configurations held with correct piece-location sets F_c, all inside the
finite set of displayed pieces (hsub). Supplied step: none. Conclusion: with
arbitrary overlap the reference count is the size of the union, which is at
most both the sum of the configuration sizes and the number of displayed pieces;
with pairwise disjoint sets it equals the sum (the clause-2 case). -/
@[clause "05.16" 3]
theorem result_05_16_clause_3 {I P : Type*} [DecidableEq P]
    (held : Finset I) (pieces : I → Finset P) (displayed : Finset P)
    (hsub : ∀ i ∈ held, pieces i ⊆ displayed) :
    (held.biUnion pieces).card ≤ ∑ i ∈ held, (pieces i).card ∧
    (held.biUnion pieces).card ≤ displayed.card ∧
    (Set.PairwiseDisjoint (↑held) pieces →
      (held.biUnion pieces).card = ∑ i ∈ held, (pieces i).card) := by
  refine ⟨Finset.card_biUnion_le, Finset.card_le_card ?_, fun hd ↦ Finset.card_biUnion hd⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  exact hsub i hi hxi

/-- 05.16 clause 4; ORDER O01. Admission-and-adapter: none (reference count
(16.2), scope of the clause-2 restatement). Own conditions: a finite set of
retained single-piece records atoms, each recording one displayed piece through
atomPiece, injective on the retained records (hinj: distinct records name
distinct pieces). Supplied step: none. Conclusion: the reference count of
correctly reconstructed pieces equals the number K of retained records. -/
@[clause "05.16" 4]
theorem result_05_16_clause_4 {A P : Type*} [DecidableEq P]
    (atoms : Finset A) (atomPiece : A → P) (hinj : Set.InjOn atomPiece ↑atoms) :
    (atoms.biUnion (fun a ↦ {atomPiece a})).card = atoms.card := by
  have ha : (atoms.biUnion (fun a ↦ ({atomPiece a} : Finset P))) = atoms.image atomPiece := by
    ext x
    simp [eq_comm]
  rw [ha, Finset.card_image_of_injOn hinj]

/-- 05.16 clause 5; ORDER O01. Admission-and-adapter: none (reference count
(16.2), scope of the clause-2 restatement). Own conditions: on a randomized
board, nonrecognition leaves each player only single-piece records (masterAtoms,
noviceAtoms with piece maps injective on them, hM, hN) of displayed pieces
(hMsub, hNsub), with matched retention (hmatch). Supplied step: none.
Conclusion: both reference counts equal min(K, P) for K retained records and P
displayed pieces, so the recognition advantage is zero. -/
@[clause "05.16" 5]
theorem result_05_16_clause_5 {A B P : Type*} [DecidableEq P]
    (displayed : Finset P) (masterAtoms : Finset A) (noviceAtoms : Finset B)
    (masterPiece : A → P) (novicePiece : B → P)
    (hM : Set.InjOn masterPiece ↑masterAtoms) (hN : Set.InjOn novicePiece ↑noviceAtoms)
    (hMsub : ∀ a ∈ masterAtoms, masterPiece a ∈ displayed)
    (hNsub : ∀ a ∈ noviceAtoms, novicePiece a ∈ displayed)
    (hmatch : masterAtoms.card = noviceAtoms.card) :
    (masterAtoms.biUnion (fun a ↦ {masterPiece a})).card =
        min masterAtoms.card displayed.card ∧
    (noviceAtoms.biUnion (fun a ↦ {novicePiece a})).card =
        min masterAtoms.card displayed.card ∧
    (masterAtoms.biUnion (fun a ↦ {masterPiece a})).card =
      (noviceAtoms.biUnion (fun a ↦ {novicePiece a})).card := by
  have hm := result_05_16_clause_4 masterAtoms masterPiece hM
  have hn := result_05_16_clause_4 noviceAtoms novicePiece hN
  have hmle : masterAtoms.card ≤ displayed.card := by
    rw [← Finset.card_image_of_injOn hM]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hMsub a ha
  have hnle : noviceAtoms.card ≤ displayed.card := by
    rw [← Finset.card_image_of_injOn hN]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hNsub a ha
  refine ⟨?_, ?_, ?_⟩
  · rw [hm, min_eq_left hmle]
  · rw [hn, ← hmatch, min_eq_left hmle]
  · rw [hm, hn, hmatch]

/-- 05.18 clause 1; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(admitted gate g). Own conditions: first-set items first and added second-set
items second with residue inputs A (positive on the added set, hpos), an
added set that is nonempty (hne) and above the gate at the single-set pool
(hgate), base load base, associate count r and cue weight w with rw>=0 (hrw),
positive pools Pa and P0 (hPa, hP0) solving respectively the single-set
equation (hPa_eq) and the zero-overlap dual equation with private associates
inactive (hP0_eq), nonnegative inputs on the first set (hfirst), and learned
probe cutoffs need. Supplied step: none. Conclusion: P0>Pa; every positive
first-set item activity A_i/P-g is strictly lower with disjoint associates;
the reference probe accuracy (18.7) on the first set is no higher. -/
@[clause "05.18" 1]
theorem result_05_18_clause_1 (experiment : AdmittedExperiment Ω N n T Λ J)
    {ι : Type*} (first second : Finset ι) (A need : ι → ℝ) {base r w Pa P0 : ℝ}
    (hpos : ∀ i ∈ second, 0 < A i) (hne : second.Nonempty)
    (hgate : ∀ i ∈ second, experiment.data.data.activity.g < A i / Pa)
    (hrw : 0 ≤ r * w) (hPa : 0 < Pa) (hP0 : 0 < P0)
    (hfirst : ∀ i ∈ first, 0 ≤ A i)
    (hPa_eq : Pa = base + (∑ i ∈ first, A i) + r * w *
      overlapSum (∑ i ∈ first, A i) first.card (experiment.data.data.activity.g) Pa)
    (hP0_eq : P0 = base + ((∑ i ∈ first, A i) + ∑ i ∈ second, A i) + r * w *
      overlapSum ((∑ i ∈ first, A i) + ∑ i ∈ second, A i) (first.card + second.card)
        (experiment.data.data.activity.g) P0) :
    Pa < P0 ∧
    (∀ i ∈ first, 0 < A i → A i / P0 - experiment.data.data.activity.g <
      A i / Pa - experiment.data.data.activity.g) ∧
    probeAccuracy first A need (experiment.data.data.activity.g) P0 ≤
      probeAccuracy first A need (experiment.data.data.activity.g) Pa :=
  result_05_18_clause_1_general experiment.toNoise first second A need hpos hne hgate hrw hPa hP0
    hfirst hPa_eq hP0_eq

/-- 05.18 clause 2; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(admitted gate g). Own conditions: the encoded source items with residue inputs
A (nonnegative, hA), so V is their sum and n their number; cue weight w>=0,
associate count r>=0, self-gain b>0, overlaps 0<=k₁<k₂, pools P,Q above b
(hP, hQ), a strictly positive common-associate expression at Q (hactive) and
the two displayed full-pool identities (18.2) (hPeq, hQeq). Supplied step:
none. Conclusion: the reference pool increases strictly with overlap, and
every item with positive input has strictly lower equilibrium activity
A_i/P-g at the larger overlap. -/
@[clause "05.18" 2]
theorem result_05_18_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J)
    {ι : Type*} (items : Finset ι) (A : ι → ℝ) {w b r base k₁ k₂ P Q : ℝ}
    (hA : ∀ i ∈ items, 0 ≤ A i) (hw : 0 ≤ w) (hr : 0 ≤ r) (hb : 0 < b) (hk : 0 ≤ k₁)
    (hkk : k₁ < k₂) (hP : b < P) (hQ : b < Q)
    (hactive : 0 < overlapShared (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) w b Q)
    (hPeq : P = base + (∑ i ∈ items, A i) + r * w * overlapSum (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) P + b * k₁ * overlapShared (∑ i ∈ items, A i)
        items.card (experiment.data.data.activity.g) w b P)
    (hQeq : Q = base + (∑ i ∈ items, A i) + r * w * overlapSum (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) Q + b * k₂ * overlapShared (∑ i ∈ items, A i)
        items.card (experiment.data.data.activity.g) w b Q) :
    P < Q ∧ ∀ i ∈ items, 0 < A i → A i / Q - experiment.data.data.activity.g <
      A i / P - experiment.data.data.activity.g :=
  result_05_18_clause_2_general experiment.toNoise items A hA hw hr hb hk hkk hP hQ hactive hPeq
    hQeq

/-- 05.18 clause 3; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(admitted gate g). Own conditions: exactly those of clause 2 (items, inputs A
with hA, w, r, b, overlaps k₁<k₂, pools with hP, hQ, hactive, hPeq, hQeq), a
tested subset with learned cutoffs need, and balanced uniform probes read
through (18.7). Supplied step: none. Conclusion: the reference probe-accuracy
formula at the larger overlap is no greater than at the smaller overlap. -/
@[clause "05.18" 3]
theorem result_05_18_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J)
    {ι : Type*} (items tested : Finset ι) (A need : ι → ℝ) {w b r base k₁ k₂ P Q : ℝ}
    (hA : ∀ i ∈ items, 0 ≤ A i) (htested : tested ⊆ items) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hb : 0 < b) (hk : 0 ≤ k₁) (hkk : k₁ < k₂) (hP : b < P) (hQ : b < Q)
    (hactive : 0 < overlapShared (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) w b Q)
    (hPeq : P = base + (∑ i ∈ items, A i) + r * w * overlapSum (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) P + b * k₁ * overlapShared (∑ i ∈ items, A i)
        items.card (experiment.data.data.activity.g) w b P)
    (hQeq : Q = base + (∑ i ∈ items, A i) + r * w * overlapSum (∑ i ∈ items, A i) items.card
      (experiment.data.data.activity.g) Q + b * k₂ * overlapShared (∑ i ∈ items, A i)
        items.card (experiment.data.data.activity.g) w b Q) :
    probeAccuracy tested A need (experiment.data.data.activity.g) Q ≤
      probeAccuracy tested A need (experiment.data.data.activity.g) P :=
  result_05_18_clause_3_general experiment.toNoise items tested A need hA htested hw hr hb hk hkk hP
    hQ hactive hPeq hQeq

/-- 05.25 clause 3; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(admitted binding weight β). Own conditions: the noise-free constant-coefficient
writing comparison with fixed presences p and activities X over a finite content
type C, receiver activity X_a (receiver), fixed drive E (input), constant gain
m>0 (hm), full-row damping d=βX_a+(1-β)S_*>0 (hd), the cue sender b and a fixed
complete cutoff c>0 (hc). Supplied step: none. Conclusion: the zero-start row
p_j(F/d)(1-exp(-mdt)) solves the complete Equation II comparison derivative in
every coordinate; its b-entry starts at 0; if its limit l∞=p_bF/d exceeds c it
equals c at t_c=(md)⁻¹log(l∞/(l∞-c)), is below c before and above c after;
otherwise it stays below c at every nonnegative time. -/
@[clause "05.25" 3]
theorem result_05_25_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J)
    {C : Type*} [Fintype C] (presence activity : C → ℝ) (receiver input m c : ℝ) (b : C)
    (hm : 0 < m)
    (hd : 0 < experiment.data.data.β * receiver +
      (1 - experiment.data.data.β) * ∑ j, presence j * activity j)
    (hc : 0 < c) :
    let β := experiment.data.data.β
    let forcing := (1 - β) * input + β * receiver
    let decay := β * receiver + (1 - β) * ∑ j, presence j * activity j
    let row := fun t j ↦ presence j * referenceActivity (m * decay) (forcing / decay) 0 t
    let limit := presence b * forcing / decay
    (∀ i t, HasDerivAt (fun s ↦ row s i)
      (m * writerFactor β (presence i) receiver (input - ∑ j, row t j * activity j)
        (row t i)) t) ∧
    row 0 b = 0 ∧
    (c < limit → (row ((1 / (m * decay)) * Real.log (limit / (limit - c))) b = c ∧
      (∀ t, 0 ≤ t → t < (1 / (m * decay)) * Real.log (limit / (limit - c)) → row t b < c) ∧
      (∀ t, (1 / (m * decay)) * Real.log (limit / (limit - c)) < t → c < row t b))) ∧
    (limit ≤ c → ∀ t, 0 ≤ t → row t b < c) :=
  result_05_25_clause_3_general experiment.toNoise presence activity receiver input m c b hm hd hc

/-- 05.14 clause 2; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(admitted activity rate ν in the fading reference). Own conditions: R≥1 rows
of r≥1 positions (hR, hr); a protected set S of positions with k=|S|; the
practiced row policy selecting the cued row's positions in order σ at times
d+l+jΔ after a cue at delay d, with spacing Δ>0 (hΔ); unselected reference
activity x0·exp(-ν t) from x0>0 with report cutoff a>0 (hx0, ha); matched
guessing accuracy c0 on unavailable positions. Supplied step: none.
Conclusion: (i) J(d), the number of selections whose fading activity is still
at least a, equals min(r, max(0, 1+⌊(L-d-l)/Δ⌋)) with L=ν⁻¹log(x0/a); (ii)
averaging over a uniformly random cued row and an exchangeable (uniform over
all permutations) selection order, the row-extrapolated reference score is
Nc0+(1-c0)[k+(N-k)J/r] with N=Rr, while whole report, which accesses just the
protected positions, scores Nc0+(1-c0)k. -/
@[clause "05.14" 2]
theorem result_05_14_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J)
    {R r : ℕ} (hR : 0 < R) (hr : 0 < r) (S : Finset (Fin R × Fin r))
    {x0 a d ℓ Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ) :
    ((timelySelections r x0 a (experiment.data.data.activity.ν) d ℓ Δ : ℕ) : ℤ) =
      min (r : ℤ) (max 0 (1 + ⌊(Real.log (x0 / a) / experiment.data.data.activity.ν - d - ℓ) /
        Δ⌋)) ∧
    (∑ ρ : Fin R, ∑ σ : Equiv.Perm (Fin r), rowReferenceScore S
        (timelySelections r x0 a (experiment.data.data.activity.ν) d ℓ Δ) c0 ρ σ) /
      ((R : ℝ) * r.factorial) =
      ((R : ℝ) * r) * c0 + (1 - c0) * (S.card + ((R : ℝ) * r - S.card) *
        (timelySelections r x0 a (experiment.data.data.activity.ν) d ℓ Δ : ℝ) / r) ∧
    (S.card : ℝ) + c0 * ((R : ℝ) * r - S.card) = ((R : ℝ) * r) * c0 + (1 - c0) * S.card :=
  result_05_14_clause_2_general experiment.toNoise hR hr S hx0 ha hΔ

/-- 05.14 clause 1; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(admitted activity rate ν). Own conditions: R rows of r≥1 positions (hr),
k<N=Rr protected positions (hk), matched guessing accuracy c0<1 (hc0), fading
start x0>0 and cutoff a>0 (hx0, ha), row latency l and spacing Δ>0 (hΔ).
Supplied step: none. The advantage is clause 2's row-extrapolated reference
score minus the whole-report score at cue delay d. Conclusion: the advantage
never increases with delay; an early cue (d+l+(r-1)Δ<=L, L=ν⁻¹log(x0/a))
selects all r positions in time and gives the strict advantage (1-c0)(N-k)>0;
a cue later than L-l leaves no timely selection and zero advantage. -/
@[clause "05.14" 1]
theorem result_05_14_clause_1 (experiment : AdmittedExperiment Ω N n T Λ J)
    {R r k : ℕ} (hr : 0 < r) (hk : k < R * r) {x0 a ℓ Δ c0 : ℝ}
    (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ) (hc0 : c0 < 1) :
    let ν := experiment.data.data.activity.ν
    let L := Real.log (x0 / a) / ν
    let advantage := fun d : ℝ ↦ (((R : ℝ) * r) * c0 + (1 - c0) * ((k : ℝ) +
      ((R : ℝ) * r - k) * (timelySelections r x0 a ν d ℓ Δ : ℝ) / r)) -
        (((R : ℝ) * r) * c0 + (1 - c0) * k)
    (∀ d d', d ≤ d' → advantage d' ≤ advantage d) ∧
    (∀ d, d + ℓ + ((r : ℝ) - 1) * Δ ≤ L → timelySelections r x0 a ν d ℓ Δ = r ∧
      advantage d = (1 - c0) * ((R : ℝ) * r - k) ∧ 0 < advantage d) ∧
    (∀ d, L < d + ℓ → timelySelections r x0 a ν d ℓ Δ = 0 ∧ advantage d = 0) :=
  result_05_14_clause_1_general experiment.toNoise hr hk hx0 ha hΔ hc0

/-- 05.21 clause 1; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted instance supplies gain M, presence c, binding β and the complete
assembled drift of the constructed run). Own conditions: none beyond the
displayed quantifiers. Supplied step: none. Conclusion: (i) every Equation II
drift is M(|δ|) times the complete bracket F=(1-β)c(r_j)E_i+βx_i(c(r_j)-W_ij);
(ii) componentwise larger nonnegative surprise magnitudes give a gain at least
as large, and every gain is positive; (iii) a strictly larger gain keeps the
sign of every F, multiplies its change by (m_H-m_L)F and is strictly larger in
magnitude exactly where F≠0, including weakening; (iv) present contents with
c(r_j)>0, x_i>0, W_ij>c(r_j) and E_i<=0 have strictly negative drift; (v) for
any two distinct senders, physical states exist where either one's link has the
larger drift, so no ordering by content label holds. -/
@[clause "05.21" 1]
theorem result_05_21_clause_1 (experiment : AdmittedExperiment Ω N n T Λ J) :
    let d := experiment.data.toPhysicalBrownianData.data
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N),
      assembledDrift d u q s (.inl (i, j)) =
        d.gain (fun a b ↦ |assembledResidual d u s a b|) *
          writerFactor d.β (d.presence (mindTrace s j)) (mindActivity s i)
            (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)
            (mindRelation s i j)) ∧
    (∀ δL δH : T → Fin n → ℝ, 0 ≤ δL → δL ≤ δH → 0 < d.gain δL ∧ d.gain δL ≤ d.gain δH) ∧
    (∀ mL mH F : ℝ, 0 < mL → mL < mH →
      ((0 < mH * F ↔ 0 < F) ∧ (mH * F < 0 ↔ F < 0) ∧ (0 < mL * F ↔ 0 < F) ∧
        (mL * F < 0 ↔ F < 0)) ∧
      mH * F - mL * F = (mH - mL) * F ∧ (F ≠ 0 ↔ |mL * F| < |mH * F|)) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N),
      0 < d.presence (mindTrace s j) → 0 < mindActivity s i →
      d.presence (mindTrace s j) < mindRelation s i j →
      d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l ≤ 0 →
      assembledDrift d u q s (.inl (i, j)) < 0) ∧
    (∀ i a b : Fin N, a ≠ b → ∃ s s' : MindState (Fin N) n T Λ,
      PhysicalMindState s ∧ PhysicalMindState s' ∧
      assembledDrift d 0 0 s (.inl (i, a)) < assembledDrift d 0 0 s (.inl (i, b)) ∧
      assembledDrift d 0 0 s' (.inl (i, b)) < assembledDrift d 0 0 s' (.inl (i, a))) :=
  result_05_21_clause_1_general experiment.toNoise

/-- 05.17 clause 2; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, C (its
admitted floor σ, gate g and rate ν; its verified continuing reference at
preparation z). Own conditions: a list of length L words with onset spacing
sp, word w at serial position j (1<=j<=L, hj), encoding duration Te>=0 and
spacing sp>=0 (hTe, hsp), filled delay D>=0 and delay-independent selection
latency h>=0 (hD, hh) with the selection time (L-1)sp+Te+D+h within the horizon
(hH); negligible trial-specific starting activity (hstart); the matched
encoding pulse, reference target tw while the word is presented (hencode); and
no refresh outside it, the zero-target load condition (17.2) of the entry
(hbefore, hafter). Supplied step: none. Conclusion: the word's reference
activity at its selection is A·exp(-ν((L-j)sp+D+h)) with A=tw(1-exp(-νTe)),
so its transient contribution F_j(D) is 1 exactly when this reaches the cutoff. -/
@[clause "05.17" 2]
theorem result_05_17_clause_2 (C : AdmittedLearning Ω N n T Λ J) (z : Ω) (w : Fin N)
    {L j : ℕ} (hj : 1 ≤ j ∧ j ≤ L) {sp Te D h tw cutoff : ℝ} (hsp : 0 ≤ sp) (hTe : 0 ≤ Te)
    (hD : 0 ≤ D) (hh : 0 ≤ h) (hH : ((L : ℝ) - 1) * sp + Te + D + h ≤ C.horizon)
    (hstart : (C.reference z).start.val (.inr (.inl w)) = 0)
    (hencode : ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (C.reference z).target w s = tw)
    (hbefore : ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalBrownianData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalBrownianData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l))
    (hafter : ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te) (((L : ℝ) - 1) * sp + Te + D + h),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalBrownianData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalBrownianData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l)) :
    (C.reference z).path.IccExtend C.horizon.coe_nonneg (((L : ℝ) - 1) * sp + Te + D + h)
        (.inr (.inl w)) =
      tw * (1 - Real.exp (-C.experiment.data.data.activity.ν * Te)) *
        Real.exp (-C.experiment.data.data.activity.ν * (((L : ℝ) - j) * sp + D + h)) ∧
    ((if cutoff ≤ (C.reference z).path.IccExtend C.horizon.coe_nonneg
        (((L : ℝ) - 1) * sp + Te + D + h) (.inr (.inl w)) then (1 : ℝ) else 0) =
      if cutoff ≤ tw * (1 - Real.exp (-C.experiment.data.data.activity.ν * Te)) *
        Real.exp (-C.experiment.data.data.activity.ν * (((L : ℝ) - j) * sp + D + h))
      then 1 else 0) :=
  result_05_17_clause_2_general C.toNoise z w hj hsp hTe hD hh hH hstart hencode hbefore hafter

/-- 05.15 clause 5; ORDER O01; CONDITIONAL. Admission-and-adapter: Ω, T, Λ,
J, small and large (two admitted learning runs for the two set sizes). Own
conditions: set sizes sn and sl, matched resource parameters ν, rho, spacing,
att, encoded, need, prepared answers, one-slot plans Psmall and Plarge, and a
reference decrement exceeding the two error allowances (hdecrement). Supplied
steps: balancedMaintenanceProbeCalibration for both runs (native balanced
returns and report margins) and uniformChangedLocationLaw for both runs (the
reference accuracy 1/2+min(n,K)/(2n) with K at need plus each run's error).
Conclusion: (i) for every K the reference formula never increases with set
size and strictly decreases from n to a larger n' when 0<K<n'; (ii) the actual
small-set accuracy strictly exceeds the actual large-set accuracy. -/
@[clause "05.15" 5 if balancedMaintenanceProbeCalibration uniformChangedLocationLaw]
theorem result_05_15_clause_5 (small large : AdmittedLearning Ω N n T Λ J)
    (Psmall : ReportPlan small.run 1) (Plarge : ReportPlan large.run 1)
    (answerS answerL : Ω → Fin N) (sn sl : ℕ) (ν rho spacing att encoded need : ℝ)
    (balancedMaintenanceProbeCalibration : Psmall.Margins ∧ Plarge.Margins)
    (uniformChangedLocationLaw :
      small.run.data.μ.real {z | Psmall.label z 0 = .inl (answerS z)} =
        1/2+(min sn (zeroFloorCount ν rho spacing att encoded (need+small.run.control.error)) :
          ℝ)/(2*sn) ∧
      large.run.data.μ.real {z | Plarge.label z 0 = .inl (answerL z)} =
        1/2+(min sl (zeroFloorCount ν rho spacing att encoded (need+large.run.control.error)) :
          ℝ)/(2*sl))
    (hdecrement : small.run.control.failure + large.run.control.failure <
      (1/2+(min sn (zeroFloorCount ν rho spacing att encoded (need+small.run.control.error)) :
        ℝ)/(2*sn)) -
      (1/2+(min sl (zeroFloorCount ν rho spacing att encoded (need+large.run.control.error)) :
        ℝ)/(2*sl))) :
    (∀ K a b : ℕ, 0 < a → a ≤ b →
      1/2 + (min b K : ℝ)/(2*b) ≤ 1/2 + (min a K : ℝ)/(2*a) ∧
      (0 < K → K < b → a < b → 1/2 + (min b K : ℝ)/(2*b) < 1/2 + (min a K : ℝ)/(2*a))) ∧
    large.run.data.μ.real {z | Plarge.observed z 0 = .inl (answerL z)} <
      small.run.data.μ.real {z | Psmall.observed z 0 = .inl (answerS z)} :=
  result_05_15_clause_5_general small.toNoise large.toNoise Psmall Plarge answerS answerL sn sl ν
    rho spacing att encoded need balancedMaintenanceProbeCalibration uniformChangedLocationLaw
    hdecrement

/-- 05.16 clause 6; ORDER O01; CONDITIONAL. Admission-and-adapter: Ω, T, Λ,
J, master and novice (two admitted learning runs). Own conditions: each
player's placement plan, an injective piece-to-content code (codingM, codingN:
distinct pieces are distinct placement contents), reference union counts and
finite absolute expectations of actual and reference counts (UI hypotheses).
Supplied steps: configurationDecoderMaintenanceCalibration for both runs
(recognition, maintenance and native placement margins (16.1), (14.5)) and
decodedUnionIdentification for both runs (reference placements decode exactly
the retained union (16.2)). Conclusion: on every realization the scored count
is the number of distinct pieces placed; each actual expected count is within
p·ε of its reference expectation; and the actual expert-minus-novice expected
difference is at least the reference difference minus p(ε_M+ε_N), as in (16.3). -/
@[clause "05.16" 6 if configurationDecoderMaintenanceCalibration decodedUnionIdentification]
theorem result_05_16_clause_6 (master novice : AdmittedLearning Ω N n T Λ J) {m m' p : ℕ}
    (PM : ReportPlan master.run m) (PN : ReportPlan novice.run m')
    (pieceM pieceN : Fin p → Fin N)
    (codingM : Function.Injective pieceM) (codingN : Function.Injective pieceN)
    (unionM unionN : Ω → ℝ)
    (actualUIM : Integrable (PM.read (fun _ v ↦ placedCount pieceM v)) master.run.data.μ)
    (referenceUIM : Integrable unionM master.run.data.μ)
    (actualUIN : Integrable (PN.read (fun _ v ↦ placedCount pieceN v)) novice.run.data.μ)
    (referenceUIN : Integrable unionN novice.run.data.μ)
    (configurationDecoderMaintenanceCalibration : PM.Margins ∧ PN.Margins)
    (decodedUnionIdentification : (∀ z, placedCount pieceM (PM.label z) = unionM z) ∧
      ∀ z, placedCount pieceN (PN.label z) = unionN z) :
    (∀ z, PM.read (fun _ v ↦ placedCount pieceM v) z =
      (((Finset.univ.filter (fun q ↦ reported (PM.observed z) (pieceM q))).image pieceM).card :
        ℝ)) ∧
    |(∫ z, PM.read (fun _ v ↦ placedCount pieceM v) z ∂master.run.data.μ) -
      (∫ z, unionM z ∂master.run.data.μ)| ≤ (p : ℝ) * master.run.control.failure ∧
    (∫ z, unionM z ∂master.run.data.μ) - (∫ z, unionN z ∂novice.run.data.μ) -
        (p : ℝ) * (master.run.control.failure + novice.run.control.failure) ≤
      (∫ z, PM.read (fun _ v ↦ placedCount pieceM v) z ∂master.run.data.μ) -
        (∫ z, PN.read (fun _ v ↦ placedCount pieceN v) z ∂novice.run.data.μ) :=
  result_05_16_clause_6_general master.toNoise novice.toNoise PM PN pieceM pieceN codingM codingN
    unionM unionN actualUIM referenceUIM actualUIN referenceUIN
    configurationDecoderMaintenanceCalibration decodedUnionIdentification

/-- 05.17 clause 1; ORDER O01; CONDITIONAL. Admission-and-adapter: Ω, T, Λ,
J, early and late (admitted learning runs at a shorter and a longer filled
delay). Own conditions: word w, its durable-route events and common durable
probability b<=1 (hb1), the common rate ν>0 (hν), word target and encoding,
cutoff need, waits waitE<=waitL (hwait) differing only by the filled delay, and
plans Pe, Pl. Supplied steps: countingWordRecallCalibration for both runs
(zero-target, no-refresh durable/transient native report margins),
durableLaw for both runs (the durable route has probability b) and
durableTransientReference for both runs (the reference correct-word event is
the durable route or transient availability). Conclusion: the reference recall
b+(1-b)F never rises with delay, falls by exactly 1-b when the delay crosses
the availability cutoff, and the actual recall probabilities are each within
their ε; at a crossing with 1-b above both budgets the actual recall strictly
falls, and with no transient availability left the late recall stays within
ε of the durable baseline b. -/
@[clause "05.17" 1 if countingWordRecallCalibration durableLaw durableTransientReference]
theorem result_05_17_clause_1 (early late : AdmittedLearning Ω N n T Λ J) {m m' : ℕ}
    (Pe : ReportPlan early.run m) (Pl : ReportPlan late.run m') (w : Fin N)
    (durableE durableL : Set Ω) {b ν target encoding waitE waitL need : ℝ}
    (hb1 : b ≤ 1) (hν : 0 < ν) (hwait : waitE ≤ waitL)
    (countingWordRecallCalibration : Pe.Margins ∧ Pl.Margins)
    (durableLaw : early.run.data.μ.real durableE = b ∧ late.run.data.μ.real durableL = b)
    (durableTransientReference :
      (∀ z, reported (Pe.label z) w ↔ z ∈ durableE ∨
        need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*waitE)) ∧
      (∀ z, reported (Pl.label z) w ↔ z ∈ durableL ∨
        need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*waitL))) :
    let F := fun wait : ℝ ↦
      if need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*wait) then (1 : ℝ) else 0
    let pE := early.run.data.μ.real {z | reported (Pe.observed z) w}
    let pL := late.run.data.μ.real {z | reported (Pl.observed z) w}
    (0 ≤ target*(1-Real.exp (-ν*encoding)) → F waitL ≤ F waitE ∧
      b + (1-b) * F waitL ≤ b + (1-b) * F waitE) ∧
    (F waitE = 1 → F waitL = 0 → (b + (1-b) * F waitE) - (b + (1-b) * F waitL) = 1 - b) ∧
    |pE - (b + (1-b) * F waitE)| ≤ early.run.control.failure ∧
    |pL - (b + (1-b) * F waitL)| ≤ late.run.control.failure ∧
    (F waitE = 1 → F waitL = 0 → early.run.control.failure + late.run.control.failure < 1 - b →
      pL < pE) ∧
    (F waitL = 0 → |pL - b| ≤ late.run.control.failure) :=
  result_05_17_clause_1_general early.toNoise late.toNoise Pe Pl w durableE durableL hb1 hν hwait
    countingWordRecallCalibration durableLaw durableTransientReference

/-- 05.18 clause 5; ORDER O01; CONDITIONAL. Admission-and-adapter: Ω, T, Λ,
J, lower and higher (admitted learning runs at the smaller and larger overlap).
Own conditions: the tested set, item inputs, learned cutoffs need, the two full
pools and gates, prepared answers, one-slot probe plans, and a reference probe
loss exceeding the two error budgets (hloss). Supplied steps:
stableOverlapProbeCalibration for both runs (admissible root, settling and
native probe margins, (18.6) and (14.5)) and balancedProbeReferenceLaw for both
runs (the reference accuracy equals (18.7)). Conclusion: the actual probe
accuracy at the larger overlap is strictly lower. -/
@[clause "05.18" 5 if stableOverlapProbeCalibration balancedProbeReferenceLaw]
theorem result_05_18_clause_5 (lower higher : AdmittedLearning Ω N n T Λ J)
    (PL : ReportPlan lower.run 1) (PH : ReportPlan higher.run 1) (answerL answerH : Ω → Fin N)
    (tested : Finset (Fin N)) (input need : Fin N → ℝ) (poolL poolH gate : ℝ)
    (stableOverlapProbeCalibration : PL.Margins ∧ PH.Margins)
    (balancedProbeReferenceLaw :
      lower.run.data.μ.real {z | PL.label z 0 = .inl (answerL z)} =
        1/2+((tested.filter (fun i ↦ need i ≤ input i/poolL-gate)).card : ℝ)/(2*tested.card) ∧
      higher.run.data.μ.real {z | PH.label z 0 = .inl (answerH z)} =
        1/2+((tested.filter (fun i ↦ need i ≤ input i/poolH-gate)).card : ℝ)/(2*tested.card))
    (hloss : lower.run.control.failure + higher.run.control.failure <
      (1/2+((tested.filter (fun i ↦ need i ≤ input i/poolL-gate)).card : ℝ)/(2*tested.card)) -
      (1/2+((tested.filter (fun i ↦ need i ≤ input i/poolH-gate)).card : ℝ)/(2*tested.card))) :
    higher.run.data.μ.real {z | PH.observed z 0 = .inl (answerH z)} <
      lower.run.data.μ.real {z | PL.observed z 0 = .inl (answerL z)} :=
  result_05_18_clause_5_general lower.toNoise higher.toNoise PL PH answerL answerH tested input need
    poolL poolH gate stableOverlapProbeCalibration balancedProbeReferenceLaw hloss

/-- 05.23 clause 1; ORDER O01; CONDITIONAL. Admission-and-adapter: Ω, T, Λ,
J, early and late (admitted learning runs for two independently assigned
follow-up delays). Own conditions: d details with a count bound BC>=d (hBC),
common cue-link advantage w0>=0 (hw0) and effective rewriting rate γ>=0 (hγ),
delays Da<=Db (hdelay), the common alternative-support distribution F,
monotone as a cumulative distribution (hF), band width and density, each run's
detail plans, originals and supports, actual indicator integrability (UIa,
UIb). Supplied steps, for each run: replacementLaw (support marginals equal
F), replacementDensityBandCalibration (band mass at most 2·density·width),
replacementReadCalibration (native margins outside the band) and
referenceCutoff (reference original/replacement decision (23.3)). Conclusion:
the comparison curve d·F(w0·exp(-γD)) never increases with delay; each expected
consistent count lies within its error E_C of that curve at its own delay;
and the count strictly decreases when the curve's drop exceeds both errors.
Every event type with the same F, w0, γ lies near this same curve. -/
@[clause "05.23" 1 if replacementLaw replacementDensityBandCalibration replacementReadCalibration
  referenceCutoff]
theorem result_05_23_clause_1 (early late : AdmittedLearning Ω N n T Λ J) {d : ℕ}
    (Pa : Fin d → ReportPlan early.run 1) (Pb : Fin d → ReportPlan late.run 1)
    (originalA originalB : Fin d → Fin N) (Ka Kb : Fin d → Ω → ℝ)
    {w0 gamma Da Db width density BC : ℝ} (F : ℝ → ℝ) (hBC : (d : ℝ) ≤ BC)
    (hw0 : 0 ≤ w0) (hγ : 0 ≤ gamma) (hdelay : Da ≤ Db) (hF : Monotone F)
    (UIa : ∀ j, Integrable
      ({z | (Pa j).observed z 0 = .inl (originalA j)}.indicator (fun _ ↦ (1 : ℝ)))
        early.run.data.μ)
    (UIb : ∀ j, Integrable
      ({z | (Pb j).observed z 0 = .inl (originalB j)}.indicator (fun _ ↦ (1 : ℝ)))
        late.run.data.μ)
    (replacementLaw : (∀ j, Measurable (Ka j) ∧
        early.run.data.μ.real {z | Ka j z ≤ w0*Real.exp (-gamma*Da)} =
          F (w0*Real.exp (-gamma*Da))) ∧
      ∀ j, Measurable (Kb j) ∧ late.run.data.μ.real {z | Kb j z ≤ w0*Real.exp (-gamma*Db)} =
        F (w0*Real.exp (-gamma*Db)))
    (replacementDensityBandCalibration : (∀ j,
        early.run.data.μ.real {z | |Ka j z-w0*Real.exp (-gamma*Da)| ≤ width} ≤
          2*density*width) ∧
      ∀ j, late.run.data.μ.real {z | |Kb j z-w0*Real.exp (-gamma*Db)| ≤ width} ≤
        2*density*width)
    (replacementReadCalibration : (∀ j z, z ∈ early.run.good →
        ¬(|Ka j z-w0*Real.exp (-gamma*Da)| ≤ width) → (Pa j).MarginsAt z) ∧
      ∀ j z, z ∈ late.run.good →
        ¬(|Kb j z-w0*Real.exp (-gamma*Db)| ≤ width) → (Pb j).MarginsAt z)
    (referenceCutoff : (∀ j z, (Pa j).label z 0 = .inl (originalA j) ↔
        Ka j z ≤ w0*Real.exp (-gamma*Da)) ∧
      ∀ j z, (Pb j).label z 0 = .inl (originalB j) ↔ Kb j z ≤ w0*Real.exp (-gamma*Db)) :
    (d : ℝ) * F (w0*Real.exp (-gamma*Db)) ≤ (d : ℝ) * F (w0*Real.exp (-gamma*Da)) ∧
    |(∫ z, nativeDetailCount early.run Pa originalA z ∂early.run.data.μ) -
      (d : ℝ) * F (w0*Real.exp (-gamma*Da))| ≤
        2*(d : ℝ)*density*width + BC*early.run.control.failure ∧
    |(∫ z, nativeDetailCount late.run Pb originalB z ∂late.run.data.μ) -
      (d : ℝ) * F (w0*Real.exp (-gamma*Db))| ≤
        2*(d : ℝ)*density*width + BC*late.run.control.failure ∧
    ((2*(d : ℝ)*density*width + BC*early.run.control.failure) +
        (2*(d : ℝ)*density*width + BC*late.run.control.failure) <
      (d : ℝ) * (F (w0*Real.exp (-gamma*Da)) - F (w0*Real.exp (-gamma*Db))) →
      (∫ z, nativeDetailCount late.run Pb originalB z ∂late.run.data.μ) <
        (∫ z, nativeDetailCount early.run Pa originalA z ∂early.run.data.μ)) :=
  result_05_23_clause_1_general early.toNoise late.toNoise Pa Pb originalA originalB Ka Kb F hBC hw0
    hγ hdelay hF UIa UIb replacementLaw replacementDensityBandCalibration replacementReadCalibration
    referenceCutoff

/-- 05.23 clause 4; ORDER O01; CONDITIONAL. Admission-and-adapter: Ω, T, Λ,
J, C. Own conditions: the two-answer rating plans for the shocking (high) and
everyday (low) memory, the rating map into the seven-point scale (ratingScale),
category averages bL<bH (hgap), integrable ratings (highUI, lowUI) and the
probability condition ε<(bH-bL)/(6+bH-bL) (hprob). Supplied steps:
confidenceAllRivalsBinCalibration (native rating margins against every rival,
(23.6)–(23.7)) and referenceBinSeparation (reference ratings separated by
bH-bL on the good event, (23.8)). Conclusion: the expected belief-rating gap
is at least (bH-bL)(1-ε)-6ε, and this lower bound is strictly positive. -/
@[clause "05.23" 4 if confidenceAllRivalsBinCalibration referenceBinSeparation]
theorem result_05_23_clause_4 (C : AdmittedLearning Ω N n T Λ J)
    (high low : ReportPlan C.run 2) (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ)
    {bH bL : ℝ} (hgap : bL < bH) (ratingScale : ∀ z v, rating z v ∈ Icc 1 7)
    (highUI : Integrable (high.read rating) C.run.data.μ)
    (lowUI : Integrable (low.read rating) C.run.data.μ)
    (hprob : C.run.control.failure < (bH - bL) / (6 + (bH - bL)))
    (confidenceAllRivalsBinCalibration : high.Margins ∧ low.Margins)
    (referenceBinSeparation : ∀ z ∈ C.run.good,
      bH-bL ≤ high.predicted rating z-low.predicted rating z) :
    (bH-bL)*(1-C.run.control.failure)-6*C.run.control.failure ≤
      (∫ z, high.read rating z ∂C.run.data.μ)-(∫ z, low.read rating z ∂C.run.data.μ) ∧
    0 < (bH-bL)*(1-C.run.control.failure)-6*C.run.control.failure :=
  result_05_23_clause_4_general C.toNoise high low rating hgap ratingScale highUI lowUI hprob
    confidenceAllRivalsBinCalibration referenceBinSeparation

/-- 05.23 clause 5; ORDER O01; CONDITIONAL. Admission-and-adapter: Ω, T, Λ,
J, C. Own conditions: the shocking memory's two-answer rating plan, the rating
map into the seven-point scale (ratingScale), the high category average bH in
that scale (hbH) and an integrable actual rating (highUI). Supplied steps:
confidenceAllRivalsBinCalibration (native rating margins) and
unchangedHighCategory (on the good event both reference answers stay in their
same high categories, averaging bH, throughout the stated delays (23.7)).
Conclusion: the expected shocking-event belief rating is within 6ε of bH. -/
@[clause "05.23" 5 if confidenceAllRivalsBinCalibration unchangedHighCategory]
theorem result_05_23_clause_5 (C : AdmittedLearning Ω N n T Λ J)
    (high : ReportPlan C.run 2) (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ) {bH : ℝ}
    (ratingScale : ∀ z v, rating z v ∈ Icc 1 7) (hbH : bH ∈ Icc (1 : ℝ) 7)
    (highUI : Integrable (high.read rating) C.run.data.μ)
    (confidenceAllRivalsBinCalibration : high.Margins)
    (unchangedHighCategory : ∀ z ∈ C.run.good, high.predicted rating z = bH) :
    |(∫ z, high.read rating z ∂C.run.data.μ) - bH| ≤ 6 * C.run.control.failure :=
  result_05_23_clause_5_general C.toNoise high rating ratingScale hbH highUI
    confidenceAllRivalsBinCalibration unchangedHighCategory

/-- 05.21 clause 2; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted binding β<1 and nonnegative presence on the run's nonnegative
traces are used), the realization z of its constructed run G. Own conditions,
the complete-coefficient and positive-noise bounds of (21.2) on [t0,t0+h]
(0<=t0, 0<=h): sender presence c(r_j) in [pm,pp] (hpres); receiver activity at
least a>=0 (hact, ha); link W_ij at most wp<pm (hlink, hwp); receiver error at
least -Es with Es>=0 (herr, hEs); gain at least mm>=0 (hgain, hmm); the
accumulated relation innovation over the interval at most bW in absolute value
(hnoise); and d+=βa(pm-wp)-(1-β)pp·Es>=0 (hd). Supplied step: none.
Conclusion: the actual link grows by at least mm·d+·h-bW. -/
@[clause "05.21" 2]
theorem result_05_21_clause_2 (experiment : AdmittedExperiment Ω N n T Λ J) (z : Ω)
    (i j : Fin N) {t0 h pm pp a wp Es mm bW : ℝ} (h0 : 0 ≤ t0) (hh : 0 ≤ h)
    (hpres : ∀ s ∈ Icc t0 (t0 + h),
      pm ≤ actualPresence (experiment.data.toPhysicalBrownianData.globalData z) j s ∧
        actualPresence (experiment.data.toPhysicalBrownianData.globalData z) j s ≤ pp)
    (hact : ∀ s ∈ Icc t0 (t0 + h),
      a ≤ mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) i)
    (hlink : ∀ s ∈ Icc t0 (t0 + h),
      mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state s) i j ≤ wp)
    (herr : ∀ s ∈ Icc t0 (t0 + h),
      -Es ≤ actualError (experiment.data.toPhysicalBrownianData.globalData z) i s)
    (hgain : ∀ s ∈ Icc t0 (t0 + h),
      mm ≤ actualGain (experiment.data.toPhysicalBrownianData.globalData z) s)
    (hnoise : |(experiment.data.toPhysicalBrownianData.globalData z).driver (t0 + h).toNNReal
        (.inl (i, j)) -
      (experiment.data.toPhysicalBrownianData.globalData z).driver t0.toNNReal (.inl (i, j))| ≤ bW)
    (ha : 0 ≤ a) (hwp : wp < pm) (hEs : 0 ≤ Es) (hmm : 0 ≤ mm)
    (hd : 0 ≤ experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es) :
    mm * (experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es) * h -
        bW ≤
      mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state (t0 + h)) i j -
        mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state t0) i j :=
  result_05_21_clause_2_general experiment.toNoise z i j h0 hh hpres hact hlink herr hgain hnoise ha
    hwp hEs hmm hd

/-- 05.21 clause 5; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(admitted β<1, nonnegative presence), realization z. Own conditions: the same
link (i,j), any later recall interval [t1,t1+h] (0<=t1, 0<=h) and, for the
weakening direction, receiver activity at least a>=0 (hact, ha), the link
exceeding the sender presence by at least δ>=0 (hgap, hδ), nonpositive
receiver error (herr), gain at least mm>=0 (hgain, hmm) and accumulated
relation innovation at most bW (hnoise). Supplied step: none. Conclusion: at
the recall the same complete II drift acts again: under the loss conditions
the link falls by at least mm·β·a·δ·h-bW, and under the (21.2) conditions of
clause 2 on that interval it grows by at least mm·d+·h-bW. -/
@[clause "05.21" 5]
theorem result_05_21_clause_5 (experiment : AdmittedExperiment Ω N n T Λ J) (z : Ω)
    (i j : Fin N) {t1 h a δ mm bW : ℝ} (h1 : 0 ≤ t1) (hh : 0 ≤ h)
    (hact : ∀ s ∈ Icc t1 (t1 + h),
      a ≤ mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) i)
    (hgap : ∀ s ∈ Icc t1 (t1 + h),
      actualPresence (experiment.data.toPhysicalBrownianData.globalData z) j s + δ ≤
        mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state s) i j)
    (herr : ∀ s ∈ Icc t1 (t1 + h),
      actualError (experiment.data.toPhysicalBrownianData.globalData z) i s ≤ 0)
    (hgain : ∀ s ∈ Icc t1 (t1 + h),
      mm ≤ actualGain (experiment.data.toPhysicalBrownianData.globalData z) s)
    (hnoise : |(experiment.data.toPhysicalBrownianData.globalData z).driver (t1 + h).toNNReal
        (.inl (i, j)) -
      (experiment.data.toPhysicalBrownianData.globalData z).driver t1.toNNReal (.inl (i, j))| ≤ bW)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hmm : 0 ≤ mm) :
    mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state (t1 + h)) i j -
        mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state t1) i j ≤
      -(mm * (experiment.data.data.β * a * δ) * h) + bW ∧
    (∀ {pm pp wp Es : ℝ},
      (∀ s ∈ Icc t1 (t1 + h),
        pm ≤ actualPresence (experiment.data.toPhysicalBrownianData.globalData z) j s ∧
          actualPresence (experiment.data.toPhysicalBrownianData.globalData z) j s ≤ pp) →
      (∀ s ∈ Icc t1 (t1 + h),
        mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state s) i j ≤ wp) →
      (∀ s ∈ Icc t1 (t1 + h),
        -Es ≤ actualError (experiment.data.toPhysicalBrownianData.globalData z) i s) →
      wp < pm → 0 ≤ Es →
      0 ≤ experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es →
      mm * (experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es) *
          h - bW ≤
        mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state (t1 + h)) i j -
          mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state t1) i j) :=
  result_05_21_clause_5_general experiment.toNoise z i j h1 hh hact hgap herr hgain hnoise ha hδ hmm

/-- 05.21 clause 3; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(admitted β in (0,1), positive trace rates λ_l, positive gain, nonnegative
presence), realization z. Own conditions on the brief episode [t0,t0+h]
(0<=t0, 0<=h), the time, initial-trace, coefficient and noise bounds of (21.4):
the new detail d's traces start at zero (htrace0); its activity is at most
Xd>=0 (hx, hXd); its directed link from d to receiver i is initially absent
(hW0); |(1-β)(e_i-Σ_{l≠d}W_il x_l)+βx_i|<=Q (hQ, hQ0); the gain is at most mp>=0
(hgain, hmp); presence is at most Lc times the summed trace on the trace range
[0,Xd] (hLc, hLc0); and the accumulated relation innovation of (i,d) stays
within bW (hnoise). Supplied step: none. Conclusion: |W_id(t0+h)| is at most
mp·Q·Lc·Xd·Σ_l[h-(1-exp(-λ_l h))/λ_l]+2bW, itself at most
mp·Q·Lc·Xd·h²/2·Σ_lλ_l+2bW; and whenever clause 2's (21.2) lower bound for an
established sender's link (i,j) exceeds this quadratic bound, that link's growth
strictly exceeds the new detail link's change. -/
@[clause "05.21" 3]
theorem result_05_21_clause_3 (experiment : AdmittedExperiment Ω N n T Λ J) (z : Ω)
    (i dnew : Fin N) {t0 h Xd Q Lc mp bW : ℝ} (h0 : 0 ≤ t0) (hh : 0 ≤ h)
    (htrace0 : ∀ l, mindTrace ((experiment.data.toPhysicalBrownianData.globalData z).state t0)
      dnew l = 0)
    (hx : ∀ s ∈ Icc t0 (t0 + h),
      mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) dnew ≤ Xd)
    (hW0 : mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state t0) i
      dnew = 0)
    (hQ : ∀ s ∈ Icc t0 (t0 + h), |(1 - experiment.data.data.β) *
      (actualError (experiment.data.toPhysicalBrownianData.globalData z) i s +
        mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state s) i dnew *
          mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) dnew) +
      experiment.data.data.β *
        mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) i| ≤ Q)
    (hgain : ∀ s ∈ Icc t0 (t0 + h),
      actualGain (experiment.data.toPhysicalBrownianData.globalData z) s ≤ mp)
    (hLc : ∀ r : Λ → ℝ, (∀ l, 0 ≤ r l ∧ r l ≤ Xd) →
      experiment.data.data.presence r ≤ Lc * ∑ l, r l)
    (hnoise : ∀ s ∈ Icc t0 (t0 + h),
      |(experiment.data.toPhysicalBrownianData.globalData z).driver s.toNNReal (.inl (i, dnew)) -
        (experiment.data.toPhysicalBrownianData.globalData z).driver t0.toNNReal
          (.inl (i, dnew))| ≤ bW)
    (hXd : 0 ≤ Xd) (hQ0 : 0 ≤ Q) (hLc0 : 0 ≤ Lc) (hmp : 0 ≤ mp) :
    |mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state (t0 + h)) i dnew| ≤
        mp * Q * Lc * Xd * (∑ l, (h - (1 - Real.exp (-experiment.data.data.rate l * h)) /
          experiment.data.data.rate l)) + 2 * bW ∧
    mp * Q * Lc * Xd * (∑ l, (h - (1 - Real.exp (-experiment.data.data.rate l * h)) /
        experiment.data.data.rate l)) ≤
      mp * Q * Lc * Xd * (h ^ 2 / 2 * ∑ l, experiment.data.data.rate l) :=
  result_05_21_clause_3_general experiment.toNoise z i dnew h0 hh htrace0 hx hW0 hQ hgain hLc hnoise
    hXd hQ0 hLc0 hmp

/-- 05.21 clause 3 (comparison); ORDER O01. Admission-and-adapter: Ω, T, Λ,
J, experiment, realization z. Own conditions: exactly clause 2's (21.2)
conditions for an established sender j's link to receiver i (hpres, hact,
hlink, herr, hgain, hnoiseJ, ha, hwp, hEs, hmm, hd) and clause 3's (21.4)
conditions for a newly appearing detail dnew's link to the same receiver on the
same episode (htrace0, hx, hW0, hQ, hgainUp, hLc, hnoiseD, hXd, hQ0, hLc0, hmp),
and the linear lower bound exceeding the quadratic upper bound (hgap).
Supplied step: none. Conclusion: the established sender's link grows strictly
more than the new detail's link changes in absolute value. -/
@[clause "05.21" 3]
theorem result_05_21_clause_3_order (experiment : AdmittedExperiment Ω N n T Λ J) (z : Ω)
    (i j dnew : Fin N) {t0 h pm pp a wp Es mm bWj Xd Q Lc mp bW : ℝ} (h0 : 0 ≤ t0) (hh : 0 ≤ h)
    (hpres : ∀ s ∈ Icc t0 (t0 + h),
      pm ≤ actualPresence (experiment.data.toPhysicalBrownianData.globalData z) j s ∧
        actualPresence (experiment.data.toPhysicalBrownianData.globalData z) j s ≤ pp)
    (hact : ∀ s ∈ Icc t0 (t0 + h),
      a ≤ mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) i)
    (hlink : ∀ s ∈ Icc t0 (t0 + h),
      mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state s) i j ≤ wp)
    (herr : ∀ s ∈ Icc t0 (t0 + h),
      -Es ≤ actualError (experiment.data.toPhysicalBrownianData.globalData z) i s)
    (hgain : ∀ s ∈ Icc t0 (t0 + h),
      mm ≤ actualGain (experiment.data.toPhysicalBrownianData.globalData z) s)
    (hnoiseJ : |(experiment.data.toPhysicalBrownianData.globalData z).driver (t0 + h).toNNReal
        (.inl (i, j)) -
      (experiment.data.toPhysicalBrownianData.globalData z).driver t0.toNNReal (.inl (i, j))| ≤
        bWj)
    (ha : 0 ≤ a) (hwp : wp < pm) (hEs : 0 ≤ Es) (hmm : 0 ≤ mm)
    (hd : 0 ≤ experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es)
    (htrace0 : ∀ l, mindTrace ((experiment.data.toPhysicalBrownianData.globalData z).state t0)
      dnew l = 0)
    (hx : ∀ s ∈ Icc t0 (t0 + h),
      mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) dnew ≤ Xd)
    (hW0 : mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state t0) i
      dnew = 0)
    (hQ : ∀ s ∈ Icc t0 (t0 + h), |(1 - experiment.data.data.β) *
      (actualError (experiment.data.toPhysicalBrownianData.globalData z) i s +
        mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state s) i dnew *
          mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) dnew) +
      experiment.data.data.β *
        mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state s) i| ≤ Q)
    (hgainUp : ∀ s ∈ Icc t0 (t0 + h),
      actualGain (experiment.data.toPhysicalBrownianData.globalData z) s ≤ mp)
    (hLc : ∀ r : Λ → ℝ, (∀ l, 0 ≤ r l ∧ r l ≤ Xd) →
      experiment.data.data.presence r ≤ Lc * ∑ l, r l)
    (hnoiseD : ∀ s ∈ Icc t0 (t0 + h),
      |(experiment.data.toPhysicalBrownianData.globalData z).driver s.toNNReal (.inl (i, dnew)) -
        (experiment.data.toPhysicalBrownianData.globalData z).driver t0.toNNReal
          (.inl (i, dnew))| ≤ bW)
    (hXd : 0 ≤ Xd) (hQ0 : 0 ≤ Q) (hLc0 : 0 ≤ Lc) (hmp : 0 ≤ mp)
    (hgap : mp * Q * Lc * Xd * (h ^ 2 / 2 * ∑ l, experiment.data.data.rate l) + 2 * bW <
      mm * (experiment.data.data.β * a * (pm - wp) - (1 - experiment.data.data.β) * pp * Es) * h -
        bWj) :
    |mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state (t0 + h)) i dnew -
        mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state t0) i dnew| <
      mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state (t0 + h)) i j -
        mindRelation ((experiment.data.toPhysicalBrownianData.globalData z).state t0) i j :=
  result_05_21_clause_3_order_general experiment.toNoise z i j dnew h0 hh hpres hact hlink herr
    hgain hnoiseJ ha hwp hEs hmm hd htrace0 hx hW0 hQ hgainUp hLc hnoiseD hXd hQ0 hLc0 hmp hgap

/-- 05.21 clause 4; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, experiment
(its admitted rate ν and trace rates λ_l), realization z of its constructed run.
Own conditions: a later interval [t0,t0+h] (0<=t0, 0<=h) on which the
detail's complete actual target, with all incoming relations, residue,
values and attention included, is zero (htarget), and its accumulated activity
innovation stays within bx (hnoise). Supplied step: none. Conclusion: its actual
activity stays within 4bx of the original decay x(t0)exp(-ν(t-t0)), reflection
retained, and each trace stays within 4bx(1-exp(-λ_l(t-t0))) of the (21.5)
comparison trace from its own value at t0; the gain enters neither. -/
@[clause "05.21" 4]
theorem result_05_21_clause_4 (experiment : AdmittedExperiment Ω N n T Λ J) (z : Ω)
    (dn : Fin N) {t0 h bx : ℝ} (h0 : 0 ≤ t0)
    (htarget : ∀ s ∈ Icc t0 (t0 + h), normalizedTarget experiment.data.data.activity.σ
      experiment.data.data.activity.g (assembledInputs
        (experiment.data.toPhysicalBrownianData.globalData z).data
        ((experiment.data.toPhysicalBrownianData.globalData z).input s)
        ((experiment.data.toPhysicalBrownianData.globalData z).pulse s)
        ((experiment.data.toPhysicalBrownianData.globalData z).state s)) dn = 0)
    (hnoise : ∀ s ∈ Icc t0 (t0 + h),
      |(experiment.data.toPhysicalBrownianData.globalData z).driver s.toNNReal (.inr (.inl dn)) -
        (experiment.data.toPhysicalBrownianData.globalData z).driver t0.toNNReal
          (.inr (.inl dn))| ≤ bx) :
    (∀ t ∈ Icc t0 (t0 + h),
      |mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state t) dn -
        mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state t0) dn *
          Real.exp (-experiment.data.data.activity.ν * (t - t0))| ≤ 4 * bx) ∧
    (∀ l, ∀ t ∈ Icc t0 (t0 + h),
      |mindTrace ((experiment.data.toPhysicalBrownianData.globalData z).state t) dn l -
        traceDecay (experiment.data.data.rate l) experiment.data.data.activity.ν
          (mindTrace ((experiment.data.toPhysicalBrownianData.globalData z).state t0) dn l)
          (mindActivity ((experiment.data.toPhysicalBrownianData.globalData z).state t0) dn)
          (t - t0)| ≤ 4 * bx * (1 - Real.exp (-experiment.data.data.rate l * (t - t0)))) :=
  result_05_21_clause_4_general experiment.toNoise z dn h0 htarget hnoise

/-- 05.25 clause 5, as corrected; ORDERS O01, O02. Admission-and-adapter: Ω, T,
Λ, J, experiment (admitted binding β in (0,1)). Own conditions: in the
noise-free constant-coefficient writing comparison, fixed presences pa, pb and
activities Xa, Xb of the receiver and cue, fixed drive E, and a positive cost
c (hc); the shared associate enters through its presence ph and activity Xh.
Supplied step: none. Conclusion: (i) the limiting link depends on the shared
associate only through its presence-weighted activity ph·Xh (at ph=0 its
activity is irrelevant); (ii) with a nonnegative numerator and positive damping,
more presence-weighted activity never raises the limit, and (iii) with a
positive numerator it strictly lowers it; (iv) with positive damping at zero
associate load, there is a level beyond which every presence-weighted activity
leaves the limit below the cost c and keeps the zero-start comparison link
pb·(F/d)(1-e^{-mdt}) below c at every time t>=0 for every gain m>0, so the
crowding never turns. -/
@[clause "05.25" 5]
theorem result_05_25_clause_5 (experiment : AdmittedExperiment Ω N n T Λ J)
    {pa pb Xa Xb E c : ℝ} (hc : 0 < c) :
    (∀ ph Xh ph' Xh', ph * Xh = ph' * Xh' →
      rowLimit experiment.data.data.β pa pb ph Xa Xb E Xh =
        rowLimit experiment.data.data.β pa pb ph' Xa Xb E Xh') ∧
    (0 ≤ pb * ((1 - experiment.data.data.β) * E + experiment.data.data.β * Xa) →
      ∀ ph Xh ph' Xh', ph * Xh ≤ ph' * Xh' →
      0 < experiment.data.data.β * Xa +
        (1 - experiment.data.data.β) * (pa * Xa + pb * Xb + ph * Xh) →
      rowLimit experiment.data.data.β pa pb ph' Xa Xb E Xh' ≤
        rowLimit experiment.data.data.β pa pb ph Xa Xb E Xh) ∧
    (0 < pb * ((1 - experiment.data.data.β) * E + experiment.data.data.β * Xa) →
      ∀ ph Xh ph' Xh', ph * Xh < ph' * Xh' →
      0 < experiment.data.data.β * Xa +
        (1 - experiment.data.data.β) * (pa * Xa + pb * Xb + ph * Xh) →
      rowLimit experiment.data.data.β pa pb ph' Xa Xb E Xh' <
        rowLimit experiment.data.data.β pa pb ph Xa Xb E Xh) ∧
    (0 < experiment.data.data.β * Xa + (1 - experiment.data.data.β) * (pa * Xa + pb * Xb) →
      ∃ Y0, ∀ ph Xh, Y0 < ph * Xh →
        rowLimit experiment.data.data.β pa pb ph Xa Xb E Xh < c ∧
        ∀ m, 0 < m → ∀ t, 0 ≤ t →
          pb * referenceActivity (m * (experiment.data.data.β * Xa +
              (1 - experiment.data.data.β) * (pa * Xa + pb * Xb + ph * Xh)))
            (((1 - experiment.data.data.β) * E + experiment.data.data.β * Xa) /
              (experiment.data.data.β * Xa +
                (1 - experiment.data.data.β) * (pa * Xa + pb * Xb + ph * Xh))) 0 t < c) :=
  result_05_25_clause_5_general experiment.toNoise hc

/-- 05.26 clause 3 (HW5); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (admitted floor σ and gate g). Own conditions: complete transformed
inputs J and J' at two learned states with the same visit phase, nonnegative
(hJ, hJ'), and a content i. Supplied step: none. Conclusion: with pools
P=σ+ΣJ and P'=σ+ΣJ' and D=P(J'_i-J_i)-J_i(P'-P), the share change is exactly
D/(PP'); when both normalized targets are positive their difference is D/(PP'),
so its sign is the sign of D; and a zero target can never be lowered. -/
@[clause "05.26" 3]
theorem result_05_26_clause_3_hw5 (experiment : AdmittedExperiment Ω N n T Λ J)
    (Jin Jin' : Fin N → ℝ) (hJ : ∀ l, 0 ≤ Jin l) (hJ' : ∀ l, 0 ≤ Jin' l) (i : Fin N) :
    let σ := experiment.data.data.activity.σ
    let g := experiment.data.data.activity.g
    let D := pool σ Jin * (Jin' i - Jin i) - Jin i * (pool σ Jin' - pool σ Jin)
    Jin' i / pool σ Jin' - Jin i / pool σ Jin = D / (pool σ Jin * pool σ Jin') ∧
    (0 < normalizedTarget σ g Jin i → 0 < normalizedTarget σ g Jin' i →
      normalizedTarget σ g Jin' i - normalizedTarget σ g Jin i =
        D / (pool σ Jin * pool σ Jin') ∧
      (0 < normalizedTarget σ g Jin' i - normalizedTarget σ g Jin i ↔ 0 < D)) ∧
    (normalizedTarget σ g Jin i = 0 →
      normalizedTarget σ g Jin i ≤ normalizedTarget σ g Jin' i) :=
  result_05_26_clause_3_hw5_general experiment.toNoise Jin Jin' hJ hJ' i

/-- 05.26 clause 3 (HW6); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (admitted transform ψ, floor σ). Own conditions: drives e, residues
R, activities x, a learned relation matrix W and an Equation II velocity B for
all relations, and a differentiable branch: ψ has derivative ψ'_l at every raw
input (hψ). Supplied step: none. Conclusion: moving the relations along B with
x, e and R held, the share J_i/P has derivative D_i^W/P² at the current state,
with D_i^W=P·ψ'_i·Σ_j x_jB_ij-J_i·Σ_lψ'_l·Σ_j x_jB_lj, the part of the share
derivative due to II alone. -/
@[clause "05.26" 3]
theorem result_05_26_clause_3_hw6 (experiment : AdmittedExperiment Ω N n T Λ J)
    (e R x : Fin N → ℝ) (W B : Fin N → Fin N → ℝ) (ψ' : Fin N → ℝ)
    (hψ : ∀ l, HasDerivAt experiment.data.data.transform.ψ (ψ' l)
      (rawInput e R W x l)) (i : Fin N) :
    HasDerivAt (fun τ ↦ experiment.data.data.transform.ψ
        (rawInput e R (fun a b ↦ W a b + τ * B a b) x i) /
      (experiment.data.data.activity.σ + ∑ l, experiment.data.data.transform.ψ
        (rawInput e R (fun a b ↦ W a b + τ * B a b) x l)))
      (((experiment.data.data.activity.σ + ∑ l, experiment.data.data.transform.ψ
          (rawInput e R W x l)) * (ψ' i * ∑ j, x j * B i j) -
        experiment.data.data.transform.ψ (rawInput e R W x i) *
          ∑ l, ψ' l * ∑ j, x j * B l j) /
        (experiment.data.data.activity.σ + ∑ l, experiment.data.data.transform.ψ
          (rawInput e R W x l)) ^ 2) 0 :=
  result_05_26_clause_3_hw6_general experiment.toNoise e R x W B ψ' hψ i

/-- 05.26 clause 3 (HW7); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (admitted rate ν), a verified continuing reference R of its drift
on horizon H. Own conditions: a tested set of contents, an age t0>=0 and a test
duration Hh>=0 with t0+Hh<=H (htest), and a required level need. Supplied step:
none. Conclusion: every tested reference activity at t0+d equals its
convolution X_i(t0,d) of the evolving complete target (no floor push is
missing); the whole-interval clearance inf_{d∈[0,Hh]}X_i-need is nonnegative
exactly when the item stays at or above need throughout; so the retained count
N_held is exactly the number of tested items held over the whole interval. -/
@[clause "05.26" 3]
theorem result_05_26_clause_3_hw7 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H)
    (tested : Finset (Fin N)) {t0 Hh need : ℝ} (h0 : 0 ≤ t0) (hHh : 0 ≤ Hh)
    (htest : t0 + Hh ≤ H) :
    (∀ i, ∀ d ∈ Icc 0 Hh, R.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) =
      referenceConvolution experiment.data.data.activity.ν
        (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (R.target i) t0 d) ∧
    (∀ i, (0 ≤ sInf ((fun d ↦ referenceConvolution experiment.data.data.activity.ν
        (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (R.target i) t0 d) '' Icc 0 Hh) -
          need ↔ ∀ d ∈ Icc 0 Hh,
            need ≤ R.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)))) ∧
    (tested.filter (fun i ↦ 0 ≤ sInf ((fun d ↦ referenceConvolution
        experiment.data.data.activity.ν (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)))
        (R.target i) t0 d) '' Icc 0 Hh) - need)).card =
      (tested.filter (fun i ↦ ∀ d ∈ Icc 0 Hh,
        need ≤ R.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)))).card :=
  result_05_26_clause_3_hw7_general experiment.toNoise R tested h0 hHh htest

/-- 05.26 clause 3 (HW7, H=∞); ORDER O02. Admission-and-adapter: Ω, T, Λ, J,
experiment (admitted rate ν) and its verified continuing reference given on
every finite horizon, R H for each H (R). Own conditions: the references
continue one another, agreeing on every common time (continuing); a tested set
of contents, an age t0>=0 (h0) and a required level need. Supplied step: none.
With x_i(t0+d) the reference activity at t0+d and X_i(t0,d) its convolution of
the evolving complete target, both read from the reference on horizon t0+d:
every X_i(t0,d) with d>=0 equals x_i(t0+d) (no floor push is missing); the
clearance inf_{d>=0}X_i(t0,d)-need is nonnegative exactly when the item stays at
or above need for good; so the retained count with H=∞ is exactly the number of
tested items held for good. -/
@[clause "05.26" 3]
theorem result_05_26_clause_3_hw7_unbounded (experiment : AdmittedExperiment Ω N n T Λ J)
    (R : ∀ H : ℝ≥0, LearningReference experiment.data.toPhysicalBrownianData.data H)
    (continuing : ∀ H H' : ℝ≥0, H ≤ H' → ∀ s ∈ Icc 0 (H : ℝ),
      (R H).path.IccExtend H.coe_nonneg s = (R H').path.IccExtend H'.coe_nonneg s)
    (tested : Finset (Fin N)) {t0 need : ℝ} (h0 : 0 ≤ t0) :
    let x := fun (i : Fin N) (d : ℝ) ↦
      (R (t0 + d).toNNReal).path.IccExtend (t0 + d).toNNReal.coe_nonneg (t0 + d) (.inr (.inl i))
    let X := fun (i : Fin N) (d : ℝ) ↦ referenceConvolution experiment.data.data.activity.ν
      ((R t0.toNNReal).path.IccExtend t0.toNNReal.coe_nonneg t0 (.inr (.inl i)))
      ((R (t0 + d).toNNReal).target i) t0 d
    (∀ i d, 0 ≤ d → x i d = X i d) ∧
    (∀ i, (0 ≤ sInf (X i '' Ici 0) - need ↔ ∀ d, 0 ≤ d → need ≤ x i d)) ∧
    (tested.filter (fun i ↦ 0 ≤ sInf (X i '' Ici 0) - need)).card =
      (tested.filter (fun i ↦ ∀ d, 0 ≤ d → need ≤ x i d)).card :=
  result_05_26_clause_3_hw7_unbounded_general experiment.toNoise R continuing tested h0

/-- 05.26 clause 3 (HW8); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (admitted rate ν) and two verified continuing references R1, R2 of
its drift on horizon H (two learned continuations). Own conditions: a content i,
an age t0>=0 and elapsed time d>=0 within the horizon (hd), and matched starts
at t0 (hmatch). Supplied step: none. Conclusion: the activity change at t0+d is
exactly ν∫_0^d e^{-ν(d-w)}ΔT_i(t0+w)dw; a nonnegative target change throughout
cannot lower the activity, and a nonpositive one cannot raise it. -/
@[clause "05.26" 3]
theorem result_05_26_clause_3_hw8 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R1 R2 : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {t0 d : ℝ} (h0 : 0 ≤ t0) (hd0 : 0 ≤ d) (hd : t0 + d ≤ H)
    (hmatch : R1.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)) =
      R2.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) :
    R2.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) -
        R1.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) =
      experiment.data.data.activity.ν * ∫ w in (0:ℝ)..d,
        Real.exp (-experiment.data.data.activity.ν * (d - w)) *
          (R2.target i (t0 + w) - R1.target i (t0 + w)) ∧
    ((∀ w ∈ Icc 0 d, R1.target i (t0 + w) ≤ R2.target i (t0 + w)) →
      R1.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) ≤
        R2.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i))) ∧
    ((∀ w ∈ Icc 0 d, R2.target i (t0 + w) ≤ R1.target i (t0 + w)) →
      R2.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i)) ≤
        R1.path.IccExtend H.coe_nonneg (t0 + d) (.inr (.inl i))) :=
  result_05_26_clause_3_hw8_general experiment.toNoise R1 R2 i h0 hd0 hd hmatch

/-- 05.26 clause 2 (HW1); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (its admitted drift: gain M, presence c, binding β in (0,1)). Own
conditions: any input u, focus q, physical state s and relation (i,j).
Supplied step: none. Conclusion: the complete II drift is F_ij-μ_ijW_ij with
F_ij=Mc_j[(1-β)(e_i-S_ij)+βx_i] and μ_ij=M[(1-β)c_jx_j+βx_i]>=0, S_ij the
prediction from every other sender; its sign, zero or loss is exactly that of
(1-β)c_jE_i+βx_i(c_j-W_ij) with the complete receiver error E_i. -/
@[clause "05.26" 2]
theorem result_05_26_clause_2_hw1 (experiment : AdmittedExperiment Ω N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i j : Fin N) :
    let d := experiment.data.toPhysicalBrownianData.data
    let m := d.gain (fun a b ↦ |assembledResidual d u s a b|)
    let E := d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l
    assembledDrift d u q s (.inl (i, j)) =
      writerForcing d.β m (d.presence (mindTrace s j)) (d.drive (u i) (q i) (mindValue s i))
          (∑ l ∈ Finset.univ.erase j, mindRelation s i l * mindActivity s l) (mindActivity s i) -
        writerLoss d.β m (d.presence (mindTrace s j)) (mindActivity s j) (mindActivity s i) *
          mindRelation s i j ∧
    0 ≤ writerLoss d.β m (d.presence (mindTrace s j)) (mindActivity s j) (mindActivity s i) ∧
    (0 < assembledDrift d u q s (.inl (i, j)) ↔
      0 < (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) ∧
    (assembledDrift d u q s (.inl (i, j)) = 0 ↔
      (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j) = 0) ∧
    (assembledDrift d u q s (.inl (i, j)) < 0 ↔
      (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j) < 0) :=
  result_05_26_clause_2_hw1_general experiment.toNoise u q s hs i j

/-- 05.26 clause 2 (HW2, reference); ORDER O01. Admission-and-adapter: Ω, T,
Λ, J, experiment and a verified continuing reference R of its drift on horizon
H. Own conditions: a relation (i,j) and a time 0<=t<=H. Supplied step: none.
Conclusion: with the reference's actual gain M(|δ|), loss rate μ_ij, forcing
F_ij and accumulated loss V(t)=∫_0^tμ_ij, the reference relation is exactly
W(t)=e^{-V(t)}[W(0)+∫_0^te^{V(w)}F_ij(w)dw], the stochastic term vanishing in
the reference; it gains exactly when the weighted forcing integral exceeds
W(0)(e^{V(t)}-1). -/
@[clause "05.26" 2]
theorem result_05_26_clause_2_hw2 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i j : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let d := experiment.data.toPhysicalBrownianData.data
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s) (x s) a b|)
    let μ := fun s ↦ writerLoss d.β (m s) (d.presence (mindTrace (x s) j))
      (mindActivity (x s) j) (mindActivity (x s) i)
    let F := fun s ↦ writerForcing d.β (m s) (d.presence (mindTrace (x s) j))
      (d.drive (R.input s i) (R.mode s i) (mindValue (x s) i))
      (∑ l ∈ Finset.univ.erase j, mindRelation (x s) i l * mindActivity (x s) l)
      (mindActivity (x s) i)
    mindRelation (x t) i j = Real.exp (-∫ u in (0:ℝ)..t, μ u) * (mindRelation (x 0) i j +
      ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) ∧
    (mindRelation (x 0) i j < mindRelation (x t) i j ↔
      mindRelation (x 0) i j * (Real.exp (∫ u in (0:ℝ)..t, μ u) - 1) <
        ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) :=
  result_05_26_clause_2_hw2_general experiment.toNoise R i j ht0 htH

/-- 05.26 clause 2 (HW2, actual run); ORDER O01. Admission-and-adapter: Ω, T,
Λ, J, experiment and a realization z of its constructed run G. Own conditions:
a relation (i,j) and a time t>=0. Supplied step: none. Conclusion: with the
run's actual gain, loss rate μ_ij, forcing F_ij, accumulated loss
V(s)=∫_0^sμ_ij and the relation's own constant-amplitude innovation ξ (ξ(0)=0),
W(t)=e^{-V(t)}[W(0)+∫_0^te^{V}F_ij+(e^{V(t)}ξ(t)-∫_0^te^{V}μ_ijξ)]; the last bracket
is the integration-by-parts value of the adapted integral ∫_0^te^{V}dξ, which is
pathwise for constant amplitudes. -/
@[clause "05.26" 2]
theorem result_05_26_clause_2_hw2_actual (experiment : AdmittedExperiment Ω N n T Λ J)
    (z : Ω) (i j : Fin N) {t : ℝ} (ht0 : 0 ≤ t) :
    let G := experiment.data.toPhysicalBrownianData.globalData z
    let μ := fun s ↦ writerLoss G.data.β (actualGain G s) (actualPresence G j s)
      (mindActivity (G.state s) j) (mindActivity (G.state s) i)
    let F := fun s ↦ writerForcing G.data.β (actualGain G s) (actualPresence G j s)
      (G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i))
      (∑ l ∈ Finset.univ.erase j, mindRelation (G.state s) i l * mindActivity (G.state s) l)
      (mindActivity (G.state s) i)
    let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inl (i, j))
    mindRelation (G.state t) i j = Real.exp (-∫ u in (0:ℝ)..t, μ u) *
      (mindRelation (G.state 0) i j + (∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) +
        (Real.exp (∫ u in (0:ℝ)..t, μ u) * ξ t -
          ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * μ s * ξ s)) :=
  result_05_26_clause_2_hw2_actual_general experiment.toNoise z i j ht0

/-- 05.26 clause 10 (the general-noise remainder: clause 2's statement (HW2, actual run), on the
mind's own noise); ORDER O24 (O23 closed on the draw). Admission-and-adapter, on the mind's own
noise (each experiment an admitted instance whose noise amplitude reads its state, input and focus,
C3, with its ground, world, square-integrable start, the bridge's truncation radius and input clamp,
and each row's loading bound over the truncation): Ω, T, Λ, J, experiment and a realization z of its
constructed run G. Own conditions: a relation (i,j) and a time t>=0 within the horizon; sets B of
states and V of inputs, with z one of the draws on which the run is on its own noise while it stays
in B with its input in V (`OwnDraws`; almost every draw when B lies strictly inside the truncation's
ball and V within its clamp, result_02_12_own), and the run of z staying in B with its input in V
through t. Supplied step: none. Conclusion: through t the run is the mind's run on its own noise
(`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own state, input and
focus); and with the run's actual gain, loss rate μ_ij, forcing F_ij, accumulated loss
V(s)=∫_0^sμ_ij and the relation's own innovation ξ (ξ(0)=0),
W(t)=e^{-V(t)}[W(0)+∫_0^te^{V}F_ij+(e^{V(t)}ξ(t)-∫_0^te^{V}μ_ijξ)]; the last bracket is the
integration-by-parts value of the adapted integral ∫_0^te^{V}dξ, pathwise for a continuous
innovation. -/
@[clause "05.26" 10]
theorem result_05_26_clause_2_hw2_actual_state (experiment : StateExperiment Ω N n T Λ J)
    (z : Ω) (i j : Fin N) {t : ℝ} (ht0 : 0 ≤ t) {B : Set (MindState (Fin N) n T Λ)}
    {V : Set (Fin N → ℝ)} (own : z ∈ experiment.OwnDraws B V)
    (htH : t.toNNReal ≤ experiment.horizon)
    (inside : ∀ s ≤ t.toNNReal,
      ((experiment.toNoise.data.toPhysicalNoiseData.globalData z).path s).val ∈ B ∧
        (experiment.toNoise.data.toPhysicalNoiseData.globalData z).input s ∈ V) :
    experiment.OnOwnNoise z t.toNNReal ∧
    let G := experiment.data.toPhysicalNoiseData.globalData z
    let μ := fun s ↦ writerLoss G.data.β (actualGain G s) (actualPresence G j s)
      (mindActivity (G.state s) j) (mindActivity (G.state s) i)
    let F := fun s ↦ writerForcing G.data.β (actualGain G s) (actualPresence G j s)
      (G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i))
      (∑ l ∈ Finset.univ.erase j, mindRelation (G.state s) i l * mindActivity (G.state s) l)
      (mindActivity (G.state s) i)
    let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inl (i, j))
    mindRelation (G.state t) i j = Real.exp (-∫ u in (0:ℝ)..t, μ u) *
      (mindRelation (G.state 0) i j + (∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) +
        (Real.exp (∫ u in (0:ℝ)..t, μ u) * ξ t -
          ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * μ s * ξ s)) :=
  ⟨own _ htH inside, result_05_26_clause_2_hw2_actual_general experiment.toNoise z i j ht0⟩

/-- 05.26 clause 2 (HW3); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (positive trace rates) and a realization z of its constructed run G.
Own conditions: a content j, a trace rate index l and a time t>=0; for the
comparison overlap, pulse height xp, presence slope γ>=0 with c(r)=γr in that
comparison, pulse length 0<ρ<=Δ, constant gain M0>0 and binding β of the
admitted mind. Supplied step: none. Conclusion: the actual trace is exactly
r(t)=e^{-λt}r(0)+λ∫_0^te^{-λ(t-w)}x(w)dw; for rectangular comparison pulses on
[0,ρ] and [Δ,Δ+ρ] from zero traces the forward overlap is
J_forward=γxp²(1-e^{-λρ})²e^{-λ(Δ-ρ)}/λ, the reverse overlap is zero, and the
forward binding advantage M0βJ_forward is positive when γ,xp>0. -/
@[clause "05.26" 2]
theorem result_05_26_clause_2_hw3 (experiment : AdmittedExperiment Ω N n T Λ J) (z : Ω)
    (j : Fin N) (l : Λ) {t : ℝ} (ht : 0 ≤ t) {xp γ ρ Δ M0 : ℝ} (hρ : 0 < ρ) (hρΔ : ρ ≤ Δ) :
    let G := experiment.data.toPhysicalBrownianData.globalData z
    let lr := experiment.data.data.rate l
    mindTrace (G.state t) j l = Real.exp (-lr * t) * mindTrace (G.state 0) j l +
      lr * ∫ w in (0:ℝ)..t, Real.exp (-lr * (t - w)) * mindActivity (G.state w) j ∧
    (∫ w in Δ..(Δ + ρ), γ * rectTrace lr xp 0 ρ w * rectPulse xp Δ ρ w) =
      γ * xp ^ 2 * (1 - Real.exp (-lr * ρ)) ^ 2 * Real.exp (-lr * (Δ - ρ)) / lr ∧
    (∫ w in (0:ℝ)..ρ, γ * rectTrace lr xp Δ ρ w * rectPulse xp 0 ρ w) = 0 ∧
    (0 < γ → xp ≠ 0 → 0 < M0 → 0 < M0 * experiment.data.data.β *
      (γ * xp ^ 2 * (1 - Real.exp (-lr * ρ)) ^ 2 * Real.exp (-lr * (Δ - ρ)) / lr)) :=
  result_05_26_clause_2_hw3_general experiment.toNoise z j l ht hρ hρΔ

/-- 05.26 clause 2 (HW4); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (admitted binding β). Own conditions: the labelled writing
comparison with fixed presences C and activities X over a finite content type,
receiver activity X_i (receiver), fixed drive e_i (input), constant gain M0 and
row damping d_i=βX_i+(1-β)ΣC_jX_j>0 (hd). Supplied step: none. Conclusion: the
zero-start row W_ij(t)=C_j(F_i/d_i)(1-e^{-M0d_it}) satisfies the complete II
comparison derivative in every coordinate, stays proportional to the presence
vector with common factor z_i solving z'=M0(F_i-d_iz), and its limit C_jF_i/d_i
falls as the damping (including associate presence-weighted activity) rises,
for C_jF_i>=0. -/
@[clause "05.26" 2]
theorem result_05_26_clause_2_hw4 (experiment : AdmittedExperiment Ω N n T Λ J)
    {C : Type*} [Fintype C] (presence activity : C → ℝ) (receiver input M0 : ℝ)
    (hd : 0 < experiment.data.data.β * receiver +
      (1 - experiment.data.data.β) * ∑ j, presence j * activity j) :
    let β := experiment.data.data.β
    let forcing := (1 - β) * input + β * receiver
    let decay := β * receiver + (1 - β) * ∑ j, presence j * activity j
    let z := fun t ↦ referenceActivity (M0 * decay) (forcing / decay) 0 t
    (∀ i t, HasDerivAt (fun s ↦ presence i * z s)
      (M0 * writerFactor β (presence i) receiver (input - ∑ j, presence j * z t * activity j)
        (presence i * z t)) t) ∧
    (∀ t, HasDerivAt z (M0 * (forcing - decay * z t)) t) ∧
    (∀ j d', 0 < d' → decay ≤ d' → 0 ≤ presence j * forcing →
      presence j * forcing / d' ≤ presence j * forcing / decay) :=
  result_05_26_clause_2_hw4_general experiment.toNoise presence activity receiver input M0 hd

/-- 05.26 clause 5 (HW10); ORDERS O01, O02. Admission-and-adapter: Ω, T, Λ, J,
experiment (its activity rate ν fixes the pulse survival fraction
γret=(e^{νρ}-1)/(e^{νMΔ}-1) and the initial-wait fraction γwait=e^{-ν(M-1)Δ}).
Own conditions: a set of M>=1 items (hM) visited at spacing Δ>0 (hΔ) with an
attended pulse ρ<=MΔ (hρM), attended target Tatt, start x0, required level
need, and a written floor rising strictly from T0 to T∞ at rate μ>0 (hmu,
hTinc). Supplied step: none. Conclusion: (i) a constant unattended floor T>=0
gives a periodic trough and a last initial wait both at least need exactly when
T>=ϑ_M, the maximum of 0 and each fraction (need-Tatt·γret)/(1-γret),
(need-x0·γwait)/(1-γwait) whose denominator is positive, and a fraction equal to
one (a pulse filling the round, or a single item with no initial wait) instead
requires its original inequality Tatt>=need or x0>=need; (ii) for T0<ϑ<T∞ the
floor equals ϑ exactly at 𝔱(ϑ)=μ⁻¹log((T∞-T0)/(T∞-ϑ)), is below before and above
after; (iii) a threshold at or below T0 is met from the start; (iv) one at or
above T∞ is never met. -/
@[clause "05.26" 5]
theorem result_05_26_clause_5_hw10 (experiment : AdmittedExperiment Ω N n T Λ J)
    {M : ℕ} {Δ ρ Tatt x0 need T0 Tinf mu : ℝ}
    (hM : 1 ≤ M) (hΔ : 0 < Δ) (hρM : ρ ≤ M * Δ) (hmu : 0 < mu) (hTinc : T0 < Tinf) :
    let ν := experiment.data.data.activity.ν
    let γret := (Real.exp (ν * ρ) - 1) / (Real.exp (ν * (M * Δ)) - 1)
    let γwait := Real.exp (-ν * ((M : ℝ) - 1) * Δ)
    (∀ Toff, 0 ≤ Toff →
      (need ≤ periodicTrough ν ρ (M * Δ) Toff Tatt ∧ need ≤ initialWait ν Δ Toff x0 M ↔
        max 0 (max (if γret < 1 then (need - Tatt * γret) / (1 - γret) else 0)
          (if γwait < 1 then (need - x0 * γwait) / (1 - γwait) else 0)) ≤ Toff ∧
        (γret < 1 ∨ need ≤ Tatt) ∧ (γwait < 1 ∨ need ≤ x0))) ∧
    (∀ θ, T0 < θ → θ < Tinf →
      writtenFloor T0 Tinf mu (Real.log ((Tinf - T0) / (Tinf - θ)) / mu) = θ ∧
      (∀ t, t < Real.log ((Tinf - T0) / (Tinf - θ)) / mu → writtenFloor T0 Tinf mu t < θ) ∧
      (∀ t, Real.log ((Tinf - T0) / (Tinf - θ)) / mu < t → θ < writtenFloor T0 Tinf mu t)) ∧
    (∀ θ, θ ≤ T0 → ∀ t, 0 ≤ t → θ ≤ writtenFloor T0 Tinf mu t) ∧
    (∀ θ, Tinf ≤ θ → ∀ t, writtenFloor T0 Tinf mu t < θ) :=
  result_05_26_clause_5_hw10_general experiment.toNoise hM hΔ hρM hmu hTinc

/-- 05.26 clause 5 (HW11--HW14); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (admitted gate g). Own conditions: progress z in [0,1); transformed
off/attended/free inputs and pools affine in z with coefficients
Joff0+Joff1·z, Jatt0+Jatt1·z, P0+P1·z>0, Jfree0+Jfree1·z, Pf0+Pf1·z>0 (hP, hPf);
the return survival fraction γr and a wait survival fraction γw in [0,1)
(hgw); start x0 and
required level need. Supplied step: none. Conclusion: on the branch where both
targets are positive (hpos), the trough requirement is the affine inequality
(HW12, first line); for ϑ0=(need-γw·x0)/(1-γw) the wait requirement is the
second line; on the branch with zero unattended target the trough requirement
is (HW13); and free holding at target J_free/P_free-g>=need is (HW14). -/
@[clause "05.26" 5]
theorem result_05_26_clause_5_hw12 (experiment : AdmittedExperiment Ω N n T Λ J)
    {z Joff0 Joff1 Jatt0 Jatt1 P0 P1 Jfree0 Jfree1 Pf0 Pf1 gr gw x0 need : ℝ}
    (hP : 0 < P0 + P1 * z) (hPf : 0 < Pf0 + Pf1 * z) (hgw : 0 ≤ gw ∧ gw < 1) :
    let g := experiment.data.data.activity.g
    let Toff := (Joff0 + Joff1 * z) / (P0 + P1 * z) - g
    let Tatt := (Jatt0 + Jatt1 * z) / (P0 + P1 * z) - g
    let share := need + g
    let θ0 := (need - gw * x0) / (1 - gw)
    (need ≤ Toff + (Tatt - Toff) * gr ↔
      ((1 - gr) * Joff1 + gr * Jatt1 - share * P1) * z ≥
        share * P0 - (1 - gr) * Joff0 - gr * Jatt0) ∧
    (need ≤ Toff + (x0 - Toff) * gw ↔ (Joff1 - (g + θ0) * P1) * z ≥ (g + θ0) * P0 - Joff0) ∧
    (need ≤ 0 + (Tatt - 0) * gr ↔
      (gr * Jatt1 - (need + gr * g) * P1) * z ≥ (need + gr * g) * P0 - gr * Jatt0) ∧
    (need ≤ (Jfree0 + Jfree1 * z) / (Pf0 + Pf1 * z) - g ↔
      (Jfree1 - share * Pf1) * z ≥ share * Pf0 - Jfree0) :=
  result_05_26_clause_5_hw12_general experiment.toNoise hP hPf hgw

/-- 05.26 clause 5 (HW15); ORDER O01. Admission-and-adapter: none (the
learning progress clock of the comparison). Own conditions: a learning rate
μ>0 (hmu) and a progress threshold z0. Supplied step: none. Conclusion: the
progress 1-e^{-μt} is strictly increasing and below one at every time; for
0<=z0<1 it reaches z0 exactly at t=-μ⁻¹log(1-z0), is below z0 before and at
least z0 from then on; a threshold z0<=0 is met at time zero, and z0>=1 is
never met (an infinite certificate time). -/
@[clause "05.26" 5]
theorem result_05_26_clause_5_hw15 {mu z0 : ℝ} (hmu : 0 < mu) :
    StrictMono (fun t ↦ 1 - Real.exp (-mu * t)) ∧ (∀ t, 1 - Real.exp (-mu * t) < 1) ∧
    (0 ≤ z0 → z0 < 1 →
      1 - Real.exp (-mu * (-(1 / mu) * Real.log (1 - z0))) = z0 ∧
      (∀ t, t < -(1 / mu) * Real.log (1 - z0) → 1 - Real.exp (-mu * t) < z0) ∧
      (∀ t, -(1 / mu) * Real.log (1 - z0) ≤ t → z0 ≤ 1 - Real.exp (-mu * t))) ∧
    (z0 ≤ 0 → z0 ≤ 1 - Real.exp (-mu * 0)) ∧
    (1 ≤ z0 → ∀ t, 1 - Real.exp (-mu * t) < z0) := by
  have hmono : StrictMono (fun t ↦ 1 - Real.exp (-mu * t)) := by
    intro a b hab
    simp only
    have : Real.exp (-mu * b) < Real.exp (-mu * a) := Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  have hlt (t : ℝ) : 1 - Real.exp (-mu * t) < 1 := by linarith [Real.exp_pos (-mu * t)]
  refine ⟨hmono, hlt, ?_, ?_, ?_⟩
  · intro h0 h1
    have hpos : 0 < 1 - z0 := by linarith
    have heq : 1 - Real.exp (-mu * (-(1 / mu) * Real.log (1 - z0))) = z0 := by
      rw [show -mu * (-(1 / mu) * Real.log (1 - z0)) = Real.log (1 - z0) by field_simp,
        Real.exp_log hpos]
      ring
    refine ⟨heq, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [← heq]; exact hmono ht
    · rw [← heq]; exact hmono.monotone ht
  · intro h
    simp only [mul_zero, Real.exp_zero, sub_self]
    exact h
  · intro h t
    linarith [hlt t]

/-- 05.26 clause 5 (HW16); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (admitted gate g). Own conditions: on the branch with zero unattended
target, an attended input Ja0+Ja1·z and pool P0+P1·z affine in progress z, with
positive pool at z=0 and z=1 (hP0, hP1), the maintenance threshold θ=need/γret
for N=K0, an initial attended target strictly above θ (hstart) and a limit at
full progress strictly below it (hend). Supplied step: none. Conclusion: the
attended target falls strictly with progress exactly when Ja1·P0-Ja0·P1<0; the
crossing progress z_down=((g+θ)P0-Ja0)/(Ja1-(g+θ)P1) lies in (0,1), the target
equals θ there, exceeds it before and is below it after. -/
@[clause "05.26" 5]
theorem result_05_26_clause_5_hw16 (experiment : AdmittedExperiment Ω N n T Λ J)
    {Ja0 Ja1 P0 P1 θ : ℝ} (hP0 : 0 < P0) (hP1 : 0 < P0 + P1)
    (hstart : θ < Ja0 / P0 - experiment.data.data.activity.g)
    (hend : (Ja0 + Ja1) / (P0 + P1) - experiment.data.data.activity.g < θ) :
    let g := experiment.data.data.activity.g
    let Tatt := fun z ↦ (Ja0 + Ja1 * z) / (P0 + P1 * z) - g
    let zdown := ((g + θ) * P0 - Ja0) / (Ja1 - (g + θ) * P1)
    ((∀ z1 z2, 0 ≤ z1 → z1 < z2 → z2 ≤ 1 → Tatt z2 < Tatt z1) ↔ Ja1 * P0 - Ja0 * P1 < 0) ∧
    0 < zdown ∧ zdown < 1 ∧ Tatt zdown = θ ∧
    (∀ z, 0 ≤ z → z < zdown → θ < Tatt z) ∧ (∀ z, zdown < z → z ≤ 1 → Tatt z < θ) :=
  result_05_26_clause_5_hw16_general experiment.toNoise hP0 hP1 hstart hend

/-- 05.26 clause 5 (HW17); ORDER O01. Admission-and-adapter: Ω, T, Λ, J,
experiment (admitted rate ν) and a verified continuing reference R of its drift
on horizon H. Own conditions: a content i; a first previsit p with
t1<=p<=t1+Hn (hp1, hp2, hp0); round length Hn>0 with visit length 0<=ρ<=Hn
(hHn, hρ, hρH); K rounds inside the horizon (hK); every phase bounded above,
by Tatt during the item's visits and Toff between them (hvisit, hoff); and
activity at most X+ at the previsit (hstart). Supplied step: none.
Conclusion: after k rounds the reference activity is at most
ℓ++(X+-ℓ+)e^{-νkHn} with ℓ+ the periodic trough of the upper targets; when
ℓ+<need<=X+, after N_loss=1+⌊(νHn)⁻¹log((X+-ℓ+)/(need-ℓ+))⌋ rounds this bound is
below need, so if those rounds fit, the item is below need by t1+(1+N_loss)Hn. -/
@[clause "05.26" 5]
theorem result_05_26_clause_5_hw17 (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {t1 p Hn ρ Toff Tatt Xp need : ℝ} (K : ℕ) (hp1 : t1 ≤ p) (hp2 : p ≤ t1 + Hn) (hp0 : 0 ≤ p)
    (hHn : 0 < Hn) (hρ : 0 ≤ ρ) (hρH : ρ ≤ Hn) (hK : p + K * Hn ≤ H)
    (hvisit : ∀ k : ℕ, k < K → ∀ s ∈ Ioc (p + k * Hn) (p + k * Hn + ρ), R.target i s ≤ Tatt)
    (hoff : ∀ k : ℕ, k < K → ∀ s ∈ Ioc (p + k * Hn + ρ) (p + (k + 1) * Hn), R.target i s ≤ Toff)
    (hstart : R.path.IccExtend H.coe_nonneg p (.inr (.inl i)) ≤ Xp) :
    let ν := experiment.data.data.activity.ν
    let trough := periodicTrough ν ρ Hn Toff Tatt
    (∀ k : ℕ, k ≤ K → R.path.IccExtend H.coe_nonneg (p + k * Hn) (.inr (.inl i)) ≤
      trough + (Xp - trough) * Real.exp (-ν * (k * Hn))) ∧
    (trough < need → need ≤ Xp →
      trough + (Xp - trough) * Real.exp (-ν * ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) /
        (ν * Hn)⌋₊ : ℕ) * Hn)) < need ∧
      ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) / (ν * Hn)⌋₊ : ℕ) ≤ K →
        R.path.IccExtend H.coe_nonneg (p + ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) /
          (ν * Hn)⌋₊ : ℕ) : ℝ) * Hn) (.inr (.inl i)) < need ∧
        p + ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) / (ν * Hn)⌋₊ : ℕ) : ℝ) * Hn ≤
          t1 + (1 + ((1 + ⌊Real.log ((Xp - trough) / (need - trough)) / (ν * Hn)⌋₊ : ℕ) : ℝ)) *
            Hn)) :=
  result_05_26_clause_5_hw17_general experiment.toNoise R i K hp1 hp2 hp0 hHn hρ hρH hK hvisit hoff
    hstart

/-- 05.26 clause 5 (HW17, off interval); ORDER O01. Admission-and-adapter: Ω,
T, Λ, J, experiment (admitted rate ν), a verified continuing reference R of
its drift on horizon H. Own conditions: a content i, an off interval (a,a+D]
inside the horizon (ha, hD) on which the complete target is zero (hzero), and
activity at its start above a positive required level (hneed, habove), with
the crossing inside the interval (hcross). Supplied step: none. Conclusion: the
reference activity reaches need exactly ν⁻¹log(x(a)/need) after a, staying above
before and falling below after, within the interval. -/
@[clause "05.26" 5]
theorem result_05_26_clause_5_hw17_off (experiment : AdmittedExperiment Ω N n T Λ J)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalBrownianData.data H) (i : Fin N)
    {a D need : ℝ} (ha : 0 ≤ a) (hD : a + D ≤ H)
    (hzero : ∀ s ∈ Ioc a (a + D), R.target i s = 0) (hneed : 0 < need)
    (habove : need < R.path.IccExtend H.coe_nonneg a (.inr (.inl i)))
    (hcross : Real.log (R.path.IccExtend H.coe_nonneg a (.inr (.inl i)) / need) /
      experiment.data.data.activity.ν ≤ D) :
    let ν := experiment.data.data.activity.ν
    let xa := R.path.IccExtend H.coe_nonneg a (.inr (.inl i))
    let dstar := Real.log (xa / need) / ν
    R.path.IccExtend H.coe_nonneg (a + dstar) (.inr (.inl i)) = need ∧
    (∀ d, 0 ≤ d → d < dstar → need < R.path.IccExtend H.coe_nonneg (a + d) (.inr (.inl i))) ∧
    (∀ d, dstar < d → d ≤ D → R.path.IccExtend H.coe_nonneg (a + d) (.inr (.inl i)) < need) :=
  result_05_26_clause_5_hw17_off_general experiment.toNoise R i ha hD hzero hneed habove hcross

/-- 05.15 clause 3; ORDER O01. Admission-and-adapter: Ω, T, Λ, J, C (admitted
rate ν; its verified continuing reference and corridor). Own conditions: M>0
selected objects (hM) visited in a balanced cycle, object q first at qΔ with
spacing Δ>0 (hΔ), visit length 0<ρ<=MΔ (hρ, hρM); attended target budget B>=0
during visits (hB, hvisit); a common encoding level xe in every reference start
(hstart) with xe at least need+E (hencode); need+E positive (hneed); the
count from (15.1) evaluated at the raised cutoff need+E at least M (hcount); a
test horizon Hh<=H (hHhH). Supplied step: none. Conclusion: with
probability at least 1-ε every selected object's actual activity stays at least
need throughout [0,Hh]: the raised-cutoff count is a positive-noise lower
certificate. -/
@[clause "05.15" 3]
theorem result_05_15_clause_3 (C : AdmittedLearning Ω N n T Λ J) {M : ℕ}
    (objects : Fin M → Fin N)
    {Δ ρ B xe need Hh : ℝ} (hM : 0 < M) (hΔ : 0 < Δ) (hρ : 0 < ρ) (hρM : ρ ≤ M * Δ) (hB : 0 ≤ B)
    (hHhH : Hh ≤ C.horizon) (hneed : 0 < need + C.run.control.error)
    (hencode : need + C.run.control.error ≤ xe)
    (hcount : M ≤ zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
      (need + C.run.control.error))
    (hstart : ∀ z q, xe ≤ (C.reference z).path.IccExtend C.horizon.coe_nonneg 0
      (.inr (.inl (objects q))))
    (hvisit : ∀ z (q : Fin M) (k : ℕ), ∀ s ∈ Ioc ((q : ℝ) * Δ + k * (M * Δ))
      ((q : ℝ) * Δ + k * (M * Δ) + ρ), s ≤ Hh → B ≤ (C.reference z).target (objects q) s) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ q, ∀ t ∈ Icc 0 Hh,
      need ≤ C.run.coordinate z (.inr (.inl (objects q))) t} :=
  result_05_15_clause_3_general C.toNoise objects hM hΔ hρ hρM hB hHhH hneed hencode hcount hstart
    hvisit

/-- 05.15 clause 6 (the general-noise remainder: clause 3's statement, on the mind's own noise);
ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the mind's own noise (each
experiment an admitted instance whose noise amplitude reads its state, input and focus, C3, with its
ground, world, square-integrable start, the bridge's truncation radius and input clamp, and each
row's loading bound over the truncation): Ω, T, Λ, J, C (admitted rate ν; its verified continuing
reference and corridor). Own conditions: M>0 selected objects (hM) visited in a balanced cycle,
object q first at qΔ with spacing Δ>0 (hΔ), visit length 0<ρ<=MΔ (hρ, hρM); attended target budget
B>=0 during visits (hB, hvisit); a common encoding level xe in every reference start (hstart) with
xe at least need+E (hencode); need+E positive (hneed); the count from (15.1) evaluated at the raised
cutoff need+E at least M (hcount); a test horizon Hh<=H (hHhH). Supplied step: none. Conclusion:
with probability at least 1-ε every selected object's actual activity stays at least need throughout
[0,Hh]: the raised-cutoff count is a positive-noise lower certificate. No input exit (inputExit):
the control's input-exit allowance ε_u is zero, as on the Claim's own box: (14.1)–(14.4) stop on a
coefficient box that bounds the input (e ≤ e_*), and a known uniform input bound gives ε_u = 0
(02.20), so the control's world event has full mass. Each failure allowance eps is then (14.1)'s
budget for that run alone: min{1, Σ over the coordinates whose loading is not identically zero of
2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's source levels and G_c the experiment's
loading bound of row c over the truncation, the stopped bracket V_c = G_c²H. On the corridor's event
of each run the run is the mind's run on its own noise through H (`OnOwnNoise`: the bridge's state,
its noise the instance's amplitude at its own state, input and focus): the truncation contains the
corridor (`Contained`: radius at least B + C, clamp at least U, horizon at least H), so its exit
lies outside that event (`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.15" 6]
theorem result_05_15_clause_3_state (C : StateLearning Ω N n T Λ J) {M : ℕ}
    (objects : Fin M → Fin N)
    {Δ ρ B xe need Hh : ℝ} (hM : 0 < M) (hΔ : 0 < Δ) (hρ : 0 < ρ) (hρM : ρ ≤ M * Δ) (hB : 0 ≤ B)
    (hHhH : Hh ≤ C.horizon) (hneed : 0 < need + C.run.control.error)
    (hencode : need + C.run.control.error ≤ xe)
    (hcount : M ≤ zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
      (need + C.run.control.error))
    (hstart : ∀ z q, xe ≤ (C.reference z).path.IccExtend C.horizon.coe_nonneg 0
      (.inr (.inl (objects q))))
    (hvisit : ∀ z (q : Fin M) (k : ℕ), ∀ s ∈ Ioc ((q : ℝ) * Δ + k * (M * Δ))
      ((q : ℝ) * Δ + k * (M * Δ) + ρ), s ≤ Hh → B ≤ (C.reference z).target (objects q) s)
    (containedC : C.Contained) (inputExitC : C.control.εu = 0) :
    (1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ q, ∀ t ∈ Icc 0 Hh,
      need ≤ C.run.coordinate z (.inr (.inl (objects q))) t}) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨result_05_15_clause_3_general C.toNoise objects hM hΔ hρ hρM hB hHhH hneed hencode hcount
    hstart hvisit, C.onOwnNoise_of_good_of_exit containedC inputExitC⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.10; ORDER 1890, S123 F25. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, experiment. own condition: N, n, A, B, w,
b, r, base, k₁, k₂, P, Q, hAB, hw, hr, hb, hk, hkk, hQ, hactive, hPeq, hQeq. supplied
step: none. For the admitted gate g, assume A+B,w,r,k₁ are nonnegative, b>0, k₁<k₂, Q>b
and the associate activity at Q is positive, with P and Q satisfying the two displayed
full-pool identities. Then P<Q; only Q needs the explicit above-gain condition, and
stability, branch identification and holding performance are separate. The old unused
markers _hP remain omitted; their properties are not inferred. -/
@[clause "05.10" 1]
theorem result_05_10_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {A B w b r base k₁ k₂ P Q : ℝ}
    (hAB : 0 ≤ A + B)
    (hw : 0 ≤ w)
    (hr : 0 ≤ r)
    (hb : 0 < b)
    (hk : 0 ≤ k₁)
    (hkk : k₁ < k₂)
    (hQ : b < Q)
    (hactive : 0 < overlapAssociate A B (experiment.data.data.activity.g) w b Q)
    (hPeq : P = base + r * w * overlapItems A B (experiment.data.data.activity.g) P +
      b * k₁ * overlapAssociate A B (experiment.data.data.activity.g) w b P)
    (hQeq : Q = base + r * w * overlapItems A B (experiment.data.data.activity.g) Q +
      b * k₂ * overlapAssociate A B (experiment.data.data.activity.g) w b Q) :
    P < Q :=
  result_05_10_reference_general experiment.toNoise hAB hw hr hb hk hkk hQ hactive hPeq hQeq

/-- 05.14; ORDER 1890, S123 F26. admission-and-adapter: none. own condition: N, held, row,
timely, guess. supplied step: none. For arbitrary real total, held, row, timely and guess
values, the difference between the two displayed reference formulas is exactly
(1−guess)(total−held)timely/row, with zero division interpreted as zero in Lean. This
identity alone proves no advantage; probability ranges, exchangeability and identification
with the lab's reports are separate. -/
@[clause "05.14"]
theorem result_05_14_reference (N held row timely guess : ℝ) :
    (N * guess + (1 - guess) * (held + (N - held) * timely / row)) -
      (N * guess + (1 - guess) * held) =
      (1 - guess) * (N - held) * timely / row := by
  exact partial_report_gap (N := N) (held := held) (row := row) (timely := timely) (guess :=
    guess)

/-- 05.15; ORDER 1890, S123 F27. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, experiment. own condition: N, n, ρ, Δ,
off, att, start, need, N, hρ, hΔ, hN, ho, ha, hs. supplied step: none. With a positive
adjustment rate, pulse length, spacing and integer N, off<need≤start and att≥off, N fits
the reference floor count exactly when both the periodic trough and initial-wait value
meet need. The off=0 specialization supplies 05.15's fixed-reference count; the
unattended-target extension belongs to 05.26, and this theorem proves no native schedule
or live learning outcome. -/
@[clause "05.15" 1]
theorem result_05_15_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {ρ Δ off att start need : ℝ}
    {N : ℕ}
    (hρ : 0 < ρ)
    (hΔ : 0 < Δ)
    (hN : 0 < N)
    (ho : off < need)
    (ha : off ≤ att)
    (hs : need ≤ start) :
    N ≤ supportedCount (experiment.data.data.activity.ν) ρ Δ off att start need ↔
      need ≤ periodicTrough (experiment.data.data.activity.ν) ρ ((N : ℝ) * Δ) off att ∧
      need ≤ initialWait (experiment.data.data.activity.ν) Δ off start N :=
  result_05_15_reference_general experiment.toNoise hρ hΔ hN ho ha hs

/-- 05.16; ORDER 1889. admission-and-adapter: none. own condition: I, P, held, pieces, hd.
supplied step: none. 05.16 (16.2): disjoint retained configurations cover the sum of their
piece-location cardinalities. This is the combinatorial decoding count; recognition,
maintenance and distinct correct placement acts are not assumed to follow merely from naming
a configuration.  This is general reference algebra. Admission/ground/world/start would be
unused; the record states the missing admitted-specific reference identification. -/
@[clause "05.16" 2]
theorem result_05_16_reference {I P : Type*}
    [DecidableEq P]
    (held : Finset I)
    (pieces : I → Finset P)
    (hd : Set.PairwiseDisjoint (↑held) pieces) :
    (held.biUnion pieces).card = ∑ i ∈ held, (pieces i).card := by
  exact configuration_union_card (I := I) (P := P) (held := held) (pieces := pieces) (hd := hd)

/-- 05.16; ORDER 1890, R178. Admission-and-adapter: none. Own conditions: finite
content, report-slot and piece index sizes N,m,p, a piece-to-content code, a report vector
v, and injectivity of that code. Supplied steps: none. With distinct labels for distinct
piece indices, placedCount equals the number of distinct piece labels reported at least
once. Without injectivity the indexed sum can count one label more than once. Even with
injectivity this identity does not construct decoding or certify distinct physical
placement acts, correct locations, or acquisition; those identifications remain outside
the numbered live theorems. -/
@[clause "05.16"]
theorem result_05_16_reference_injective_coding {N m p : ℕ}
    (piece : Fin p → Fin N) (v : Fin m → Fin N ⊕ Unit)
    (coding : Function.Injective piece) :
    placedCount piece v =
      (((Finset.univ.filter (fun q ↦ reported v (piece q))).image piece).card : ℝ) := by
  rw [Finset.card_image_of_injective _ coding]
  simp [placedCount]

/-- 05.17; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: durable, available. supplied step: none. 05.17 (17.5): union with
a deterministic transient-availability event gives b+(1-b)F for durable-route probability b
and indicator F. No independence of different words or their durable routes is required.
Native recall guards must establish this union as the actual reference correct-report event. -/
@[clause "05.17" 3]
theorem result_05_17_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    (durable : Set Ω)
    (available : Prop) :
    (experiment.data.μ).real (durable ∪ {_z : Ω | available}) =
      (experiment.data.μ).real durable + (1 - (experiment.data.μ).real durable) * (if available
        then 1 else 0) :=
  result_05_17_reference_general experiment.toNoise durable available

/-- 05.18; ORDER 1890, S123 F28. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, experiment. own condition: N, n, P, base,
V, N, r, w, b, k, hP, hPb, heq. supplied step: none. For arbitrary real coefficients,
including N, require P≠0 and P−b≠0 and the displayed rational pool identity; clearing
those denominators gives the displayed cubic with the admitted gate. Identifying N as an
item count and the identity as the entry's active/inactive equilibrium branch remains
separate, as do roots, stability and probe performance. -/
@[clause "05.18"]
theorem result_05_18_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    (P base V N r w b k : ℝ)
    (hP : P ≠ 0)
    (hPb : P - b ≠ 0)
    (heq : P = base + V + r * w * (V / P - N * (experiment.data.data.activity.g)) +
      b * k * ((w * (V / P - N * (experiment.data.data.activity.g)) -
        (experiment.data.data.activity.g) * P) / (P - b))) :
    let c := base + V - N * r * w * (experiment.data.data.activity.g)
    P ^ 3 + (-b - c + b * k * (experiment.data.data.activity.g)) * P ^ 2 +
      (b * c - r * w * V + N * b * k * w * (experiment.data.data.activity.g)) * P + b * w * V * (r
        - k) = 0 :=
  result_05_18_reference_general experiment.toNoise P base V N r w b k hP hPb heq

/-- 05.21; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: highSurprise, lowSurprise, decay, target, start, t. supplied
step: none. 05.21: the difference between two constant-gain writing references is the
remaining distance to their common equilibrium times an exponential difference. Both
references start at the same value; this is not a noisy identity. -/
@[clause "05.21"]
theorem result_05_21_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    (highSurprise lowSurprise : T → Fin n → ℝ)
    (decay target start t : ℝ) :
    referenceActivity ((experiment.data.data.gain highSurprise) * decay) target start t -
      referenceActivity ((experiment.data.data.gain lowSurprise) * decay) target start t =
    (target - start) * (Real.exp (-(experiment.data.data.gain lowSurprise) * decay * t) - Real.exp
      (-(experiment.data.data.gain highSurprise) * decay * t)) :=
  result_05_21_reference_general experiment.toNoise highSurprise lowSurprise decay target start t

/-- 05.23; ORDER 1890, S123 F29. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, experiment, I. own condition: N, n,
details, original, low, high, advantage, hm, hd. supplied step: none. For a finite family
of measurable original-detail events all having the same stated marginal equal to the
clipped affine expression, the expected number of original details equals the family size
times that number, without independence. Calling that expression the uniform
alternative-support cumulative distribution requires ordered endpoints and its preparation
distribution; identifying these events with consistent native reports is separate. -/
@[clause "05.23"]
theorem result_05_23_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {I : Type*}
    (details : Finset I)
    (original : I → Set Ω)
    (low high advantage : ℝ)
    (hm : ∀ i ∈ details, MeasurableSet (original i))
    (hd : ∀ i ∈ details, (experiment.data.μ).real (original i) = detailCDF low high advantage) :
    (∫ z, ∑ i ∈ details, (original i).indicator (fun _ ↦ (1 : ℝ)) z ∂(experiment.data.μ)) =
      (details.card : ℝ) * detailCDF low high advantage :=
  result_05_23_reference_general experiment.toNoise details original low high advantage hm hd

/-- 05.25; ORDER 1889. admission-and-adapter: none. own condition: J, R, Y, link, U, load, hJ,
hR, hY, hpool. supplied step: none. 05.25: with positive baseline numerator, remaining pool
and cue activity, and a positive changed pool, the new pool share helps exactly when the cue
link exceeds the printed full-pool threshold. For clipped targets the paper additionally
requires both targets active; this theorem states the underlying share comparison.  This is
general reference algebra. Admission/ground/world/start would be unused; the record states
the missing admitted-specific reference identification. -/
@[clause "05.25" 2]
theorem result_05_25_reference {J R Y link U load : ℝ}
    (hJ : 0 < J)
    (hR : 0 < R)
    (hY : 0 < Y)
    (hpool : 0 < J + R + Y * link + U + load) :
    J / (J + R) < (J + Y * link + U) / (J + R + Y * link + U + load) ↔
      (J * load / R - U) / Y < link := by
  exact reinstatement_threshold (J := J) (R := R) (Y := Y) (link := link) (U := U) (load := load)
    (hJ := hJ) (hR := hR) (hY := hY) (hpool := hpool)

/-- 05.26; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
experiment. own condition: ρ, Δ, off, att, start, need, N, hρ, hΔ, hN, ho, ha, hs. supplied
step: none. 05.26. For positive rate, visit length, visit spacing and integer N, with
unattended target below need, attended target no lower than the unattended target, and start
at least need, N fits the floor count exactly when every iterate of the displayed last-item
previsit recurrence meets need. This connects 05.26's logarithms to reference rounds without
constructing a native schedule. -/
@[clause "05.26" 4]
theorem result_05_26_reference (experiment : AdmittedExperiment Ω N n T Λ J)
    {ρ Δ off att start need : ℝ}
    {N : ℕ}
    (hρ : 0 < ρ)
    (hΔ : 0 < Δ)
    (hN : 0 < N)
    (ho : off < need)
    (ha : off ≤ att)
    (hs : need ≤ start) :
    N ≤ supportedCount (experiment.data.data.activity.ν) ρ Δ off att start need ↔
      ∀ k, need ≤ roundActivity (periodicTrough (experiment.data.data.activity.ν) ρ ((N : ℝ) * Δ)
        off att)
        (initialWait (experiment.data.data.activity.ν) Δ off start N) (1 / Real.exp
          ((experiment.data.data.activity.ν) * ((N : ℝ) * Δ))) k :=
  result_05_26_reference_general experiment.toNoise hρ hΔ hN ho ha hs

/-- 05.10; ORDER 1890, S123 F30. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, items, a, b,
window, d, prepared. supplied step: fourPointPreparation,
blankTeachingOverlapHoldingCalibration. For a prepared event of mass 1−d/4, d∈{0,1,2,3},
an interval contained in the horizon and supplied whole-set holding margins, the actual
holding probability differs from that mass by at most ε. The event mass is the preparation
condition and the native holding calibration remains supplied; constructing the book's
four-amplitude preparation and from-blank learning is separate. -/
@[clause "05.10" 3 if fourPointPreparation blankTeachingOverlapHoldingCalibration]
theorem result_05_10_live (C : AdmittedLearning Ω N n T Λ J)
    (items : Finset (Fin N))
    {a b : ℝ}
    (window : Icc a b ⊆ Icc 0 (C.run.horizon : ℝ))
    (d : Fin 4)
    (prepared : Set Ω)
    (fourPointPreparation : C.run.data.μ.real prepared = 1-(d.val : ℝ)/4)
    (blankTeachingOverlapHoldingCalibration : HoldingMargins C.run items a b prepared) :
    |C.run.data.μ.real {z | C.run.holds items a b z}-(1-(d.val : ℝ)/4)| ≤ C.run.control.failure :=
  result_05_10_live_general C.toNoise items window d prepared fourPointPreparation
    blankTeachingOverlapHoldingCalibration

/-- 05.14; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C. own condition: r, P, total, truth. supplied step: timelySelectionAndGuessCalibration.
05.14 (14.5)--(14.7) finite clause: native row-extrapolated reports agree with their
prepared reference code except with probability epsilon. timelySelectionAndGuessCalibration
names the missing no-reset decay, protected-set maintenance, actual cue/selection/release
and matched guess score margins. Exchangeability is not needed for this finite agreement. -/
@[clause "05.14" if timelySelectionAndGuessCalibration]
theorem result_05_14_live (C : AdmittedLearning Ω N n T Λ J)
    {r : ℕ}
    (P : ReportPlan C.run r)
    (total : ℝ)
    (truth : Ω → Fin r → Fin N)
    (timelySelectionAndGuessCalibration : P.Margins) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      P.read (rowRead total truth) z = P.predicted (rowRead total truth) z} :=
  result_05_14_live_general C.toNoise P total truth timelySelectionAndGuessCalibration

/-- 05.14; ORDER 1890, S123 F31. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, r, hr, P, total,
held, guess, delay, latency, spacing, deadline, hN, truth, actualUI, referenceUI. supplied
step: timelySelectionAndGuessCalibration, exchangeableRowReferenceMean. For a positive row
size and nonnegative total, assume both actual and reference row-extrapolated scores have
finite absolute expectations, the named native report margins and the supplied reference
mean equal to the guessing-plus-protected-and-timely floor formula. The actual expected
score differs from that formula by at most total·ε; exchangeability and guessing-policy
identification remain supplied. -/
@[clause "05.14" 3 if timelySelectionAndGuessCalibration exchangeableRowReferenceMean]
theorem result_05_14_live_mean (C : AdmittedLearning Ω N n T Λ J)
    {r : ℕ}
    (hr : 0 < r)
    (P : ReportPlan C.run r)
    {total held guess delay latency spacing deadline : ℝ}
    (hN : 0 ≤ total)
    (truth : Ω → Fin r → Fin N)
    (actualUI : Integrable (P.read (rowRead total truth)) C.run.data.μ)
    (referenceUI : Integrable (P.predicted (rowRead total truth)) C.run.data.μ)
    (timelySelectionAndGuessCalibration : P.Margins)
    (exchangeableRowReferenceMean : (∫ z, P.predicted (rowRead total truth) z ∂C.run.data.μ) =
      total*guess+(1-guess)*(held+(total-held)*
        (min r (periodicReportCount (delay+latency) spacing deadline) : ℝ)/r)) :
    |(∫ z, P.read (rowRead total truth) z ∂C.run.data.μ)-
      (total*guess+(1-guess)*(held+(total-held)*
        (min r (periodicReportCount (delay+latency) spacing deadline) : ℝ)/r))| ≤
      total*C.run.control.failure :=
  result_05_14_live_mean_general C.toNoise hr P hN truth actualUI referenceUI
    timelySelectionAndGuessCalibration exchangeableRowReferenceMean

/-- 05.14; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C. own condition: r, total, hr, row, whole, rowTruth, wholeTruth, held, guess, first,
spacing, deadline, sourceMargin, rowUI, wholeUI, referenceRowUI, referenceWholeUI. supplied
step: timelySelectionAndWholeReportCalibration, exchangeableReferenceMeans. 05.14
(14.6)--(14.7) actual row-versus-whole MEAN order. The finite label-agreement statement is
live_05_14. Here actual/reference UI for both reads is explicit. exchangeableReferenceMeans
names the missing matched guessing/exchangeability identification of BOTH reference means;
timelySelectionAndWholeReportCalibration supplies both native report margins. The printed
reference advantage must exceed 2N epsilon on this common run. -/
@[clause "05.14" 5 if timelySelectionAndWholeReportCalibration exchangeableReferenceMeans]
theorem result_05_14_live_order (C : AdmittedLearning Ω N n T Λ J)
    {r total : ℕ}
    (hr : 0 < r)
    (row : ReportPlan C.run r)
    (whole : ReportPlan C.run total)
    (rowTruth : Ω → Fin r → Fin N)
    (wholeTruth : Ω → Fin total → Fin N)
    (held guess first spacing deadline : ℝ)
    (sourceMargin : 2*(total : ℝ)*C.run.control.failure <
      (1-guess)*(total-held)*(min r (periodicReportCount first spacing deadline) : ℝ)/r)
    (rowUI : Integrable (row.read (rowRead total rowTruth)) C.run.data.μ)
    (wholeUI : Integrable (whole.read (fun z v ↦ correctCount (wholeTruth z) v)) C.run.data.μ)
    (referenceRowUI : Integrable (row.predicted (rowRead total rowTruth)) C.run.data.μ)
    (referenceWholeUI :
      Integrable (whole.predicted (fun z v ↦ correctCount (wholeTruth z) v)) C.run.data.μ)
    (timelySelectionAndWholeReportCalibration : row.Margins ∧ whole.Margins)
    (exchangeableReferenceMeans :
      (∫ z, row.predicted (rowRead total rowTruth) z ∂C.run.data.μ) =
        total*guess+(1-guess)*(held+(total-held)*
          (min r (periodicReportCount first spacing deadline) : ℝ)/r) ∧
      (∫ z, whole.predicted (fun z v ↦ correctCount (wholeTruth z) v) z ∂C.run.data.μ) =
        total*guess+(1-guess)*held) :
    (∫ z, whole.read (fun z v ↦ correctCount (wholeTruth z) v) z ∂C.run.data.μ) <
      (∫ z, row.read (rowRead total rowTruth) z ∂C.run.data.μ) :=
  result_05_14_live_order_general C.toNoise hr row whole rowTruth wholeTruth held guess first
    spacing deadline sourceMargin rowUI wholeUI referenceRowUI referenceWholeUI
    timelySelectionAndWholeReportCalibration exchangeableReferenceMeans

/-- 05.15; ORDER 1890, S123 F32. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, P, answer, size,
ν, rho, spacing, att, encoded, need. supplied step: balancedMaintenanceProbeCalibration,
uniformChangedLocationLaw. Given a one-slot native report plan, its supplied report
margins and the supplied reference correct-answer probability, actual correctness
probability is within ε of 1/2+min(size,K)/(2size), with K the floor computed from the
supplied parameters at need plus state error. Lean assigns zero to the quotient at size=0;
positive set size, balanced maintenance and identification of those scalar parameters with
the book's resource conditions are separate. -/
@[clause "05.15" 4 if balancedMaintenanceProbeCalibration uniformChangedLocationLaw]
theorem result_05_15_live (C : AdmittedLearning Ω N n T Λ J)
    (P : ReportPlan C.run 1)
    (answer : Ω → Fin N)
    (size : ℕ)
    (ν rho spacing att encoded need : ℝ)
    (balancedMaintenanceProbeCalibration : P.Margins)
    (uniformChangedLocationLaw : C.run.data.μ.real {z | P.label z 0 = .inl (answer z)} =
      1/2+(min size (zeroFloorCount ν rho spacing att encoded (need+C.run.control.error)) : ℝ)/
        (2*size)) :
    |C.run.data.μ.real {z | P.observed z 0 = .inl (answer z)}-
      (1/2+(min size (zeroFloorCount ν rho spacing att encoded (need+C.run.control.error)) : ℝ)/
        (2*size))| ≤ C.run.control.failure :=
  result_05_15_live_general C.toNoise P answer size ν rho spacing att encoded need
    balancedMaintenanceProbeCalibration uniformChangedLocationLaw

/-- 05.16; ORDER 1890, S123 F33. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, m, p, P, piece,
unionCount. supplied step: configurationDecoderMaintenanceCalibration,
decodedUnionIdentification. Given supplied native report margins and identification of the
reference score with unionCount, the number of piece indices whose assigned label appears
in the actual reports equals unionCount with probability at least 1−ε. Several indices may
share a label; identifying this score with distinct correct piece placements requires the
additional coding and decoder conditions of 05.16. The old unused markers _coding remain
omitted; their properties are not inferred. -/
@[clause "05.16" if configurationDecoderMaintenanceCalibration decodedUnionIdentification]
theorem result_05_16_live (C : AdmittedLearning Ω N n T Λ J)
    {m p : ℕ}
    (P : ReportPlan C.run m)
    (piece : Fin p → Fin N)
    (unionCount : Ω → ℝ)
    (configurationDecoderMaintenanceCalibration : P.Margins)
    (decodedUnionIdentification : ∀ z, placedCount piece (P.label z) = unionCount z) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      P.read (fun _ v ↦ placedCount piece v) z = unionCount z} :=
  result_05_16_live_general C.toNoise P piece unionCount configurationDecoderMaintenanceCalibration
    decodedUnionIdentification

/-- 05.16; ORDER 1890, S123 F34. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, m, p, P, piece,
unionCount, actualUI, referenceUI. supplied step:
configurationDecoderMaintenanceCalibration, decodedUnionIdentification. With the supplied
report margins and reference union-score identity, and finite absolute expectations of
both actual indexed-label score and unionCount, the absolute difference of their
expectations is at most the number of piece indices times ε. Colliding labels can credit
several indices for one report; the entry's distinct-placement interpretation remains a
separate coding and decoder condition. The old unused markers _coding remain omitted;
their properties are not inferred. -/
@[clause "05.16" if configurationDecoderMaintenanceCalibration decodedUnionIdentification]
theorem result_05_16_live_mean (C : AdmittedLearning Ω N n T Λ J)
    {m p : ℕ}
    (P : ReportPlan C.run m)
    (piece : Fin p → Fin N)
    (unionCount : Ω → ℝ)
    (actualUI : Integrable (P.read (fun _ v ↦ placedCount piece v)) C.run.data.μ)
    (referenceUI : Integrable unionCount C.run.data.μ)
    (configurationDecoderMaintenanceCalibration : P.Margins)
    (decodedUnionIdentification : ∀ z, placedCount piece (P.label z) = unionCount z) :
    |(∫ z, P.read (fun _ v ↦ placedCount piece v) z ∂C.run.data.μ)-
      (∫ z, unionCount z ∂C.run.data.μ)| ≤ (p : ℝ)*C.run.control.failure :=
  result_05_16_live_mean_general C.toNoise P piece unionCount actualUI referenceUI
    configurationDecoderMaintenanceCalibration decodedUnionIdentification

/-- 05.17; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C. own condition: m, P, word, durable, b, ν, target, encoding, wait, need. supplied step:
countingWordRecallCalibration, durableLaw, durableTransientReference. 05.17 (17.2)--(17.5):
the probability of an actual native word report is within epsilon of b+(1-b)F for the source
serial-decay availability F. countingWordRecallCalibration is the missing complete zero-
target, no-refresh and durable/transient native report-margin proof.
durableTransientReference identifies the reference route union, and durableLaw supplies its
preparation marginal. No inter-word independence, activity clamp, reset or empirical guess
distribution is manufactured. -/
@[clause "05.17" 4 if countingWordRecallCalibration durableLaw durableTransientReference]
theorem result_05_17_live (C : AdmittedLearning Ω N n T Λ J)
    {m : ℕ}
    (P : ReportPlan C.run m)
    (word : Fin N)
    (durable : Set Ω)
    (b ν target encoding wait need : ℝ)
    (countingWordRecallCalibration : P.Margins)
    (durableLaw : C.run.data.μ.real durable = b)
    (durableTransientReference : ∀ z, reported (P.label z) word ↔ z ∈ durable ∨
      need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*wait)) :
    |C.run.data.μ.real {z | reported (P.observed z) word}-
      (b+(1-b)*(if need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*wait)
        then 1 else 0))| ≤ C.run.control.failure :=
  result_05_17_live_general C.toNoise P word durable b ν target encoding wait need
    countingWordRecallCalibration durableLaw durableTransientReference

/-- 05.18; ORDER 1890, S123 F35. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, P, answer, tested,
input, need, pool, gate. supplied step: stableOverlapProbeCalibration,
balancedProbeReferenceLaw. Given supplied report margins and a reference correct-answer
probability equal to the displayed tested-score formula, actual correctness probability
differs from that formula by at most ε. The tested set, pool and gate are supplied values,
and Lean assigns zero to zero-denominator quotients; nonempty tests and their
identification with the settled full-pool availability branch are separate conditions for
the lab interpretation. -/
@[clause "05.18" 4 if stableOverlapProbeCalibration balancedProbeReferenceLaw]
theorem result_05_18_live (C : AdmittedLearning Ω N n T Λ J)
    (P : ReportPlan C.run 1)
    (answer : Ω → Fin N)
    (tested : Finset (Fin N))
    (input need : Fin N → ℝ)
    (pool gate : ℝ)
    (stableOverlapProbeCalibration : P.Margins)
    (balancedProbeReferenceLaw : C.run.data.μ.real {z | P.label z 0 = .inl (answer z)} =
      1/2+((tested.filter (fun i ↦ need i ≤ input i/pool-gate)).card : ℝ)/(2*tested.card)) :
    |C.run.data.μ.real {z | P.observed z 0 = .inl (answer z)}-
      (1/2+((tested.filter (fun i ↦ need i ≤ input i/pool-gate)).card : ℝ)/
        (2*tested.card))| ≤ C.run.control.failure :=
  result_05_18_live_general C.toNoise P answer tested input need pool gate
    stableOverlapProbeCalibration balancedProbeReferenceLaw

/-- 05.21; ORDER 1890, S123 F36. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, high, low, t,
initial, equilibrium, mH, mL, rate, duration, eH, eL, ht. supplied step:
gainEpisodeAndRetentionCalibration. At a time in the horizon, suppose the supplied
reference-coordinate difference is at least D−eH−eL, where D is the displayed
constant-gain exponential expression. With probability at least 1−ε the actual difference
is at least D−eH−eL−2 times the state error; these are arbitrary designated coordinates,
and signed relation/episode/retention identification remains supplied. -/
@[clause "05.21" if gainEpisodeAndRetentionCalibration]
theorem result_05_21_live (C : AdmittedLearning Ω N n T Λ J)
    (high low : CoordinateIndex (Fin N) n T Λ)
    {t initial equilibrium mH mL rate duration eH eL : ℝ}
    (ht : t ∈ Icc 0 (C.run.horizon : ℝ))
    (gainEpisodeAndRetentionCalibration : ∀ z ∈ C.run.good,
      (equilibrium-initial)*(Real.exp (-mL*rate*duration)-Real.exp (-mH*rate*duration))-eH-eL ≤
        C.run.refCoordinate z high t-C.run.refCoordinate z low t) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      (equilibrium-initial)*(Real.exp (-mL*rate*duration)-Real.exp (-mH*rate*duration))-
        eH-eL-2*C.run.control.error ≤ C.run.coordinate z high t-C.run.coordinate z low t} :=
  result_05_21_live_general C.toNoise high low ht gainEpisodeAndRetentionCalibration

/-- 05.23; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C. own condition: d, P, K, advantage, width. supplied step: replacementReadCalibration.
05.23 (23.5) finite clause: simultaneously, every detail outside its declared replacement
uncertainty band follows its reference native label, except with corridor probability
epsilon. replacementReadCalibration names the missing full-II decay, competing-output
difference, lower-start and all- rival native-margin derivation. Uncertain details are left
uncertain here. -/
@[clause "05.23" if replacementReadCalibration]
theorem result_05_23_live (C : AdmittedLearning Ω N n T Λ J)
    {d : ℕ}
    (P : Fin d → ReportPlan C.run 1)
    (K : Fin d → Ω → ℝ)
    (advantage width : ℝ)
    (replacementReadCalibration : ∀ j z, z ∈ C.run.good →
      ¬(|K j z-advantage| ≤ width) → (P j).MarginsAt z) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z | ∀ j,
      ¬(|K j z-advantage| ≤ width) → (P j).observed z = (P j).label z} :=
  result_05_23_live_general C.toNoise P K advantage width replacementReadCalibration

/-- 05.23; ORDER 1890, S123 F37. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, d, P, original, K,
w0, gamma, delay, width, density, BC, F, hBC, actualUI. supplied step: referenceCutoff,
replacementLaw, replacementDensityBandCalibration, replacementReadCalibration. With BC≥d,
integrable original-report indicators, the supplied reference cutoff and preparation
marginals, band masses at most 2·density·width, and supplied report margins outside the
bands, the expected actual number of original-detail reports differs from d·F(w0
exp(−gamma·delay)) by at most 2d·density·width+BC·ε. This is an expectation bound, with no
detail independence or per-trial count bound, and all named distribution and read steps
remain supplied. ORDER 1890 hypothesis review: referenceCutoff: supplied step (R178:
output/cutoff identification is derived, not an own condition.). -/
@[clause "05.23" 2 if referenceCutoff replacementLaw replacementDensityBandCalibration
  replacementReadCalibration]
theorem result_05_23_live_mean (C : AdmittedLearning Ω N n T Λ J)
    {d : ℕ}
    (P : Fin d → ReportPlan C.run 1)
    (original : Fin d → Fin N)
    (K : Fin d → Ω → ℝ)
    (w0 gamma delay width density BC : ℝ)
    (F : ℝ → ℝ)
    (hBC : (d : ℝ) ≤ BC)
    (referenceCutoff : ∀ j z, (P j).label z 0 = .inl (original j) ↔
      K j z ≤ w0*Real.exp (-gamma*delay))
    (actualUI : ∀ j, Integrable
      ({z | (P j).observed z 0 = .inl (original j)}.indicator (fun _ ↦ (1 : ℝ))) C.run.data.μ)
    (replacementLaw : ∀ j, Measurable (K j) ∧
      C.run.data.μ.real {z | K j z ≤ w0*Real.exp (-gamma*delay)} = F (w0*Real.exp (-gamma*delay)))
    (replacementDensityBandCalibration : ∀ j,
      C.run.data.μ.real {z | |K j z-w0*Real.exp (-gamma*delay)| ≤ width} ≤ 2*density*width)
    (replacementReadCalibration : ∀ j z, z ∈ C.run.good →
      ¬(|K j z-w0*Real.exp (-gamma*delay)| ≤ width) → (P j).MarginsAt z) :
    |(∫ z, nativeDetailCount C.run P original z ∂C.run.data.μ)-
      (d : ℝ)*F (w0*Real.exp (-gamma*delay))| ≤
      2*(d : ℝ)*density*width+BC*C.run.control.failure :=
  result_05_23_live_mean_general C.toNoise P original K w0 gamma delay width density BC F hBC
    referenceCutoff actualUI replacementLaw replacementDensityBandCalibration
    replacementReadCalibration

/-- 05.25; ORDER 1890, S123 F38. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, C. own condition: N, n, link, rate, K, c,
noise, t, hr, needPositive, reachable, clock, ht. supplied step:
fullRowCoefficientCutoffCalibration. For a designated state coordinate, positive rate,
0<c+noise+state error<K and a time in the horizon strictly after the displayed logarithmic
clock, the supplied reference lower envelope implies the actual coordinate exceeds c with
probability at least 1−ε. The full-II envelope remains supplied; identifying this
coordinate and c with the useful link and complete-pool cutoff, or proving target benefit,
is separate. -/
@[clause "05.25" 4 if fullRowCoefficientCutoffCalibration]
theorem result_05_25_live (C : AdmittedLearning Ω N n T Λ J)
    (link : CoordinateIndex (Fin N) n T Λ)
    {rate K c noise t : ℝ}
    (hr : 0 < rate)
    (needPositive : 0 < c+noise+C.run.control.error)
    (reachable : c+noise+C.run.control.error < K)
    (clock : passageTime rate K 0 (c+noise+C.run.control.error) < t)
    (ht : t ∈ Icc 0 (C.run.horizon : ℝ))
    (fullRowCoefficientCutoffCalibration : ∀ z ∈ C.run.good,
      K*(1-Real.exp (-rate*t))-noise ≤ C.run.refCoordinate z link t) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z | c < C.run.coordinate z link t} :=
  result_05_25_live_general C.toNoise link hr needPositive reachable clock ht
    fullRowCoefficientCutoffCalibration

/-- 05.25; ORDER 1890, S123 F39. Admitted bundles contain the instance, admission, constant
amplitudes, completed independent Brownian probability ground, constructed strict-past
world and physical start. Frozen/learning bundles add their verified reference, horizon
and control. admission-and-adapter: Ω, T, Λ, J, joint, single. own condition: N, n, i,
link, tJ, tS, J0, R, Y, U, load, rate, K, c, noise, gate, hr, hp, hK, clock. supplied
step: fullRowCoefficientCutoffCalibration, completePoolCoefficientIdentification. Given
the positive-rate, charged-clock conditions and supplied full-row reference envelope,
positive pool coefficients, cutoff bound and identities for both actual targets, joint's
target for i at tJ strictly exceeds single's at tS with probability at least 1−ε_joint
under joint's measure. The times and measures need not coincide; both coefficient
identifications remain supplied and this proves a target comparison, not an activity or
recall gain. The old unused markers _sameTime remain omitted; their properties are not
inferred. -/
@[clause "05.25" 4 if fullRowCoefficientCutoffCalibration completePoolCoefficientIdentification]
theorem result_05_25_live_target (joint single : AdmittedLearning Ω N n T Λ J)
    (i : Fin N)
    (link : CoordinateIndex (Fin N) n T Λ)
    (tJ : HorizonTime (joint.run.horizon : ℝ))
    (tS : HorizonTime (single.run.horizon : ℝ))
    (J0 R Y U load : Ω → ℝ)
    {rate K c noise gate : ℝ}
    (hr : 0 < rate)
    (hp : 0 < c+noise+joint.run.control.error)
    (hK : c+noise+joint.run.control.error < K)
    (clock : passageTime rate K 0 (c+noise+joint.run.control.error) < tJ)
    (fullRowCoefficientCutoffCalibration : ∀ z ∈ joint.run.good,
      K*(1-Real.exp (-rate*tJ))-noise ≤ joint.run.refCoordinate z link tJ)
    (completePoolCoefficientIdentification : ∀ z ∈ joint.run.good,
      let ell := joint.run.coordinate z link tJ
      0 < J0 z ∧ 0 < R z ∧ 0 < Y z ∧ 0 < J0 z+R z+Y z*ell+U z+load z ∧
      (J0 z*load z/R z-U z)/Y z ≤ c ∧
      learningRunTarget single.run i tS z = J0 z/(J0 z+R z)-gate ∧
      learningRunTarget joint.run i tJ z = (J0 z+Y z*ell+U z)/(J0 z+R z+Y z*ell+U z+load z)-gate) :
    1-joint.run.control.failure ≤ joint.run.data.μ.real {z |
      learningRunTarget single.run i tS z < learningRunTarget joint.run i tJ z} :=
  result_05_25_live_target_general joint.toNoise single.toNoise i link tJ tS J0 R Y U load hr hp hK
    clock fullRowCoefficientCutoffCalibration completePoolCoefficientIdentification

/-- 05.26; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C. own condition: need, a, b, window. supplied step: none. 05.26 HW20: the actual interval
holding count lies between the verified continuing reference counts at need+E and need-E, on
one event of probability >=1-epsilon. No learning drift is charged as an omitted writer, and
no Tube, assumed solved run or invariant region is a premise. -/
@[clause "05.26" 8]
theorem result_05_26_live (C : AdmittedLearning Ω N n T Λ J)
    (need a b : ℝ)
    (window : Icc a b ⊆ Icc 0 (C.run.horizon : ℝ)) :
    1-C.run.control.failure ≤ C.run.data.μ.real {z |
      learnedReferenceCount C.run (need+C.run.control.error) a b z ≤ learnedHoldingCount C.run
        need a b z ∧
      learnedHoldingCount C.run need a b z ≤ learnedReferenceCount C.run
        (need-C.run.control.error) a b z} :=
  result_05_26_live_general C.toNoise need a b window

/-- 05.26 clause 10 (the general-noise remainder: clause 8's (HW20), on the mind's own noise); ORDER
O24 (O23 closed on the corridor). Admission-and-adapter, on the mind's own noise (each experiment an
admitted instance whose noise amplitude reads its state, input and focus, C3, with its ground,
world, square-integrable start, the bridge's truncation radius and input clamp, and each row's
loading bound over the truncation): C, a learning application of an admitted mind on its own noise
with a verified continuing reference and its corridor control. Own conditions: a required level need
and a window [a,b] inside [0,H]. Supplied step: none. Conclusion (HW20): on one event of probability
at least 1 − eps, the actual interval holding count lies between the verified continuing reference's
counts at need + E and need − E, E the corridor's computed error; no learning drift is charged as an
omitted writer, and no tube, assumed solved run or invariant region is a premise. Each failure
allowance eps is (14.1)'s budget for that run: min{1, ε_u + Σ over the coordinates whose loading is
not identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's source levels and
G_c the experiment's loading bound of row c over the truncation, the stopped bracket V_c = G_c²H. On
the corridor's event of each run, within the control's world event, the run is the mind's run on its
own noise through H (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own
state, input and focus): the truncation contains the corridor (`Contained`: radius at least B + C,
clamp at least U, horizon at least H), so its exit lies outside those events
(`onOwnNoise_of_good`). -/
@[clause "05.26" 10]
theorem result_05_26_live_state (C : StateLearning Ω N n T Λ J)
    (need a b : ℝ)
    (window : Icc a b ⊆ Icc 0 (C.run.horizon : ℝ))
    (containedC : C.Contained) :
    (1-C.run.control.failure ≤ C.run.data.μ.real {z |
      learnedReferenceCount C.run (need+C.run.control.error) a b z ≤ learnedHoldingCount C.run
        need a b z ∧
      learnedHoldingCount C.run need a b z ≤ learnedReferenceCount C.run
        (need-C.run.control.error) a b z}) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → z ∈ C.control.world →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨result_05_26_live_general C.toNoise need a b window, C.onOwnNoise_of_good containedC⟩

/-- 05.26; ORDER 1889. Admission-and-adapter bundles expand in order to mind, admission,
constant amplitudes, Brownian probability ground, completion, constructed world and
measurable physical start. AdmittedFrozen/AdmittedLearning then add the entry's horizon,
verified reference and control; run is computed by admittedConstantData and output
regularity follows from admission. AdmittedPressCase expands C and baselineRun by that same
rule, then its own count/group conditions and named native press-floor identification.
Finite indices and the ambient measurable space are type parameters. admission-and-adapter:
C. own condition: i, need, hn. supplied step: downwardOUFiniteMeanConstruction. 05.26 HW20
infinite-horizon LIMITATION: the exact missing downward OU first-passage step is an explicit
measurable finite-mean hypothesis for the CONSTRUCTED same-innovation upper OU, hitting
need/2 from above. Given that step, the actual activity eventually falls below positive need
almost surely. The upward constantScalarPassage estimate cannot discharge this downward
mean; no finite corridor is extrapolated to all future time. -/
@[clause "05.26" 9 if downwardOUFiniteMeanConstruction]
theorem result_05_26_live_no_perpetual (C : AdmittedLearning Ω N n T Λ J)
    (i : Fin N)
    {need : ℝ}
    (hn : 0 < need)
    (downwardOUFiniteMeanConstruction :
      Measurable (fun z ↦ scalarGlobalHit (-need/2) (-holdingUpperOU C.run i z)) ∧
      (∫⁻ z, scalarGlobalHit (-need/2) (-holdingUpperOU C.run i z) ∂C.run.data.μ) < ∞) :
    ∀ᵐ z ∂C.run.data.μ, ¬∀ t : ℝ≥0, need ≤ C.run.coordinate z (.inr (.inl i)) t :=
  result_05_26_live_no_perpetual_general C.toNoise i hn downwardOUFiniteMeanConstruction

/-- 05.26 clause 7; ORDER L01. Admission-and-adapter: experiment contains the
instance, admission, constant amplitudes, completed independent Brownian ground,
constructed strict-past world and physical start. Own conditions: z, original,
need, H₁, H₂ and hH are a realization, the fixed original finite content set,
activity cutoff, two horizons and their ordering. No supplied step. Counting
original items whose actual activity has stayed above the cutoff since time zero
cannot increase when the horizon is extended. This is pathwise for noisy learning
runs; it does not bound how many items learning can rescue after an earlier loss.
It restates neverLost_antitone on the original-set subtype. -/
@[clause "05.26" 7]
theorem result_05_26_clause_7 (experiment : AdmittedExperiment Ω N n T Λ J)
    (z : Ω) (original : Finset (Fin N)) (need : ℝ)
    {H₁ H₂ : ℝ} (hH : H₁ ≤ H₂) :
    (Finset.univ.filter fun i : {i // i ∈ original} ↦ ∀ t, 0 ≤ t → t ≤ H₂ →
      need ≤ (experiment.data.toPhysicalBrownianData.globalData z).x t i.val).card ≤
    (Finset.univ.filter fun i : {i // i ∈ original} ↦ ∀ t, 0 ≤ t → t ≤ H₁ →
      need ≤ (experiment.data.toPhysicalBrownianData.globalData z).x t i.val).card :=
  result_05_26_clause_7_general experiment.toNoise z original need hH

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable Classical.decEq

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.14 clause 4; ORDER L02. Admission-and-adapter: C is an admitted
learning run with complete mind, physical start, constructed ground/world and
verified full learning reference/control. Own conditions: total, P, truth,
heldPositions and guesses describe the position-bound whole report; guess is the
matched positional accuracy; guessMeasurable and matchedGuessing give the
guess-event marginals at unavailable positions; actualUI states integrability
of the actual scored reports. Supplied steps: protectedFirstWholeReport
identifies each predicted correct-position event with protection or its guess
event, and wholeReportGuards supplies all native output, rival, release and
absence guards. The reference expectation is DERIVED by finite indicator
integration, not supplied as a mean. The actual whole-report mean differs from
total*guess+(1-guess)*heldPositions.card by at most total*failure. Conditional:
native protection/guess-event identification and guards remain unproved. -/
@[clause "05.14" 4 if protectedFirstWholeReport wholeReportGuards]
theorem result_05_14_clause_4 (C : AdmittedLearning Ω N n T Λ J) {total : ℕ}
    (P : ReportPlan C.run total) (truth : Ω → Fin total → Fin N)
    (heldPositions : Finset (Fin total)) (guesses : Fin total → Set Ω) (guess : ℝ)
    (guessMeasurable : ∀ j, MeasurableSet (guesses j))
    (matchedGuessing : ∀ j ∉ heldPositions, C.run.data.μ.real (guesses j) = guess)
    (protectedFirstWholeReport : ∀ j z,
      P.label z j = .inl (truth z j) ↔ j ∈ heldPositions ∨ z ∈ guesses j)
    (wholeReportGuards : P.Margins)
    (actualUI : Integrable (P.read (fun z v ↦ correctCount (truth z) v)) C.run.data.μ) :
    |(∫ z, P.read (fun z v ↦ correctCount (truth z) v) z ∂C.run.data.μ)-
      ((total : ℝ)*guess+(1-guess)*(heldPositions.card : ℝ))| ≤
      (total : ℝ)*C.run.control.failure :=
  result_05_14_clause_4_general C.toNoise P truth heldPositions guesses guess guessMeasurable
    matchedGuessing protectedFirstWholeReport wholeReportGuards actualUI

/-- 05.23 clause 3; ORDER L02. Admission-and-adapter: first and second
are admitted learning runs, including the charter's complete constructed mind
and verified reference/error control. Own conditions: d counts the details;
P1/P2 specify native plans; original specifies their matching original details;
K1/K2 are replacement thresholds; w0,gamma,delay,width,density,BC,F specify
the matched decay and preparation; hBC bounds the count; firstUI/secondUI
are explicit integrability; epsilon and firstBudget/secondBudget bound the
failure probabilities. Supplied steps: firstCutoff/secondCutoff identify the
reference native labels with the source replacement cutoff, firstLaw/secondLaw
give its preparation marginals, firstBand/secondBand certify the boundary-band
mass and firstRead/secondRead give all native read guards outside that band.
No final mean bound is assumed: each is derived through the complete native
count estimate and then combined. The two actual expected original-detail
counts differ by at most 2E for E=2d*density*width+BC*epsilon. Conditional:
the eight reference/distribution/read steps still require derivation. -/
@[clause "05.23" 3 if firstCutoff secondCutoff firstLaw secondLaw firstBand secondBand firstRead
  secondRead]
theorem result_05_23_clause_3 (first second : AdmittedLearning Ω N n T Λ J)
    {d : ℕ} (P1 : Fin d → ReportPlan first.run 1)
    (P2 : Fin d → ReportPlan second.run 1) (original : Fin d → Fin N)
    (K1 K2 : Fin d → Ω → ℝ) (w0 gamma delay width density BC : ℝ)
    (F : ℝ → ℝ) (hBC : (d : ℝ) ≤ BC)
    (firstCutoff : ∀ j z, (P1 j).label z 0 = .inl (original j) ↔
      K1 j z ≤ w0*Real.exp (-gamma*delay))
    (secondCutoff : ∀ j z, (P2 j).label z 0 = .inl (original j) ↔
      K2 j z ≤ w0*Real.exp (-gamma*delay))
    (firstUI : ∀ j, Integrable
      ({z | (P1 j).observed z 0 = .inl (original j)}.indicator (fun _ ↦ (1 : ℝ))) first.run.data.μ)
    (secondUI : ∀ j, Integrable
      ({z | (P2 j).observed z 0 = .inl (original j)}.indicator (fun _ ↦ (1 : ℝ))) second.run.data.μ)
    (firstLaw : ∀ j, Measurable (K1 j) ∧
      first.run.data.μ.real {z | K1 j z ≤ w0*Real.exp (-gamma*delay)} =
        F (w0*Real.exp (-gamma*delay)))
    (secondLaw : ∀ j, Measurable (K2 j) ∧
      second.run.data.μ.real {z | K2 j z ≤ w0*Real.exp (-gamma*delay)} =
        F (w0*Real.exp (-gamma*delay)))
    (firstBand : ∀ j,
      first.run.data.μ.real {z | |K1 j z-w0*Real.exp (-gamma*delay)| ≤ width} ≤ 2*density*width)
    (secondBand : ∀ j,
      second.run.data.μ.real {z | |K2 j z-w0*Real.exp (-gamma*delay)| ≤ width} ≤ 2*density*width)
    (firstRead : ∀ j z, z ∈ first.run.good →
      ¬(|K1 j z-w0*Real.exp (-gamma*delay)| ≤ width) → (P1 j).MarginsAt z)
    (secondRead : ∀ j z, z ∈ second.run.good →
      ¬(|K2 j z-w0*Real.exp (-gamma*delay)| ≤ width) → (P2 j).MarginsAt z)
    (epsilon : ℝ) (firstBudget : first.run.control.failure ≤ epsilon)
    (secondBudget : second.run.control.failure ≤ epsilon) :
    |(∫ z, nativeDetailCount first.run P1 original z ∂first.run.data.μ)-
      (∫ z, nativeDetailCount second.run P2 original z ∂second.run.data.μ)| ≤
      2*(2*(d : ℝ)*density*width+BC*epsilon) :=
  result_05_23_clause_3_general first.toNoise second.toNoise P1 P2 original K1 K2 w0 gamma delay
    width density BC F hBC firstCutoff secondCutoff firstUI secondUI firstLaw secondLaw firstBand
    secondBand firstRead secondRead epsilon firstBudget secondBudget

/-- 05.15 clause 4 (15.5); ORDER O09. Admission-and-adapter: C, an admitted application with a
continuing-learning reference and its corridor control. Own conditions: M>0 sample objects
(contents `objects`), the test's answer slot k with distinct `same` and `changed` responses;
balanced trials, a change event of probability 1/2, and uniformly located single changes: given
a change, its location `loc` is each object with probability 1/M whatever that object's
availability (`uniform`); measurable change, location and availability events; the retention
certificate: on every draw exactly m=min(M,K) objects have reference activity at least the
comparison level `need` at the test, K being (15.1)'s count at the raised cutoff need+E
(`certified`); the learned comparison route (14.5) on the reference of every draw of the
corridor event: a change at an available object gives the `changed` response a target window
(any read), a same trial or a change at an unavailable object gives `same` one, each from the
draw's own phase p to its deadline U, and the slot is released inside it. Supplied step: none;
the reference law 1/2+m/(2M) is derived from the balanced, uniform-location trials and the
count. Conclusion: the actual probability of a correct native same/change report is within eps
of 1/2+min(M,K)/(2M). No worked compatible case: no built case has several contents with chosen
targets. -/
@[clause "05.15" 4]
theorem result_05_15_clause_4 (C : AdmittedLearning Ω N n T Λ J) {M : ℕ} (hM : 0 < M)
    (objects : Fin M → Fin N) (k : ℕ) (same changed : Fin N) (hsc : same ≠ changed)
    (change : Set Ω) (loc : Ω → Fin M) (p U : Ω → ℝ) {test need ρ Δ B xe : ℝ}
    (hchange : MeasurableSet change) (hloc : ∀ j, MeasurableSet {z | loc z = j})
    (havail : ∀ j, MeasurableSet {z | need ≤ C.run.refAct z (objects j) test})
    (balanced : C.run.data.μ.real change = 1 / 2)
    (uniform : ∀ j, C.run.data.μ.real (change ∩ {z | loc z = j} ∩
        {z | need ≤ C.run.refAct z (objects j) test}) =
      C.run.data.μ.real {z | need ≤ C.run.refAct z (objects j) test} / (2 * M))
    (certified : ∀ z, (Finset.univ.filter (fun j ↦ need ≤ C.run.refAct z (objects j) test)).card =
      min M (zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
        (need + C.run.control.error)))
    (changedRoute : ∀ z ∈ C.run.good, z ∈ change →
      need ≤ C.run.refAct z (objects (loc z)) test →
        LearningTargetWindow C.run z changed (p z) (U z))
    (sameRoute : ∀ z ∈ C.run.good, (z ∉ change ∨ C.run.refAct z (objects (loc z)) test < need) →
      LearningTargetWindow C.run z same (p z) (U z))
    (release : ∀ z ∈ C.run.good,
      p z ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U z) :
    |C.run.data.μ.real {z | (C.run.record k z).2 = .inl (if z ∈ change then changed else same)} -
      (1 / 2 + ((min M (zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
        (need + C.run.control.error)) : ℕ) : ℝ) / (2 * M))| ≤ C.run.control.failure :=
  result_05_15_clause_4_general C.toNoise hM objects k same changed hsc change loc p U hchange hloc
    havail balanced uniform certified changedRoute sameRoute release

/-- 05.15 clause 6 (the general-noise remainder: clause 4's statement (15.5), on the mind's own
noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the mind's own
noise (each experiment an admitted instance whose noise amplitude reads its state, input and focus,
C3, with its ground, world, square-integrable start, the bridge's truncation radius and input clamp,
and each row's loading bound over the truncation): C, an admitted application with a
continuing-learning reference and its corridor control. Own conditions: M>0 sample objects (contents
`objects`), the test's answer slot k with distinct `same` and `changed` responses; balanced trials,
a change event of probability 1/2, and uniformly located single changes: given a change, its
location `loc` is each object with probability 1/M whatever that object's availability (`uniform`);
measurable change, location and availability events; the retention certificate: on every draw
exactly m=min(M,K) objects have reference activity at least the comparison level `need` at the test,
K being (15.1)'s count at the raised cutoff need+E (`certified`); the learned comparison route
(14.5) on the reference of every draw of the corridor event: a change at an available object gives
the `changed` response a target window (any read), a same trial or a change at an unavailable object
gives `same` one, each from the draw's own phase p to its deadline U, and the slot is released
inside it. Supplied step: none; the reference law 1/2+m/(2M) is derived from the balanced,
uniform-location trials and the count. Conclusion: the actual probability of a correct native
same/change report is within eps of 1/2+min(M,K)/(2M). No worked compatible case: no built case has
several contents with chosen targets. No input exit (inputExit): the control's input-exit allowance
ε_u is zero, as on the Claim's own box: (14.1)–(14.4) stop on a coefficient box that bounds the
input (e ≤ e_*), and a known uniform input bound gives ε_u = 0 (02.20), so the control's world event
has full mass. Each failure allowance eps is then (14.1)'s budget for that run alone: min{1, Σ over
the coordinates whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at
the control's source levels and G_c the experiment's loading bound of row c over the truncation, the
stopped bracket V_c = G_c²H. On the corridor's event of each run the run is the mind's run on its
own noise through H (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own
state, input and focus): the truncation contains the corridor (`Contained`: radius at least B + C,
clamp at least U, horizon at least H), so its exit lies outside that event
(`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.15" 6]
theorem result_05_15_clause_4_state (C : StateLearning Ω N n T Λ J) {M : ℕ} (hM : 0 < M)
    (objects : Fin M → Fin N) (k : ℕ) (same changed : Fin N) (hsc : same ≠ changed)
    (change : Set Ω) (loc : Ω → Fin M) (p U : Ω → ℝ) {test need ρ Δ B xe : ℝ}
    (hchange : MeasurableSet change) (hloc : ∀ j, MeasurableSet {z | loc z = j})
    (havail : ∀ j, MeasurableSet {z | need ≤ C.run.refAct z (objects j) test})
    (balanced : C.run.data.μ.real change = 1 / 2)
    (uniform : ∀ j, C.run.data.μ.real (change ∩ {z | loc z = j} ∩
        {z | need ≤ C.run.refAct z (objects j) test}) =
      C.run.data.μ.real {z | need ≤ C.run.refAct z (objects j) test} / (2 * M))
    (certified : ∀ z, (Finset.univ.filter (fun j ↦ need ≤ C.run.refAct z (objects j) test)).card =
      min M (zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
        (need + C.run.control.error)))
    (changedRoute : ∀ z ∈ C.run.good, z ∈ change →
      need ≤ C.run.refAct z (objects (loc z)) test →
        LearningTargetWindow C.run z changed (p z) (U z))
    (sameRoute : ∀ z ∈ C.run.good, (z ∉ change ∨ C.run.refAct z (objects (loc z)) test < need) →
      LearningTargetWindow C.run z same (p z) (U z))
    (release : ∀ z ∈ C.run.good,
      p z ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U z)
    (containedC : C.Contained) (inputExitC : C.control.εu = 0) :
    (|C.run.data.μ.real {z | (C.run.record k z).2 = .inl (if z ∈ change then changed else same)} -
      (1 / 2 + ((min M (zeroFloorCount C.experiment.data.data.activity.ν ρ Δ B xe
        (need + C.run.control.error)) : ℕ) : ℝ) / (2 * M))| ≤ C.run.control.failure) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨result_05_15_clause_4_general C.toNoise hM objects k same changed hsc change loc p U hchange hloc
    havail balanced uniform certified changedRoute sameRoute release,
    C.onOwnNoise_of_good_of_exit containedC inputExitC⟩

/-- 05.15 clause 5 (15.1)–(15.5), set-size ordering; ORDER O18. Admission-and-adapter: CS and CL,
admitted applications (the small-set and the large-set trials) with continuing-learning
references and corridor controls. Own conditions: for each, clause 4's own conditions (MS or ML
sample objects, the test's answer slot with distinct same and changed responses, balanced trials,
uniformly located single changes, measurable events, the retention certificate counting
min(M,K) available objects with K (15.1)'s count at the raised cutoff need+E, the learned
comparison route as target windows on the reference of every draw of the corridor event, the slot
released inside them), at the same resource parameters ρ, Δ, B, xe and comparison level need;
and the reference decrement larger than the two failure allowances (hdecrement). Supplied step:
none; each reference law 1/2+m/(2M) is derived from its balanced, uniform-location trials and its
count. Conclusion: the formula 1/2+min(n,K)/(2n) never increases with the set size and strictly
decreases from n to a larger n′ when 0<K<n′; and the actual probability of a correct native
same/change report for the large set is strictly below that for the small set. No worked
compatible case: the builder's worlds deliver one schedule, while these trials need a randomized
world (balanced changes at uniform locations) and native V reports on the actual run. -/
@[clause "05.15" 5]
theorem result_05_15_clause_5_full (CS CL : AdmittedLearning Ω N n T Λ J) {MS ML : ℕ}
    (hMS : 0 < MS) (hML : 0 < ML) {need ρ Δ B xe : ℝ}
    (objS : Fin MS → Fin N) (kS : ℕ) (sameS changedS : Fin N) (hscS : sameS ≠ changedS)
    (changeS : Set Ω) (locS : Ω → Fin MS) (pS US : Ω → ℝ) (testS : ℝ)
    (hchangeS : MeasurableSet changeS) (hlocS : ∀ j, MeasurableSet {z | locS z = j})
    (havailS : ∀ j, MeasurableSet {z | need ≤ CS.run.refAct z (objS j) testS})
    (balancedS : CS.run.data.μ.real changeS = 1 / 2)
    (uniformS : ∀ j, CS.run.data.μ.real (changeS ∩ {z | locS z = j} ∩
        {z | need ≤ CS.run.refAct z (objS j) testS}) =
      CS.run.data.μ.real {z | need ≤ CS.run.refAct z (objS j) testS} / (2 * MS))
    (certifiedS : ∀ z, (Finset.univ.filter (fun j ↦ need ≤ CS.run.refAct z (objS j)
        testS)).card = min MS (zeroFloorCount CS.experiment.data.data.activity.ν ρ Δ B xe
        (need + CS.run.control.error)))
    (changedRouteS : ∀ z ∈ CS.run.good, z ∈ changeS →
      need ≤ CS.run.refAct z (objS (locS z)) testS →
        LearningTargetWindow CS.run z changedS (pS z) (US z))
    (sameRouteS : ∀ z ∈ CS.run.good,
      (z ∉ changeS ∨ CS.run.refAct z (objS (locS z)) testS < need) →
      LearningTargetWindow CS.run z sameS (pS z) (US z))
    (releaseS : ∀ z ∈ CS.run.good,
      pS z ≤ (CS.run.schedule z).release kS ∧ (CS.run.schedule z).release kS ≤ US z)
    (objL : Fin ML → Fin N) (kL : ℕ) (sameL changedL : Fin N) (hscL : sameL ≠ changedL)
    (changeL : Set Ω) (locL : Ω → Fin ML) (pL UL : Ω → ℝ) (testL : ℝ)
    (hchangeL : MeasurableSet changeL) (hlocL : ∀ j, MeasurableSet {z | locL z = j})
    (havailL : ∀ j, MeasurableSet {z | need ≤ CL.run.refAct z (objL j) testL})
    (balancedL : CL.run.data.μ.real changeL = 1 / 2)
    (uniformL : ∀ j, CL.run.data.μ.real (changeL ∩ {z | locL z = j} ∩
        {z | need ≤ CL.run.refAct z (objL j) testL}) =
      CL.run.data.μ.real {z | need ≤ CL.run.refAct z (objL j) testL} / (2 * ML))
    (certifiedL : ∀ z, (Finset.univ.filter (fun j ↦ need ≤ CL.run.refAct z (objL j)
        testL)).card = min ML (zeroFloorCount CL.experiment.data.data.activity.ν ρ Δ B xe
        (need + CL.run.control.error)))
    (changedRouteL : ∀ z ∈ CL.run.good, z ∈ changeL →
      need ≤ CL.run.refAct z (objL (locL z)) testL →
        LearningTargetWindow CL.run z changedL (pL z) (UL z))
    (sameRouteL : ∀ z ∈ CL.run.good,
      (z ∉ changeL ∨ CL.run.refAct z (objL (locL z)) testL < need) →
      LearningTargetWindow CL.run z sameL (pL z) (UL z))
    (releaseL : ∀ z ∈ CL.run.good,
      pL z ≤ (CL.run.schedule z).release kL ∧ (CL.run.schedule z).release kL ≤ UL z)
    (hdecrement : CS.run.control.failure + CL.run.control.failure <
      (1 / 2 + ((min MS (zeroFloorCount CS.experiment.data.data.activity.ν ρ Δ B xe
        (need + CS.run.control.error)) : ℕ) : ℝ) / (2 * MS)) -
      (1 / 2 + ((min ML (zeroFloorCount CL.experiment.data.data.activity.ν ρ Δ B xe
        (need + CL.run.control.error)) : ℕ) : ℝ) / (2 * ML))) :
    (∀ K a b : ℕ, 0 < a → a ≤ b →
      1/2 + (min b K : ℝ)/(2*b) ≤ 1/2 + (min a K : ℝ)/(2*a) ∧
      (0 < K → K < b → a < b → 1/2 + (min b K : ℝ)/(2*b) < 1/2 + (min a K : ℝ)/(2*a))) ∧
    CL.run.data.μ.real {z | (CL.run.record kL z).2 =
        .inl (if z ∈ changeL then changedL else sameL)} <
      CS.run.data.μ.real {z | (CS.run.record kS z).2 =
        .inl (if z ∈ changeS then changedS else sameS)} :=
  result_05_15_clause_5_full_general CS.toNoise CL.toNoise hMS hML objS kS sameS changedS hscS
    changeS locS pS US testS hchangeS hlocS havailS balancedS uniformS certifiedS changedRouteS
    sameRouteS releaseS
    objL kL sameL changedL hscL changeL locL pL UL testL hchangeL hlocL havailL balancedL uniformL
      certifiedL changedRouteL sameRouteL releaseL hdecrement

/-- 05.15 clause 6 (the general-noise remainder: clause 5's statement (15.1)–(15.5), set-size
ordering, on the mind's own noise); ORDER O26 (O24's statement with no input exit).
Admission-and-adapter, on the mind's own noise (each experiment an admitted instance whose noise
amplitude reads its state, input and focus, C3, with its ground, world, square-integrable start, the
bridge's truncation radius and input clamp, and each row's loading bound over the truncation): CS
and CL, admitted applications (the small-set and the large-set trials) with continuing-learning
references and corridor controls. Own conditions: for each, clause 4's own conditions (MS or ML
sample objects, the test's answer slot with distinct same and changed responses, balanced trials,
uniformly located single changes, measurable events, the retention certificate counting min(M,K)
available objects with K (15.1)'s count at the raised cutoff need+E, the learned comparison route as
target windows on the reference of every draw of the corridor event, the slot released inside them),
at the same resource parameters ρ, Δ, B, xe and comparison level need; and the reference decrement
larger than the two failure allowances (hdecrement). Supplied step: none; each reference law
1/2+m/(2M) is derived from its balanced, uniform-location trials and its count. Conclusion: the
formula 1/2+min(n,K)/(2n) never increases with the set size and strictly decreases from n to a
larger n′ when 0<K<n′; and the actual probability of a correct native same/change report for the
large set is strictly below that for the small set. No worked compatible case: the builder's worlds
deliver one schedule, while these trials need a randomized world (balanced changes at uniform
locations) and native V reports on the actual run. No input exit (inputExit): the control's
input-exit allowance ε_u is zero, as on the Claim's own box: (14.1)–(14.4) stop on a coefficient box
that bounds the input (e ≤ e_*), and a known uniform input bound gives ε_u = 0 (02.20), so the
control's world event has full mass. Each failure allowance eps is then (14.1)'s budget for that run
alone: min{1, Σ over the coordinates whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))},
b_c the allowance at the control's source levels and G_c the experiment's loading bound of row c
over the truncation, the stopped bracket V_c = G_c²H. On the corridor's event of each run the run is
the mind's run on its own noise through H (`OnOwnNoise`: the bridge's state, its noise the
instance's amplitude at its own state, input and focus): the truncation contains the corridor
(`Contained`: radius at least B + C, clamp at least U, horizon at least H), so its exit lies outside
that event (`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.15" 6]
theorem result_05_15_clause_5_full_state (CS CL : StateLearning Ω N n T Λ J) {MS ML : ℕ}
    (hMS : 0 < MS) (hML : 0 < ML) {need ρ Δ B xe : ℝ}
    (objS : Fin MS → Fin N) (kS : ℕ) (sameS changedS : Fin N) (hscS : sameS ≠ changedS)
    (changeS : Set Ω) (locS : Ω → Fin MS) (pS US : Ω → ℝ) (testS : ℝ)
    (hchangeS : MeasurableSet changeS) (hlocS : ∀ j, MeasurableSet {z | locS z = j})
    (havailS : ∀ j, MeasurableSet {z | need ≤ CS.run.refAct z (objS j) testS})
    (balancedS : CS.run.data.μ.real changeS = 1 / 2)
    (uniformS : ∀ j, CS.run.data.μ.real (changeS ∩ {z | locS z = j} ∩
        {z | need ≤ CS.run.refAct z (objS j) testS}) =
      CS.run.data.μ.real {z | need ≤ CS.run.refAct z (objS j) testS} / (2 * MS))
    (certifiedS : ∀ z, (Finset.univ.filter (fun j ↦ need ≤ CS.run.refAct z (objS j)
        testS)).card = min MS (zeroFloorCount CS.experiment.data.data.activity.ν ρ Δ B xe
        (need + CS.run.control.error)))
    (changedRouteS : ∀ z ∈ CS.run.good, z ∈ changeS →
      need ≤ CS.run.refAct z (objS (locS z)) testS →
        LearningTargetWindow CS.run z changedS (pS z) (US z))
    (sameRouteS : ∀ z ∈ CS.run.good,
      (z ∉ changeS ∨ CS.run.refAct z (objS (locS z)) testS < need) →
      LearningTargetWindow CS.run z sameS (pS z) (US z))
    (releaseS : ∀ z ∈ CS.run.good,
      pS z ≤ (CS.run.schedule z).release kS ∧ (CS.run.schedule z).release kS ≤ US z)
    (objL : Fin ML → Fin N) (kL : ℕ) (sameL changedL : Fin N) (hscL : sameL ≠ changedL)
    (changeL : Set Ω) (locL : Ω → Fin ML) (pL UL : Ω → ℝ) (testL : ℝ)
    (hchangeL : MeasurableSet changeL) (hlocL : ∀ j, MeasurableSet {z | locL z = j})
    (havailL : ∀ j, MeasurableSet {z | need ≤ CL.run.refAct z (objL j) testL})
    (balancedL : CL.run.data.μ.real changeL = 1 / 2)
    (uniformL : ∀ j, CL.run.data.μ.real (changeL ∩ {z | locL z = j} ∩
        {z | need ≤ CL.run.refAct z (objL j) testL}) =
      CL.run.data.μ.real {z | need ≤ CL.run.refAct z (objL j) testL} / (2 * ML))
    (certifiedL : ∀ z, (Finset.univ.filter (fun j ↦ need ≤ CL.run.refAct z (objL j)
        testL)).card = min ML (zeroFloorCount CL.experiment.data.data.activity.ν ρ Δ B xe
        (need + CL.run.control.error)))
    (changedRouteL : ∀ z ∈ CL.run.good, z ∈ changeL →
      need ≤ CL.run.refAct z (objL (locL z)) testL →
        LearningTargetWindow CL.run z changedL (pL z) (UL z))
    (sameRouteL : ∀ z ∈ CL.run.good,
      (z ∉ changeL ∨ CL.run.refAct z (objL (locL z)) testL < need) →
      LearningTargetWindow CL.run z sameL (pL z) (UL z))
    (releaseL : ∀ z ∈ CL.run.good,
      pL z ≤ (CL.run.schedule z).release kL ∧ (CL.run.schedule z).release kL ≤ UL z)
    (hdecrement : CS.run.control.failure + CL.run.control.failure <
      (1 / 2 + ((min MS (zeroFloorCount CS.experiment.data.data.activity.ν ρ Δ B xe
        (need + CS.run.control.error)) : ℕ) : ℝ) / (2 * MS)) -
      (1 / 2 + ((min ML (zeroFloorCount CL.experiment.data.data.activity.ν ρ Δ B xe
        (need + CL.run.control.error)) : ℕ) : ℝ) / (2 * ML)))
    (containedCS : CS.Contained) (inputExitCS : CS.control.εu = 0)
    (containedCL : CL.Contained) (inputExitCL : CL.control.εu = 0) :
    ((∀ K a b : ℕ, 0 < a → a ≤ b →
      1/2 + (min b K : ℝ)/(2*b) ≤ 1/2 + (min a K : ℝ)/(2*a) ∧
      (0 < K → K < b → a < b → 1/2 + (min b K : ℝ)/(2*b) < 1/2 + (min a K : ℝ)/(2*a))) ∧
    CL.run.data.μ.real {z | (CL.run.record kL z).2 =
        .inl (if z ∈ changeL then changedL else sameL)} <
      CS.run.data.μ.real {z | (CS.run.record kS z).2 =
        .inl (if z ∈ changeS then changedS else sameS)}) ∧
    (∀ᵐ z ∂CS.run.data.μ, z ∈ CS.run.good →
      CS.experiment.OnOwnNoise z CS.horizon) ∧
    (∀ᵐ z ∂CL.run.data.μ, z ∈ CL.run.good →
      CL.experiment.OnOwnNoise z CL.horizon) :=
  ⟨result_05_15_clause_5_full_general CS.toNoise CL.toNoise hMS hML objS kS sameS changedS hscS
    changeS locS pS US testS hchangeS hlocS havailS balancedS uniformS certifiedS changedRouteS
    sameRouteS releaseS
    objL kL sameL changedL hscL changeL locL pL UL testL hchangeL hlocL havailL balancedL uniformL
      certifiedL changedRouteL sameRouteL releaseL hdecrement,
    CS.onOwnNoise_of_good_of_exit containedCS inputExitCS,
    CL.onOwnNoise_of_good_of_exit containedCL inputExitCL⟩

/-- 05.14 clause 4 (14.6), whole mean; ORDER O18. Admission-and-adapter: C, an admitted application
(the whole-report trials) with a continuing-learning reference and its corridor control; its rate
ν. Own conditions: M positions with a protected set S of k positions on every draw, measurable;
the report slots `slot` with prepared correct symbols `truth` (measurable) and guesses `guess`;
matched guessing: at a position outside a given S the guess is correct with probability c0 given
S; cutoff a>0, start x0>0, spacing Δ≥0, the regime L=ν⁻¹log(x0/a)<kΔ of (14.6); on the
reference of every draw of the corridor event: protected positions available at their selection
(reference activity at least a), every other position selected no earlier than kΔ and within the
horizon (whole report takes the protected first), its content starting at x0 with zero reference
target until selected; the report route (14.5): a target window (any read) for the correct
symbol when the position's content is available at its selection, for the matched guess when it
is not, from the slot's phase p to its deadline U, the slot released inside it. Supplied step:
none; each position's availability (the fading x0·exp(-νt) against a before kΔ) and the
reference mean Mc0+(1-c0)k are derived. Conclusion: the actual expected number of correct native
whole reports is within M·eps of Mc0+(1-c0)k. No worked compatible case: the builder's worlds
deliver one schedule, while these trials need a randomized protected set and native V reports on
the actual run. -/
@[clause "05.14" 4]
theorem result_05_14_clause_4_whole (C : AdmittedLearning Ω N n T Λ J) {M k : ℕ}
    (S : Ω → Finset (Fin M)) (content truth guess : Ω → Fin M → Fin N) (slot : Fin M → ℕ)
    (p U sel : Ω → Fin M → ℝ) {x0 a Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 ≤ Δ)
    (regime : Real.log (x0 / a) / C.experiment.data.data.activity.ν < k * Δ)
    (hcard : ∀ z, (S z).card = k) (hS : ∀ S0, MeasurableSet {z | S z = S0})
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ S0 q, q ∉ S0 → C.run.data.μ.real ({z | S z = S0} ∩ {z | guess z q = truth z q}) =
      c0 * C.run.data.μ.real {z | S z = S0})
    (protectedAvailable : ∀ z ∈ C.run.good, ∀ q ∈ S z, a ≤ C.run.refAct z (content z q) (sel z q))
    (lateSelection : ∀ z ∈ C.run.good, ∀ q ∉ S z, k * Δ ≤ sel z q ∧ sel z q ≤ C.horizon)
    (fadingStart : ∀ z ∈ C.run.good, ∀ q ∉ S z, C.run.refAct z (content z q) 0 = x0)
    (fadingTarget : ∀ z ∈ C.run.good, ∀ q ∉ S z, ∀ s ∈ Ioc 0 (sel z q),
      (C.reference z).target (content z q) s = 0)
    (reportRoute : ∀ z ∈ C.run.good, ∀ q, a ≤ C.run.refAct z (content z q) (sel z q) →
      LearningTargetWindow C.run z (truth z q) (p z q) (U z q))
    (guessRoute : ∀ z ∈ C.run.good, ∀ q, C.run.refAct z (content z q) (sel z q) < a →
      LearningTargetWindow C.run z (guess z q) (p z q) (U z q))
    (release : ∀ z ∈ C.run.good, ∀ q,
      p z q ≤ (C.run.schedule z).release (slot q) ∧ (C.run.schedule z).release (slot q) ≤ U z q) :
    |(∫ z, correctCount (truth z) (fun q ↦ (C.run.record (slot q) z).2) ∂C.run.data.μ) -
      ((M : ℝ) * c0 + (1 - c0) * k)| ≤ (M : ℝ) * C.run.control.failure :=
  whole_report_mean C.toNoise S content truth guess slot p U sel hx0 ha hΔ regime hcard hS htruth
    hguess matched protectedAvailable lateSelection fadingStart fadingTarget reportRoute guessRoute
    release

/-- 05.14 clause 6 (the general-noise remainder: clause 4's statement (14.6), whole mean, on the
mind's own noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the
mind's own noise (each experiment an admitted instance whose noise amplitude reads its state, input
and focus, C3, with its ground, world, square-integrable start, the bridge's truncation radius and
input clamp, and each row's loading bound over the truncation): C, an admitted application (the
whole-report trials) with a continuing-learning reference and its corridor control; its rate ν. Own
conditions: M positions with a protected set S of k positions on every draw, measurable; the report
slots `slot` with prepared correct symbols `truth` (measurable) and guesses `guess`; matched
guessing: at a position outside a given S the guess is correct with probability c0 given S; cutoff
a>0, start x0>0, spacing Δ≥0, the regime L=ν⁻¹log(x0/a)<kΔ of (14.6); on the reference of every draw
of the corridor event: protected positions available at their selection (reference activity at least
a), every other position selected no earlier than kΔ and within the horizon (whole report takes the
protected first), its content starting at x0 with zero reference target until selected; the report
route (14.5): a target window (any read) for the correct symbol when the position's content is
available at its selection, for the matched guess when it is not, from the slot's phase p to its
deadline U, the slot released inside it. Supplied step: none; each position's availability (the
fading x0·exp(-νt) against a before kΔ) and the reference mean Mc0+(1-c0)k are derived. Conclusion:
the actual expected number of correct native whole reports is within M·eps of Mc0+(1-c0)k. No worked
compatible case: the builder's worlds deliver one schedule, while these trials need a randomized
protected set and native V reports on the actual run. No input exit (inputExit): the control's
input-exit allowance ε_u is zero, as on the Claim's own box: (14.1)–(14.4) stop on a coefficient box
that bounds the input (e ≤ e_*), and a known uniform input bound gives ε_u = 0 (02.20), so the
control's world event has full mass. Each failure allowance eps is then (14.1)'s budget for that run
alone: min{1, Σ over the coordinates whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))},
b_c the allowance at the control's source levels and G_c the experiment's loading bound of row c
over the truncation, the stopped bracket V_c = G_c²H. On the corridor's event of each run the run is
the mind's run on its own noise through H (`OnOwnNoise`: the bridge's state, its noise the
instance's amplitude at its own state, input and focus): the truncation contains the corridor
(`Contained`: radius at least B + C, clamp at least U, horizon at least H), so its exit lies outside
that event (`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.14" 6]
theorem result_05_14_clause_4_whole_state (C : StateLearning Ω N n T Λ J) {M k : ℕ}
    (S : Ω → Finset (Fin M)) (content truth guess : Ω → Fin M → Fin N) (slot : Fin M → ℕ)
    (p U sel : Ω → Fin M → ℝ) {x0 a Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 ≤ Δ)
    (regime : Real.log (x0 / a) / C.experiment.data.data.activity.ν < k * Δ)
    (hcard : ∀ z, (S z).card = k) (hS : ∀ S0, MeasurableSet {z | S z = S0})
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ S0 q, q ∉ S0 → C.run.data.μ.real ({z | S z = S0} ∩ {z | guess z q = truth z q}) =
      c0 * C.run.data.μ.real {z | S z = S0})
    (protectedAvailable : ∀ z ∈ C.run.good, ∀ q ∈ S z, a ≤ C.run.refAct z (content z q) (sel z q))
    (lateSelection : ∀ z ∈ C.run.good, ∀ q ∉ S z, k * Δ ≤ sel z q ∧ sel z q ≤ C.horizon)
    (fadingStart : ∀ z ∈ C.run.good, ∀ q ∉ S z, C.run.refAct z (content z q) 0 = x0)
    (fadingTarget : ∀ z ∈ C.run.good, ∀ q ∉ S z, ∀ s ∈ Ioc 0 (sel z q),
      (C.reference z).target (content z q) s = 0)
    (reportRoute : ∀ z ∈ C.run.good, ∀ q, a ≤ C.run.refAct z (content z q) (sel z q) →
      LearningTargetWindow C.run z (truth z q) (p z q) (U z q))
    (guessRoute : ∀ z ∈ C.run.good, ∀ q, C.run.refAct z (content z q) (sel z q) < a →
      LearningTargetWindow C.run z (guess z q) (p z q) (U z q))
    (release : ∀ z ∈ C.run.good, ∀ q,
      p z q ≤ (C.run.schedule z).release (slot q) ∧ (C.run.schedule z).release (slot q) ≤ U z q)
    (containedC : C.Contained) (inputExitC : C.control.εu = 0) :
    (|(∫ z, correctCount (truth z) (fun q ↦ (C.run.record (slot q) z).2) ∂C.run.data.μ) -
      ((M : ℝ) * c0 + (1 - c0) * k)| ≤ (M : ℝ) * C.run.control.failure) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨whole_report_mean C.toNoise S content truth guess slot p U sel hx0 ha hΔ regime hcard hS htruth
    hguess matched protectedAvailable lateSelection fadingStart fadingTarget reportRoute guessRoute
    release,
    C.onOwnNoise_of_good_of_exit containedC inputExitC⟩

/-- 05.18 clause 5 (18.6)–(18.8), strict loss; ORDER O18. Admission-and-adapter: CL and CH,
admitted applications at the smaller and the larger overlap, each with a continuing-learning
reference and its corridor control. Own conditions: for each, clause 4's own conditions for the
same tested set, item inputs and comparison levels need (the root x* with tested components
A_i/P-g at its own pool P, the settling interval, (18.6)'s contraction about the root on the
reference of every draw of the corridor event, the comparison margins above the settling bound,
balanced uniform probes, and the probe routes as target windows with the slot released inside
them); and the reference probe loss larger than the two failure allowances (hloss). Supplied step:
none; each settling bound, each probed item's availability and each reference accuracy (18.7) are
derived. Conclusion: the actual probability of a correct native probe response at the larger
overlap is strictly below that at the smaller. No worked compatible case: the builder's worlds
deliver one schedule, while these trials need a randomized world (balanced probes of uniformly
chosen items) and native V reports on the actual run. -/
@[clause "05.18" 5]
theorem result_05_18_clause_5_full (CL CH : AdmittedLearning Ω N n T Λ J)
    (tested : Finset (Fin N)) (input need : Fin N → ℝ)
    (kL : ℕ) (matchingL nonmatchingL : Fin N) (hmnL : matchingL ≠ nonmatchingL)
    (nonmatchL : Set Ω) (probeL : Ω → Fin N) (xsL : Fin N → ℝ) (pL UL : Ω → ℝ)
    {PL LL δL E0L t0L tpL : ℝ}
    (rootL : ∀ i ∈ tested, xsL i = input i / PL - CL.experiment.data.data.activity.g)
    (h0L : 0 ≤ t0L) (htpL : t0L ≤ tpL) (hHL : tpL ≤ CL.horizon) (hL0L : 0 ≤ LL)
    (hL1L : LL < 1)
    (startNearL : ∀ z ∈ CL.run.good, ∀ i, |CL.run.refAct z i t0L - xsL i| ≤ E0L)
    (contractionL : ∀ z ∈ CL.run.good, ∀ s ∈ Icc t0L tpL, ∀ B,
      (∀ j, |CL.run.refAct z j s - xsL j| ≤ B) →
        ∀ i, |(CL.reference z).target i s - xsL i| ≤ LL * B + δL)
    (marginsL : ∀ i ∈ tested, δL / (1 - LL) + (E0L - δL / (1 - LL)) *
      Real.exp (-(CL.experiment.data.data.activity.ν * (1 - LL)) * (tpL - t0L)) <
        |xsL i - need i|)
    (hnonmatchL : MeasurableSet nonmatchL) (hprobeL : ∀ i, MeasurableSet {z | probeL z = i})
    (probeTestedL : ∀ z, probeL z ∈ tested)
    (balancedL : CL.run.data.μ.real nonmatchL = 1 / 2)
    (uniformProbeL : ∀ i ∈ tested,
      CL.run.data.μ.real (nonmatchL ∩ {z | probeL z = i}) = 1 / (2 * tested.card))
    (changedRouteL : ∀ z ∈ CL.run.good, z ∈ nonmatchL →
      need (probeL z) ≤ CL.run.refAct z (probeL z) tpL →
        LearningTargetWindow CL.run z nonmatchingL (pL z) (UL z))
    (sameRouteL : ∀ z ∈ CL.run.good,
      (z ∉ nonmatchL ∨ CL.run.refAct z (probeL z) tpL < need (probeL z)) →
      LearningTargetWindow CL.run z matchingL (pL z) (UL z))
    (releaseL : ∀ z ∈ CL.run.good,
      pL z ≤ (CL.run.schedule z).release kL ∧ (CL.run.schedule z).release kL ≤ UL z)
    (kH : ℕ) (matchingH nonmatchingH : Fin N) (hmnH : matchingH ≠ nonmatchingH)
    (nonmatchH : Set Ω) (probeH : Ω → Fin N) (xsH : Fin N → ℝ) (pH UH : Ω → ℝ)
    {PH LH δH E0H t0H tpH : ℝ}
    (rootH : ∀ i ∈ tested, xsH i = input i / PH - CH.experiment.data.data.activity.g)
    (h0H : 0 ≤ t0H) (htpH : t0H ≤ tpH) (hHH : tpH ≤ CH.horizon) (hL0H : 0 ≤ LH)
    (hL1H : LH < 1)
    (startNearH : ∀ z ∈ CH.run.good, ∀ i, |CH.run.refAct z i t0H - xsH i| ≤ E0H)
    (contractionH : ∀ z ∈ CH.run.good, ∀ s ∈ Icc t0H tpH, ∀ B,
      (∀ j, |CH.run.refAct z j s - xsH j| ≤ B) →
        ∀ i, |(CH.reference z).target i s - xsH i| ≤ LH * B + δH)
    (marginsH : ∀ i ∈ tested, δH / (1 - LH) + (E0H - δH / (1 - LH)) *
      Real.exp (-(CH.experiment.data.data.activity.ν * (1 - LH)) * (tpH - t0H)) <
        |xsH i - need i|)
    (hnonmatchH : MeasurableSet nonmatchH) (hprobeH : ∀ i, MeasurableSet {z | probeH z = i})
    (probeTestedH : ∀ z, probeH z ∈ tested)
    (balancedH : CH.run.data.μ.real nonmatchH = 1 / 2)
    (uniformProbeH : ∀ i ∈ tested,
      CH.run.data.μ.real (nonmatchH ∩ {z | probeH z = i}) = 1 / (2 * tested.card))
    (changedRouteH : ∀ z ∈ CH.run.good, z ∈ nonmatchH →
      need (probeH z) ≤ CH.run.refAct z (probeH z) tpH →
        LearningTargetWindow CH.run z nonmatchingH (pH z) (UH z))
    (sameRouteH : ∀ z ∈ CH.run.good,
      (z ∉ nonmatchH ∨ CH.run.refAct z (probeH z) tpH < need (probeH z)) →
      LearningTargetWindow CH.run z matchingH (pH z) (UH z))
    (releaseH : ∀ z ∈ CH.run.good,
      pH z ≤ (CH.run.schedule z).release kH ∧ (CH.run.schedule z).release kH ≤ UH z)
    (hloss : CL.run.control.failure + CH.run.control.failure <
      (1 / 2 + ((tested.filter (fun i ↦ need i ≤ input i / PL -
        CL.experiment.data.data.activity.g)).card : ℝ) / (2 * tested.card)) -
      (1 / 2 + ((tested.filter (fun i ↦ need i ≤ input i / PH -
        CH.experiment.data.data.activity.g)).card : ℝ) / (2 * tested.card))) :
    CH.run.data.μ.real {z | (CH.run.record kH z).2 =
        .inl (if z ∈ nonmatchH then nonmatchingH else matchingH)} <
      CL.run.data.μ.real {z | (CL.run.record kL z).2 =
        .inl (if z ∈ nonmatchL then nonmatchingL else matchingL)} :=
  result_05_18_clause_5_full_general CL.toNoise CH.toNoise tested input need kL matchingL
    nonmatchingL hmnL nonmatchL probeL xsL pL UL rootL h0L htpL hHL hL0L hL1L startNearL
    contractionL marginsL hnonmatchL hprobeL probeTestedL balancedL uniformProbeL changedRouteL
    sameRouteL releaseL
    kH matchingH nonmatchingH hmnH nonmatchH probeH xsH pH UH rootH h0H htpH hHH hL0H hL1H
      startNearH contractionH marginsH hnonmatchH hprobeH probeTestedH balancedH uniformProbeH
      changedRouteH sameRouteH releaseH hloss

/-- 05.18 clause 6 (the general-noise remainder: clause 5's statement (18.6)–(18.8), strict loss, on
the mind's own noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the
mind's own noise (each experiment an admitted instance whose noise amplitude reads its state, input
and focus, C3, with its ground, world, square-integrable start, the bridge's truncation radius and
input clamp, and each row's loading bound over the truncation): CL and CH, admitted applications at
the smaller and the larger overlap, each with a continuing-learning reference and its corridor
control. Own conditions: for each, clause 4's own conditions for the same tested set, item inputs
and comparison levels need (the root x* with tested components A_i/P-g at its own pool P, the
settling interval, (18.6)'s contraction about the root on the reference of every draw of the
corridor event, the comparison margins above the settling bound, balanced uniform probes, and the
probe routes as target windows with the slot released inside them); and the reference probe loss
larger than the two failure allowances (hloss). Supplied step: none; each settling bound, each
probed item's availability and each reference accuracy (18.7) are derived. Conclusion: the actual
probability of a correct native probe response at the larger overlap is strictly below that at the
smaller. No worked compatible case: the builder's worlds deliver one schedule, while these trials
need a randomized world (balanced probes of uniformly chosen items) and native V reports on the
actual run. No input exit (inputExit): the control's input-exit allowance ε_u is zero, as on the
Claim's own box: (14.1)–(14.4) stop on a coefficient box that bounds the input (e ≤ e_*), and a
known uniform input bound gives ε_u = 0 (02.20), so the control's world event has full mass. Each
failure allowance eps is then (14.1)'s budget for that run alone: min{1, Σ over the coordinates
whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's
source levels and G_c the experiment's loading bound of row c over the truncation, the stopped
bracket V_c = G_c²H. On the corridor's event of each run the run is the mind's run on its own noise
through H (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own state,
input and focus): the truncation contains the corridor (`Contained`: radius at least B + C, clamp at
least U, horizon at least H), so its exit lies outside that event (`onOwnNoise_of_good_of_exit`),
and no failure beyond eps is charged. -/
@[clause "05.18" 6]
theorem result_05_18_clause_5_full_state (CL CH : StateLearning Ω N n T Λ J)
    (tested : Finset (Fin N)) (input need : Fin N → ℝ)
    (kL : ℕ) (matchingL nonmatchingL : Fin N) (hmnL : matchingL ≠ nonmatchingL)
    (nonmatchL : Set Ω) (probeL : Ω → Fin N) (xsL : Fin N → ℝ) (pL UL : Ω → ℝ)
    {PL LL δL E0L t0L tpL : ℝ}
    (rootL : ∀ i ∈ tested, xsL i = input i / PL - CL.experiment.data.data.activity.g)
    (h0L : 0 ≤ t0L) (htpL : t0L ≤ tpL) (hHL : tpL ≤ CL.horizon) (hL0L : 0 ≤ LL)
    (hL1L : LL < 1)
    (startNearL : ∀ z ∈ CL.run.good, ∀ i, |CL.run.refAct z i t0L - xsL i| ≤ E0L)
    (contractionL : ∀ z ∈ CL.run.good, ∀ s ∈ Icc t0L tpL, ∀ B,
      (∀ j, |CL.run.refAct z j s - xsL j| ≤ B) →
        ∀ i, |(CL.reference z).target i s - xsL i| ≤ LL * B + δL)
    (marginsL : ∀ i ∈ tested, δL / (1 - LL) + (E0L - δL / (1 - LL)) *
      Real.exp (-(CL.experiment.data.data.activity.ν * (1 - LL)) * (tpL - t0L)) <
        |xsL i - need i|)
    (hnonmatchL : MeasurableSet nonmatchL) (hprobeL : ∀ i, MeasurableSet {z | probeL z = i})
    (probeTestedL : ∀ z, probeL z ∈ tested)
    (balancedL : CL.run.data.μ.real nonmatchL = 1 / 2)
    (uniformProbeL : ∀ i ∈ tested,
      CL.run.data.μ.real (nonmatchL ∩ {z | probeL z = i}) = 1 / (2 * tested.card))
    (changedRouteL : ∀ z ∈ CL.run.good, z ∈ nonmatchL →
      need (probeL z) ≤ CL.run.refAct z (probeL z) tpL →
        LearningTargetWindow CL.run z nonmatchingL (pL z) (UL z))
    (sameRouteL : ∀ z ∈ CL.run.good,
      (z ∉ nonmatchL ∨ CL.run.refAct z (probeL z) tpL < need (probeL z)) →
      LearningTargetWindow CL.run z matchingL (pL z) (UL z))
    (releaseL : ∀ z ∈ CL.run.good,
      pL z ≤ (CL.run.schedule z).release kL ∧ (CL.run.schedule z).release kL ≤ UL z)
    (kH : ℕ) (matchingH nonmatchingH : Fin N) (hmnH : matchingH ≠ nonmatchingH)
    (nonmatchH : Set Ω) (probeH : Ω → Fin N) (xsH : Fin N → ℝ) (pH UH : Ω → ℝ)
    {PH LH δH E0H t0H tpH : ℝ}
    (rootH : ∀ i ∈ tested, xsH i = input i / PH - CH.experiment.data.data.activity.g)
    (h0H : 0 ≤ t0H) (htpH : t0H ≤ tpH) (hHH : tpH ≤ CH.horizon) (hL0H : 0 ≤ LH)
    (hL1H : LH < 1)
    (startNearH : ∀ z ∈ CH.run.good, ∀ i, |CH.run.refAct z i t0H - xsH i| ≤ E0H)
    (contractionH : ∀ z ∈ CH.run.good, ∀ s ∈ Icc t0H tpH, ∀ B,
      (∀ j, |CH.run.refAct z j s - xsH j| ≤ B) →
        ∀ i, |(CH.reference z).target i s - xsH i| ≤ LH * B + δH)
    (marginsH : ∀ i ∈ tested, δH / (1 - LH) + (E0H - δH / (1 - LH)) *
      Real.exp (-(CH.experiment.data.data.activity.ν * (1 - LH)) * (tpH - t0H)) <
        |xsH i - need i|)
    (hnonmatchH : MeasurableSet nonmatchH) (hprobeH : ∀ i, MeasurableSet {z | probeH z = i})
    (probeTestedH : ∀ z, probeH z ∈ tested)
    (balancedH : CH.run.data.μ.real nonmatchH = 1 / 2)
    (uniformProbeH : ∀ i ∈ tested,
      CH.run.data.μ.real (nonmatchH ∩ {z | probeH z = i}) = 1 / (2 * tested.card))
    (changedRouteH : ∀ z ∈ CH.run.good, z ∈ nonmatchH →
      need (probeH z) ≤ CH.run.refAct z (probeH z) tpH →
        LearningTargetWindow CH.run z nonmatchingH (pH z) (UH z))
    (sameRouteH : ∀ z ∈ CH.run.good,
      (z ∉ nonmatchH ∨ CH.run.refAct z (probeH z) tpH < need (probeH z)) →
      LearningTargetWindow CH.run z matchingH (pH z) (UH z))
    (releaseH : ∀ z ∈ CH.run.good,
      pH z ≤ (CH.run.schedule z).release kH ∧ (CH.run.schedule z).release kH ≤ UH z)
    (hloss : CL.run.control.failure + CH.run.control.failure <
      (1 / 2 + ((tested.filter (fun i ↦ need i ≤ input i / PL -
        CL.experiment.data.data.activity.g)).card : ℝ) / (2 * tested.card)) -
      (1 / 2 + ((tested.filter (fun i ↦ need i ≤ input i / PH -
        CH.experiment.data.data.activity.g)).card : ℝ) / (2 * tested.card)))
    (containedCL : CL.Contained) (inputExitCL : CL.control.εu = 0)
    (containedCH : CH.Contained) (inputExitCH : CH.control.εu = 0) :
    (CH.run.data.μ.real {z | (CH.run.record kH z).2 =
        .inl (if z ∈ nonmatchH then nonmatchingH else matchingH)} <
      CL.run.data.μ.real {z | (CL.run.record kL z).2 =
        .inl (if z ∈ nonmatchL then nonmatchingL else matchingL)}) ∧
    (∀ᵐ z ∂CL.run.data.μ, z ∈ CL.run.good →
      CL.experiment.OnOwnNoise z CL.horizon) ∧
    (∀ᵐ z ∂CH.run.data.μ, z ∈ CH.run.good →
      CH.experiment.OnOwnNoise z CH.horizon) :=
  ⟨result_05_18_clause_5_full_general CL.toNoise CH.toNoise tested input need kL matchingL
    nonmatchingL hmnL nonmatchL probeL xsL pL UL rootL h0L htpL hHL hL0L hL1L startNearL
    contractionL marginsL hnonmatchL hprobeL probeTestedL balancedL uniformProbeL changedRouteL
    sameRouteL releaseL
    kH matchingH nonmatchingH hmnH nonmatchH probeH xsH pH UH rootH h0H htpH hHH hL0H hL1H
      startNearH contractionH marginsH hnonmatchH hprobeH probeTestedH balancedH uniformProbeH
      changedRouteH sameRouteH releaseH hloss,
    CL.onOwnNoise_of_good_of_exit containedCL inputExitCL,
    CH.onOwnNoise_of_good_of_exit containedCH inputExitCH⟩

/-- 05.17 clause 1 (17.1)–(17.5), recency, delay and durable preservation; ORDER O18.
Admission-and-adapter: CE and CL, admitted applications at a shorter and a longer filled delay
DE ≤ DL, of one mind (the same rate ν), each with a continuing-learning reference and its corridor
control. Own conditions: for each, clause 4's own conditions for the same word w and response o,
list of L words with w at position j, spacing, encoding duration, latency h, encoding target tw,
cutoff need, durable probability b and recall interval [ra,rb] (negligible trial-specific start,
the matched encoding target, (17.2)'s zero-target load before and after the word, a durable route
of probability b, the recall route as a target window when the durable route is present or the
word's reference activity at its selection reaches need, and exclusion when both are absent).
Supplied step: none; each reference recall b+(1-b)F(D), F(D)=1[A·exp(-ν((L-j)sp+D+h))≥need] with
A=tw(1-exp(-νTe)), is derived on its own reference. Conclusion: the reference recall never rises
with the delay (when A≥0) and falls by exactly 1-b when the delay crosses the cutoff; each actual
recall probability is within its failure allowance of it; at a crossing with 1-b above both
allowances the actual recall strictly falls; with no transient availability left the late recall
stays within its allowance of b. No worked compatible case: the builder's worlds deliver one
schedule, while these trials need a randomized durable route and native V reports on the actual
run. -/
@[clause "05.17" 1]
theorem result_05_17_clause_1_full (CE CL : AdmittedLearning Ω N n T Λ J) {DE DL : ℝ}
    (w o : Fin N) {L j : ℕ} (hj : 1 ≤ j ∧ j ≤ L) {sp Te h tw need b ra rb : ℝ} (hsp : 0 ≤ sp)
    (hTe : 0 ≤ Te) (hh : 0 ≤ h) (hDEL : DE ≤ DL)
    (sameMind : CL.experiment.data.data.activity.ν = CE.experiment.data.data.activity.ν)
    (kE : ℕ) (hDE : 0 ≤ DE)
    (hHE : ((L : ℝ) - 1) * sp + Te + DE + h ≤ CE.horizon)
    (durableE : Set Ω) (durableLawE : CE.run.data.μ.real durableE = b)
    (hstartE : ∀ z ∈ CE.run.good, (CE.reference z).start.val (.inr (.inl w)) = 0)
    (hencodeE : ∀ z ∈ CE.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (CE.reference z).target w s = tw)
    (hbeforeE : ∀ z ∈ CE.run.good, ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - CE.experiment.data.data.activity.g) * assembledInputs
        CE.experiment.data.toPhysicalBrownianData.data ((CE.reference z).input s)
        ((CE.reference z).mode s) ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) w ≤
      CE.experiment.data.data.activity.g * (CE.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CE.experiment.data.toPhysicalBrownianData.data
          ((CE.reference z).input s) ((CE.reference z).mode s)
          ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) l))
    (hafterE : ∀ z ∈ CE.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te)
        (((L : ℝ) - 1) * sp + Te + DE + h),
      (1 - CE.experiment.data.data.activity.g) * assembledInputs
        CE.experiment.data.toPhysicalBrownianData.data ((CE.reference z).input s)
        ((CE.reference z).mode s) ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) w ≤
      CE.experiment.data.data.activity.g * (CE.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CE.experiment.data.toPhysicalBrownianData.data
          ((CE.reference z).input s) ((CE.reference z).mode s)
          ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) l))
    (pE UE : Ω → ℝ)
    (recallRouteE : ∀ z ∈ CE.run.good, (z ∈ durableE ∨
        need ≤ CE.run.refAct z w (((L : ℝ) - 1) * sp + Te + DE + h)) →
      LearningTargetWindow CE.run z o (pE z) (UE z))
    (releaseE : ∀ z ∈ CE.run.good, (z ∈ durableE ∨
        need ≤ CE.run.refAct z w (((L : ℝ) - 1) * sp + Te + DE + h)) →
      ra ≤ pE z ∧ pE z ≤ (CE.run.schedule z).release kE ∧
        (CE.run.schedule z).release kE ≤ UE z ∧ UE z ≤ rb)
    (noRecallE : ∀ z ∈ CE.run.good, z ∉ durableE →
      CE.run.refAct z w (((L : ℝ) - 1) * sp + Te + DE + h) < need →
        LearningExclusion CE.run z o ra rb)
    (kL : ℕ) (hDL : 0 ≤ DL)
    (hHL : ((L : ℝ) - 1) * sp + Te + DL + h ≤ CL.horizon)
    (durableL : Set Ω) (durableLawL : CL.run.data.μ.real durableL = b)
    (hstartL : ∀ z ∈ CL.run.good, (CL.reference z).start.val (.inr (.inl w)) = 0)
    (hencodeL : ∀ z ∈ CL.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (CL.reference z).target w s = tw)
    (hbeforeL : ∀ z ∈ CL.run.good, ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - CL.experiment.data.data.activity.g) * assembledInputs
        CL.experiment.data.toPhysicalBrownianData.data ((CL.reference z).input s)
        ((CL.reference z).mode s) ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) w ≤
      CL.experiment.data.data.activity.g * (CL.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CL.experiment.data.toPhysicalBrownianData.data
          ((CL.reference z).input s) ((CL.reference z).mode s)
          ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) l))
    (hafterL : ∀ z ∈ CL.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te)
        (((L : ℝ) - 1) * sp + Te + DL + h),
      (1 - CL.experiment.data.data.activity.g) * assembledInputs
        CL.experiment.data.toPhysicalBrownianData.data ((CL.reference z).input s)
        ((CL.reference z).mode s) ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) w ≤
      CL.experiment.data.data.activity.g * (CL.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CL.experiment.data.toPhysicalBrownianData.data
          ((CL.reference z).input s) ((CL.reference z).mode s)
          ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) l))
    (pL UL : Ω → ℝ)
    (recallRouteL : ∀ z ∈ CL.run.good, (z ∈ durableL ∨
        need ≤ CL.run.refAct z w (((L : ℝ) - 1) * sp + Te + DL + h)) →
      LearningTargetWindow CL.run z o (pL z) (UL z))
    (releaseL : ∀ z ∈ CL.run.good, (z ∈ durableL ∨
        need ≤ CL.run.refAct z w (((L : ℝ) - 1) * sp + Te + DL + h)) →
      ra ≤ pL z ∧ pL z ≤ (CL.run.schedule z).release kL ∧
        (CL.run.schedule z).release kL ≤ UL z ∧ UL z ≤ rb)
    (noRecallL : ∀ z ∈ CL.run.good, z ∉ durableL →
      CL.run.refAct z w (((L : ℝ) - 1) * sp + Te + DL + h) < need →
        LearningExclusion CL.run z o ra rb)
 :
    let ν := CE.experiment.data.data.activity.ν
    let F := fun D : ℝ ↦ if need ≤ tw * (1 - Real.exp (-ν * Te)) *
      Real.exp (-ν * (((L : ℝ) - j) * sp + D + h)) then (1 : ℝ) else 0
    let recE := CE.run.data.μ.real {z | ∃ k', z ∈ CE.run.act k' o ra rb}
    let recL := CL.run.data.μ.real {z | ∃ k', z ∈ CL.run.act k' o ra rb}
    (0 ≤ tw * (1 - Real.exp (-ν * Te)) → F DL ≤ F DE ∧ b + (1 - b) * F DL ≤ b + (1 - b) * F DE) ∧
    (F DE = 1 → F DL = 0 → (b + (1 - b) * F DE) - (b + (1 - b) * F DL) = 1 - b) ∧
    |recE - (b + (1 - b) * F DE)| ≤ CE.run.control.failure ∧
    |recL - (b + (1 - b) * F DL)| ≤ CL.run.control.failure ∧
    (F DE = 1 → F DL = 0 → CE.run.control.failure + CL.run.control.failure < 1 - b → recL < recE) ∧
    (F DL = 0 → |recL - b| ≤ CL.run.control.failure) :=
  result_05_17_clause_1_full_general CE.toNoise CL.toNoise w o hj hsp hTe hh hDEL sameMind
    kE hDE hHE durableE durableLawE hstartE hencodeE hbeforeE hafterE pE UE recallRouteE releaseE
      noRecallE
    kL hDL hHL durableL durableLawL hstartL hencodeL hbeforeL hafterL pL UL recallRouteL releaseL
      noRecallL

/-- 05.17 clause 5 (the general-noise remainder: clause 1's statement (17.1)–(17.5), recency, delay
and durable preservation, on the mind's own noise); ORDER O26 (O24's statement with no input exit).
Admission-and-adapter, on the mind's own noise (each experiment an admitted instance whose noise
amplitude reads its state, input and focus, C3, with its ground, world, square-integrable start, the
bridge's truncation radius and input clamp, and each row's loading bound over the truncation): CE
and CL, admitted applications at a shorter and a longer filled delay DE ≤ DL, of one mind (the same
rate ν), each with a continuing-learning reference and its corridor control. Own conditions: for
each, clause 4's own conditions for the same word w and response o, list of L words with w at
position j, spacing, encoding duration, latency h, encoding target tw, cutoff need, durable
probability b and recall interval [ra,rb] (negligible trial-specific start, the matched encoding
target, (17.2)'s zero-target load before and after the word, a durable route of probability b, the
recall route as a target window when the durable route is present or the word's reference activity
at its selection reaches need, and exclusion when both are absent). Supplied step: none; each
reference recall b+(1-b)F(D), F(D)=1[A·exp(-ν((L-j)sp+D+h))≥need] with A=tw(1-exp(-νTe)), is derived
on its own reference. Conclusion: the reference recall never rises with the delay (when A≥0) and
falls by exactly 1-b when the delay crosses the cutoff; each actual recall probability is within its
failure allowance of it; at a crossing with 1-b above both allowances the actual recall strictly
falls; with no transient availability left the late recall stays within its allowance of b. No
worked compatible case: the builder's worlds deliver one schedule, while these trials need a
randomized durable route and native V reports on the actual run. No input exit (inputExit): the
control's input-exit allowance ε_u is zero, as on the Claim's own box: (14.1)–(14.4) stop on a
coefficient box that bounds the input (e ≤ e_*), and a known uniform input bound gives ε_u = 0
(02.20), so the control's world event has full mass. Each failure allowance eps is then (14.1)'s
budget for that run alone: min{1, Σ over the coordinates whose loading is not identically zero of
2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's source levels and G_c the experiment's
loading bound of row c over the truncation, the stopped bracket V_c = G_c²H. On the corridor's event
of each run the run is the mind's run on its own noise through H (`OnOwnNoise`: the bridge's state,
its noise the instance's amplitude at its own state, input and focus): the truncation contains the
corridor (`Contained`: radius at least B + C, clamp at least U, horizon at least H), so its exit
lies outside that event (`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.17" 5]
theorem result_05_17_clause_1_full_state (CE CL : StateLearning Ω N n T Λ J) {DE DL : ℝ}
    (w o : Fin N) {L j : ℕ} (hj : 1 ≤ j ∧ j ≤ L) {sp Te h tw need b ra rb : ℝ} (hsp : 0 ≤ sp)
    (hTe : 0 ≤ Te) (hh : 0 ≤ h) (hDEL : DE ≤ DL)
    (sameMind : CL.experiment.data.data.activity.ν = CE.experiment.data.data.activity.ν)
    (kE : ℕ) (hDE : 0 ≤ DE)
    (hHE : ((L : ℝ) - 1) * sp + Te + DE + h ≤ CE.horizon)
    (durableE : Set Ω) (durableLawE : CE.run.data.μ.real durableE = b)
    (hstartE : ∀ z ∈ CE.run.good, (CE.reference z).start.val (.inr (.inl w)) = 0)
    (hencodeE : ∀ z ∈ CE.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (CE.reference z).target w s = tw)
    (hbeforeE : ∀ z ∈ CE.run.good, ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - CE.experiment.data.data.activity.g) * assembledInputs
        CE.experiment.data.toPhysicalNoiseData.data ((CE.reference z).input s)
        ((CE.reference z).mode s) ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) w ≤
      CE.experiment.data.data.activity.g * (CE.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CE.experiment.data.toPhysicalNoiseData.data
          ((CE.reference z).input s) ((CE.reference z).mode s)
          ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) l))
    (hafterE : ∀ z ∈ CE.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te)
        (((L : ℝ) - 1) * sp + Te + DE + h),
      (1 - CE.experiment.data.data.activity.g) * assembledInputs
        CE.experiment.data.toPhysicalNoiseData.data ((CE.reference z).input s)
        ((CE.reference z).mode s) ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) w ≤
      CE.experiment.data.data.activity.g * (CE.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CE.experiment.data.toPhysicalNoiseData.data
          ((CE.reference z).input s) ((CE.reference z).mode s)
          ((CE.reference z).path.IccExtend CE.horizon.coe_nonneg s) l))
    (pE UE : Ω → ℝ)
    (recallRouteE : ∀ z ∈ CE.run.good, (z ∈ durableE ∨
        need ≤ CE.run.refAct z w (((L : ℝ) - 1) * sp + Te + DE + h)) →
      LearningTargetWindow CE.run z o (pE z) (UE z))
    (releaseE : ∀ z ∈ CE.run.good, (z ∈ durableE ∨
        need ≤ CE.run.refAct z w (((L : ℝ) - 1) * sp + Te + DE + h)) →
      ra ≤ pE z ∧ pE z ≤ (CE.run.schedule z).release kE ∧
        (CE.run.schedule z).release kE ≤ UE z ∧ UE z ≤ rb)
    (noRecallE : ∀ z ∈ CE.run.good, z ∉ durableE →
      CE.run.refAct z w (((L : ℝ) - 1) * sp + Te + DE + h) < need →
        LearningExclusion CE.run z o ra rb)
    (kL : ℕ) (hDL : 0 ≤ DL)
    (hHL : ((L : ℝ) - 1) * sp + Te + DL + h ≤ CL.horizon)
    (durableL : Set Ω) (durableLawL : CL.run.data.μ.real durableL = b)
    (hstartL : ∀ z ∈ CL.run.good, (CL.reference z).start.val (.inr (.inl w)) = 0)
    (hencodeL : ∀ z ∈ CL.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (CL.reference z).target w s = tw)
    (hbeforeL : ∀ z ∈ CL.run.good, ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - CL.experiment.data.data.activity.g) * assembledInputs
        CL.experiment.data.toPhysicalNoiseData.data ((CL.reference z).input s)
        ((CL.reference z).mode s) ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) w ≤
      CL.experiment.data.data.activity.g * (CL.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CL.experiment.data.toPhysicalNoiseData.data
          ((CL.reference z).input s) ((CL.reference z).mode s)
          ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) l))
    (hafterL : ∀ z ∈ CL.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te)
        (((L : ℝ) - 1) * sp + Te + DL + h),
      (1 - CL.experiment.data.data.activity.g) * assembledInputs
        CL.experiment.data.toPhysicalNoiseData.data ((CL.reference z).input s)
        ((CL.reference z).mode s) ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) w ≤
      CL.experiment.data.data.activity.g * (CL.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs CL.experiment.data.toPhysicalNoiseData.data
          ((CL.reference z).input s) ((CL.reference z).mode s)
          ((CL.reference z).path.IccExtend CL.horizon.coe_nonneg s) l))
    (pL UL : Ω → ℝ)
    (recallRouteL : ∀ z ∈ CL.run.good, (z ∈ durableL ∨
        need ≤ CL.run.refAct z w (((L : ℝ) - 1) * sp + Te + DL + h)) →
      LearningTargetWindow CL.run z o (pL z) (UL z))
    (releaseL : ∀ z ∈ CL.run.good, (z ∈ durableL ∨
        need ≤ CL.run.refAct z w (((L : ℝ) - 1) * sp + Te + DL + h)) →
      ra ≤ pL z ∧ pL z ≤ (CL.run.schedule z).release kL ∧
        (CL.run.schedule z).release kL ≤ UL z ∧ UL z ≤ rb)
    (noRecallL : ∀ z ∈ CL.run.good, z ∉ durableL →
      CL.run.refAct z w (((L : ℝ) - 1) * sp + Te + DL + h) < need →
        LearningExclusion CL.run z o ra rb)
    (containedCE : CE.Contained) (inputExitCE : CE.control.εu = 0)
    (containedCL : CL.Contained) (inputExitCL : CL.control.εu = 0) :
    (let ν := CE.experiment.data.data.activity.ν
    let F := fun D : ℝ ↦ if need ≤ tw * (1 - Real.exp (-ν * Te)) *
      Real.exp (-ν * (((L : ℝ) - j) * sp + D + h)) then (1 : ℝ) else 0
    let recE := CE.run.data.μ.real {z | ∃ k', z ∈ CE.run.act k' o ra rb}
    let recL := CL.run.data.μ.real {z | ∃ k', z ∈ CL.run.act k' o ra rb}
    (0 ≤ tw * (1 - Real.exp (-ν * Te)) → F DL ≤ F DE ∧ b + (1 - b) * F DL ≤ b + (1 - b) * F DE) ∧
    (F DE = 1 → F DL = 0 → (b + (1 - b) * F DE) - (b + (1 - b) * F DL) = 1 - b) ∧
    |recE - (b + (1 - b) * F DE)| ≤ CE.run.control.failure ∧
    |recL - (b + (1 - b) * F DL)| ≤ CL.run.control.failure ∧
    (F DE = 1 → F DL = 0 → CE.run.control.failure + CL.run.control.failure < 1 - b → recL < recE) ∧
    (F DL = 0 → |recL - b| ≤ CL.run.control.failure)) ∧
    (∀ᵐ z ∂CE.run.data.μ, z ∈ CE.run.good →
      CE.experiment.OnOwnNoise z CE.horizon) ∧
    (∀ᵐ z ∂CL.run.data.μ, z ∈ CL.run.good →
      CL.experiment.OnOwnNoise z CL.horizon) :=
  ⟨result_05_17_clause_1_full_general CE.toNoise CL.toNoise w o hj hsp hTe hh hDEL sameMind
    kE hDE hHE durableE durableLawE hstartE hencodeE hbeforeE hafterE pE UE recallRouteE releaseE
      noRecallE
    kL hDL hHL durableL durableLawL hstartL hencodeL hbeforeL hafterL pL UL recallRouteL releaseL
      noRecallL,
    CE.onOwnNoise_of_good_of_exit containedCE inputExitCE,
    CL.onOwnNoise_of_good_of_exit containedCL inputExitCL⟩

/-- 05.23 clause 5 (23.6)–(23.8), unchanged high rating; ORDER O18. Admission-and-adapter: C, an
admitted application (the rating session) with a continuing-learning reference and its corridor
control. Own conditions: the shocking memory's two rating answers at native slots `slot`, the
lab's rating of a record into the seven-point scale (ratingScale), the high category average bH
in that scale, an integrable actual rating; on the reference of every draw of the corridor event,
reference labels `lab` whose rating is bH (both answers stay in their same high categories,
averaging bH, through the stated delays), each a target window (any read) from its phase p to its
deadline U with its slot released inside it. Supplied step: none; the native rating margins
against every rival are the target windows, and the actual records' agreement with the labels on
the corridor event is derived. Conclusion: the actual expected rating of the native record is
within 6·eps of bH. No worked compatible case: the builder's worlds deliver one schedule and a
run with native V reports on its actual run is not built. -/
@[clause "05.23" 5]
theorem result_05_23_clause_5_full (C : AdmittedLearning Ω N n T Λ J) (slot : Fin 2 → ℕ)
    (lab : Ω → Fin 2 → Fin N) (p U : Ω → Fin 2 → ℝ) (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ)
    {bH : ℝ} (ratingScale : ∀ z v, rating z v ∈ Icc 1 7) (hbH : bH ∈ Icc (1 : ℝ) 7)
    (actualUI : Integrable (fun z ↦ rating z (fun j ↦ (C.run.record (slot j) z).2)) C.run.data.μ)
    (route : ∀ z ∈ C.run.good, ∀ j, LearningTargetWindow C.run z (lab z j) (p z j) (U z j))
    (release : ∀ z ∈ C.run.good, ∀ j,
      p z j ≤ (C.run.schedule z).release (slot j) ∧ (C.run.schedule z).release (slot j) ≤ U z j)
    (unchangedHigh : ∀ z ∈ C.run.good, rating z (fun j ↦ .inl (lab z j)) = bH) :
    |(∫ z, rating z (fun j ↦ (C.run.record (slot j) z).2) ∂C.run.data.μ) - bH| ≤
      6 * C.run.control.failure :=
  result_05_23_clause_5_full_general C.toNoise slot lab p U rating ratingScale hbH actualUI route
    release unchangedHigh

/-- 05.23 clause 7 (the general-noise remainder: clause 5's statement (23.6)–(23.8), unchanged high
rating, on the mind's own noise); ORDER O26 (O24's statement with no input exit).
Admission-and-adapter, on the mind's own noise (each experiment an admitted instance whose noise
amplitude reads its state, input and focus, C3, with its ground, world, square-integrable start, the
bridge's truncation radius and input clamp, and each row's loading bound over the truncation): C, an
admitted application (the rating session) with a continuing-learning reference and its corridor
control. Own conditions: the shocking memory's two rating answers at native slots `slot`, the lab's
rating of a record into the seven-point scale (ratingScale), the high category average bH in that
scale, an integrable actual rating; on the reference of every draw of the corridor event, reference
labels `lab` whose rating is bH (both answers stay in their same high categories, averaging bH,
through the stated delays), each a target window (any read) from its phase p to its deadline U with
its slot released inside it. Supplied step: none; the native rating margins against every rival are
the target windows, and the actual records' agreement with the labels on the corridor event is
derived. Conclusion: the actual expected rating of the native record is within 6·eps of bH. No
worked compatible case: the builder's worlds deliver one schedule and a run with native V reports on
its actual run is not built. No input exit (inputExit): the control's input-exit allowance ε_u is
zero, as on the Claim's own box: (14.1)–(14.4) stop on a coefficient box that bounds the input (e ≤
e_*), and a known uniform input bound gives ε_u = 0 (02.20), so the control's world event has full
mass. Each failure allowance eps is then (14.1)'s budget for that run alone: min{1, Σ over the
coordinates whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at the
control's source levels and G_c the experiment's loading bound of row c over the truncation, the
stopped bracket V_c = G_c²H. On the corridor's event of each run the run is the mind's run on its
own noise through H (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own
state, input and focus): the truncation contains the corridor (`Contained`: radius at least B + C,
clamp at least U, horizon at least H), so its exit lies outside that event
(`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.23" 7]
theorem result_05_23_clause_5_full_state (C : StateLearning Ω N n T Λ J) (slot : Fin 2 → ℕ)
    (lab : Ω → Fin 2 → Fin N) (p U : Ω → Fin 2 → ℝ) (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ)
    {bH : ℝ} (ratingScale : ∀ z v, rating z v ∈ Icc 1 7) (hbH : bH ∈ Icc (1 : ℝ) 7)
    (actualUI : Integrable (fun z ↦ rating z (fun j ↦ (C.run.record (slot j) z).2)) C.run.data.μ)
    (route : ∀ z ∈ C.run.good, ∀ j, LearningTargetWindow C.run z (lab z j) (p z j) (U z j))
    (release : ∀ z ∈ C.run.good, ∀ j,
      p z j ≤ (C.run.schedule z).release (slot j) ∧ (C.run.schedule z).release (slot j) ≤ U z j)
    (unchangedHigh : ∀ z ∈ C.run.good, rating z (fun j ↦ .inl (lab z j)) = bH)
    (containedC : C.Contained) (inputExitC : C.control.εu = 0) :
    (|(∫ z, rating z (fun j ↦ (C.run.record (slot j) z).2) ∂C.run.data.μ) - bH| ≤
      6 * C.run.control.failure) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨result_05_23_clause_5_full_general C.toNoise slot lab p U rating ratingScale hbH actualUI route
    release unchangedHigh,
    C.onOwnNoise_of_good_of_exit containedC inputExitC⟩

/-- 05.23 clause 4 (23.6)–(23.8), belief gap; ORDER O18. Admission-and-adapter: C, an admitted
application (the rating session) with a continuing-learning reference and its corridor control.
Own conditions: the shocking (high) and everyday (low) memories' two rating answers at native
slots slotH and slotL, the lab's rating into the seven-point scale (ratingScale), category
averages bL<bH, integrable actual ratings, the probability condition eps<(bH-bL)/(6+bH-bL); on the
reference of every draw of the corridor event, reference labels labH and labL whose ratings
differ by at least bH-bL (the reference bin separation), each a target window (any read) with its
slot released inside it. Supplied step: none; the native rating margins against every rival are
the target windows, and the actual records' agreement with the labels on the corridor event is
derived. Conclusion: the actual expected belief-rating gap is at least (bH-bL)(1-eps)-6eps, and
this bound is strictly positive. No worked compatible case: the builder's worlds deliver one
schedule and a run with native V reports on its actual run is not built. -/
@[clause "05.23" 4]
theorem result_05_23_clause_4_full (C : AdmittedLearning Ω N n T Λ J)
    (slotH slotL : Fin 2 → ℕ) (labH labL : Ω → Fin 2 → Fin N) (pH UH pL UL : Ω → Fin 2 → ℝ)
    (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ) {bH bL : ℝ} (hgap : bL < bH)
    (ratingScale : ∀ z v, rating z v ∈ Icc 1 7)
    (highUI : Integrable (fun z ↦ rating z (fun j ↦ (C.run.record (slotH j) z).2)) C.run.data.μ)
    (lowUI : Integrable (fun z ↦ rating z (fun j ↦ (C.run.record (slotL j) z).2)) C.run.data.μ)
    (hprob : C.run.control.failure < (bH - bL) / (6 + (bH - bL)))
    (routeH : ∀ z ∈ C.run.good, ∀ j, LearningTargetWindow C.run z (labH z j) (pH z j) (UH z j))
    (releaseH : ∀ z ∈ C.run.good, ∀ j,
      pH z j ≤ (C.run.schedule z).release (slotH j) ∧ (C.run.schedule z).release (slotH j) ≤ UH z j)
    (routeL : ∀ z ∈ C.run.good, ∀ j, LearningTargetWindow C.run z (labL z j) (pL z j) (UL z j))
    (releaseL : ∀ z ∈ C.run.good, ∀ j,
      pL z j ≤ (C.run.schedule z).release (slotL j) ∧ (C.run.schedule z).release (slotL j) ≤ UL z j)
    (separation : ∀ z ∈ C.run.good,
      bH - bL ≤ rating z (fun j ↦ .inl (labH z j)) - rating z (fun j ↦ .inl (labL z j))) :
    (bH - bL) * (1 - C.run.control.failure) - 6 * C.run.control.failure ≤
      (∫ z, rating z (fun j ↦ (C.run.record (slotH j) z).2) ∂C.run.data.μ) -
        (∫ z, rating z (fun j ↦ (C.run.record (slotL j) z).2) ∂C.run.data.μ) ∧
    0 < (bH - bL) * (1 - C.run.control.failure) - 6 * C.run.control.failure :=
  result_05_23_clause_4_full_general C.toNoise slotH slotL labH labL pH UH pL UL rating hgap
    ratingScale highUI lowUI hprob routeH releaseH routeL releaseL separation

/-- 05.23 clause 7 (the general-noise remainder: clause 4's statement (23.6)–(23.8), belief gap, on
the mind's own noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the
mind's own noise (each experiment an admitted instance whose noise amplitude reads its state, input
and focus, C3, with its ground, world, square-integrable start, the bridge's truncation radius and
input clamp, and each row's loading bound over the truncation): C, an admitted application (the
rating session) with a continuing-learning reference and its corridor control. Own conditions: the
shocking (high) and everyday (low) memories' two rating answers at native slots slotH and slotL, the
lab's rating into the seven-point scale (ratingScale), category averages bL<bH, integrable actual
ratings, the probability condition eps<(bH-bL)/(6+bH-bL); on the reference of every draw of the
corridor event, reference labels labH and labL whose ratings differ by at least bH-bL (the reference
bin separation), each a target window (any read) with its slot released inside it. Supplied step:
none; the native rating margins against every rival are the target windows, and the actual records'
agreement with the labels on the corridor event is derived. Conclusion: the actual expected
belief-rating gap is at least (bH-bL)(1-eps)-6eps, and this bound is strictly positive. No worked
compatible case: the builder's worlds deliver one schedule and a run with native V reports on its
actual run is not built. No input exit (inputExit): the control's input-exit allowance ε_u is zero,
as on the Claim's own box: (14.1)–(14.4) stop on a coefficient box that bounds the input (e ≤ e_*),
and a known uniform input bound gives ε_u = 0 (02.20), so the control's world event has full mass.
Each failure allowance eps is then (14.1)'s budget for that run alone: min{1, Σ over the coordinates
whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's
source levels and G_c the experiment's loading bound of row c over the truncation, the stopped
bracket V_c = G_c²H. On the corridor's event of each run the run is the mind's run on its own noise
through H (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own state,
input and focus): the truncation contains the corridor (`Contained`: radius at least B + C, clamp at
least U, horizon at least H), so its exit lies outside that event (`onOwnNoise_of_good_of_exit`),
and no failure beyond eps is charged. -/
@[clause "05.23" 7]
theorem result_05_23_clause_4_full_state (C : StateLearning Ω N n T Λ J)
    (slotH slotL : Fin 2 → ℕ) (labH labL : Ω → Fin 2 → Fin N) (pH UH pL UL : Ω → Fin 2 → ℝ)
    (rating : Ω → (Fin 2 → Fin N ⊕ Unit) → ℝ) {bH bL : ℝ} (hgap : bL < bH)
    (ratingScale : ∀ z v, rating z v ∈ Icc 1 7)
    (highUI : Integrable (fun z ↦ rating z (fun j ↦ (C.run.record (slotH j) z).2)) C.run.data.μ)
    (lowUI : Integrable (fun z ↦ rating z (fun j ↦ (C.run.record (slotL j) z).2)) C.run.data.μ)
    (hprob : C.run.control.failure < (bH - bL) / (6 + (bH - bL)))
    (routeH : ∀ z ∈ C.run.good, ∀ j, LearningTargetWindow C.run z (labH z j) (pH z j) (UH z j))
    (releaseH : ∀ z ∈ C.run.good, ∀ j,
      pH z j ≤ (C.run.schedule z).release (slotH j) ∧ (C.run.schedule z).release (slotH j) ≤ UH z j)
    (routeL : ∀ z ∈ C.run.good, ∀ j, LearningTargetWindow C.run z (labL z j) (pL z j) (UL z j))
    (releaseL : ∀ z ∈ C.run.good, ∀ j,
      pL z j ≤ (C.run.schedule z).release (slotL j) ∧ (C.run.schedule z).release (slotL j) ≤ UL z j)
    (separation : ∀ z ∈ C.run.good,
      bH - bL ≤ rating z (fun j ↦ .inl (labH z j)) - rating z (fun j ↦ .inl (labL z j)))
    (containedC : C.Contained) (inputExitC : C.control.εu = 0) :
    ((bH - bL) * (1 - C.run.control.failure) - 6 * C.run.control.failure ≤
      (∫ z, rating z (fun j ↦ (C.run.record (slotH j) z).2) ∂C.run.data.μ) -
        (∫ z, rating z (fun j ↦ (C.run.record (slotL j) z).2) ∂C.run.data.μ) ∧
    0 < (bH - bL) * (1 - C.run.control.failure) - 6 * C.run.control.failure) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨result_05_23_clause_4_full_general C.toNoise slotH slotL labH labL pH UH pL UL rating hgap
    ratingScale highUI lowUI hprob routeH releaseH routeL releaseL separation,
    C.onOwnNoise_of_good_of_exit containedC inputExitC⟩

/-- 05.16 clause 6 (16.1)–(16.3), actual placements and their error; ORDER O18.
Admission-and-adapter: CM and CN, admitted applications (the master's and the novice's
reconstruction trials), each with a continuing-learning reference and its corridor control. Own
conditions: for each, an injective piece-to-content code (distinct pieces are distinct placement
contents), the placement acts at native slots, and on the reference of every draw of the corridor
event the reference's placement labels (the recall policy placing the retained configurations'
pieces) each a target window (any read) with its slot released inside it (the learned sequential
placement guards); integrable actual and reference counts. Supplied step: none; the native placement
margins are the target windows, and the agreement of the actual records with the reference labels on
the corridor event is derived. Conclusion: on every realization each scored count is the number of
distinct pieces placed; each actual expected count is within p·eps of the reference's; and the
actual master-minus-novice expected difference is at least the reference difference less
p(eps_M+eps_N), as in (16.3). No worked compatible case: the builder's worlds deliver one schedule
and a run with native V reports on its actual run is not built. At constant noise this is the
corner; on the mind's own noise, result_05_16_clause_6_full_state. -/
@[clause "05.16" 6]
theorem result_05_16_clause_6_full (CM CN : AdmittedLearning Ω N n T Λ J) {mM mN p : ℕ}
    (pieceM pieceN : Fin p → Fin N) (codingM : Function.Injective pieceM)
    (codingN : Function.Injective pieceN)
    (slotM : Fin mM → ℕ) (labM : Ω → Fin mM → Fin N) (pM UM : Ω → Fin mM → ℝ)
    (routeM : ∀ z ∈ CM.run.good, ∀ j,
      LearningTargetWindow CM.run z (labM z j) (pM z j) (UM z j))
    (releaseM : ∀ z ∈ CM.run.good, ∀ j,
      pM z j ≤ (CM.run.schedule z).release (slotM j) ∧
        (CM.run.schedule z).release (slotM j) ≤ UM z j)
    (actualUIM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (CM.run.record (slotM j) z).2)) CM.run.data.μ)
    (referenceUIM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit))) CM.run.data.μ)
    (slotN : Fin mN → ℕ) (labN : Ω → Fin mN → Fin N) (pN UN : Ω → Fin mN → ℝ)
    (routeN : ∀ z ∈ CN.run.good, ∀ j,
      LearningTargetWindow CN.run z (labN z j) (pN z j) (UN z j))
    (releaseN : ∀ z ∈ CN.run.good, ∀ j,
      pN z j ≤ (CN.run.schedule z).release (slotN j) ∧
        (CN.run.schedule z).release (slotN j) ≤ UN z j)
    (actualUIN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (CN.run.record (slotN j) z).2)) CN.run.data.μ)
    (referenceUIN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit))) CN.run.data.μ)
 :
    (∀ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CM.run.record (slotM j) z).2)
        (pieceM q))).image pieceM).card : ℝ)) ∧
    (∀ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CN.run.record (slotN j) z).2)
        (pieceN q))).image pieceN).card : ℝ)) ∧
    |(∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) -
      (∫ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) ∂CM.run.data.μ)| ≤
      (p : ℝ) * CM.run.control.failure ∧
    (∫ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) ∂CM.run.data.μ) -
        (∫ z, placedCount pieceN (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit)) ∂CN.run.data.μ) -
        (p : ℝ) * (CM.run.control.failure + CN.run.control.failure) ≤
      (∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) -
        (∫ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) ∂CN.run.data.μ) :=
  result_05_16_clause_6_full_general CM.toNoise CN.toNoise pieceM pieceN codingM codingN slotM labM
    pM UM routeM releaseM actualUIM referenceUIM slotN labN pN UN routeN releaseN actualUIN
    referenceUIN

/-- 05.16 clause 6 (16.1)–(16.3), actual placements and their error, on the mind's own noise; ORDER
O26 (O24's statement with no input exit). Admission-and-adapter: CM and CN, admitted applications on
the mind's own noise (StateExperiment: an admitted instance whose noise amplitude reads its state,
input and focus, C3, with its ground, world, square-integrable start and the bridge's truncation
radius and input clamp; its run is the bridge's state up to the exit) (the master's and the novice's
reconstruction trials), each with a continuing-learning reference and its corridor control. Own
conditions: for each, an injective piece-to-content code (distinct pieces are distinct placement
contents), the placement acts at native slots, and on the reference of every draw of the corridor
event the reference's placement labels (the recall policy placing the retained configurations'
pieces) each a target window (any read) with its slot released inside it (the learned sequential
placement guards); integrable actual and reference counts. Supplied step: none; the native placement
margins are the target windows, and the agreement of the actual records with the reference labels on
the corridor event is derived. Conclusion: on every realization each scored count is the number of
distinct pieces placed; each actual expected count is within p·eps of the reference's; and the
actual master-minus-novice expected difference is at least the reference difference less
p(eps_M+eps_N), as in (16.3). No worked compatible case: the builder's worlds deliver one schedule
and a run with native V reports on its actual run is not built. No input exit (inputExit): the
control's input-exit allowance ε_u is zero, as on the Claim's own box: (14.1)–(14.4) stop on a
coefficient box that bounds the input (e ≤ e_*), and a known uniform input bound gives ε_u = 0
(02.20), so the control's world event has full mass. Each failure allowance eps is then (14.1)'s
budget for that run alone: min{1, Σ over the coordinates whose loading is not identically zero of
2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's source levels and G_c the experiment's
loading bound of row c over the truncation, the stopped bracket V_c = G_c²H. On the corridor's event
of each run the run is the mind's run on its own noise through H (`OnOwnNoise`: the bridge's state,
its noise the instance's amplitude at its own state, input and focus): the truncation contains the
corridor (`Contained`: radius at least B + C, clamp at least U, horizon at least H), so its exit
lies outside that event (`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.16" 6]
theorem result_05_16_clause_6_full_state (CM CN : StateLearning Ω N n T Λ J) {mM mN p : ℕ}
    (pieceM pieceN : Fin p → Fin N) (codingM : Function.Injective pieceM)
    (codingN : Function.Injective pieceN)
    (slotM : Fin mM → ℕ) (labM : Ω → Fin mM → Fin N) (pM UM : Ω → Fin mM → ℝ)
    (routeM : ∀ z ∈ CM.run.good, ∀ j,
      LearningTargetWindow CM.run z (labM z j) (pM z j) (UM z j))
    (releaseM : ∀ z ∈ CM.run.good, ∀ j,
      pM z j ≤ (CM.run.schedule z).release (slotM j) ∧
        (CM.run.schedule z).release (slotM j) ≤ UM z j)
    (actualUIM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (CM.run.record (slotM j) z).2)) CM.run.data.μ)
    (referenceUIM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit))) CM.run.data.μ)
    (slotN : Fin mN → ℕ) (labN : Ω → Fin mN → Fin N) (pN UN : Ω → Fin mN → ℝ)
    (routeN : ∀ z ∈ CN.run.good, ∀ j,
      LearningTargetWindow CN.run z (labN z j) (pN z j) (UN z j))
    (releaseN : ∀ z ∈ CN.run.good, ∀ j,
      pN z j ≤ (CN.run.schedule z).release (slotN j) ∧
        (CN.run.schedule z).release (slotN j) ≤ UN z j)
    (actualUIN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (CN.run.record (slotN j) z).2)) CN.run.data.μ)
    (referenceUIN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit))) CN.run.data.μ)
    (containedCM : CM.Contained) (inputExitCM : CM.control.εu = 0)
    (containedCN : CN.Contained) (inputExitCN : CN.control.εu = 0) :
    ((∀ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CM.run.record (slotM j) z).2)
        (pieceM q))).image pieceM).card : ℝ)) ∧
    (∀ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CN.run.record (slotN j) z).2)
        (pieceN q))).image pieceN).card : ℝ)) ∧
    |(∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) -
      (∫ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) ∂CM.run.data.μ)| ≤
      (p : ℝ) * CM.run.control.failure ∧
    (∫ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) ∂CM.run.data.μ) -
        (∫ z, placedCount pieceN (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit)) ∂CN.run.data.μ) -
        (p : ℝ) * (CM.run.control.failure + CN.run.control.failure) ≤
      (∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) -
        (∫ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) ∂CN.run.data.μ)) ∧
    (∀ᵐ z ∂CM.run.data.μ, z ∈ CM.run.good →
      CM.experiment.OnOwnNoise z CM.horizon) ∧
    (∀ᵐ z ∂CN.run.data.μ, z ∈ CN.run.good →
      CN.experiment.OnOwnNoise z CN.horizon) :=
  ⟨result_05_16_clause_6_full_general CM.toNoise CN.toNoise pieceM pieceN codingM codingN slotM labM
    pM UM routeM releaseM actualUIM referenceUIM slotN labN pN UN routeN releaseN actualUIN
    referenceUIN,
    CM.onOwnNoise_of_good_of_exit containedCM inputExitCM,
    CN.onOwnNoise_of_good_of_exit containedCN inputExitCN⟩

/-- 05.16 clause 6 (16.1)–(16.3) with the decoded union (16.2); ORDER O20. Admission-and-adapter: CM
and CN, admitted applications (the master's and the novice's reconstruction trials), each with a
continuing-learning reference and its corridor control. Own conditions: for each, an injective
piece-to-content code (distinct pieces are distinct placement contents); the retained
configurations, a finite set of configuration indices, each configuration c with its set F_c of
correct pieces; the placement acts at native slots, and on the reference of every draw the placement
labels the decoder reads from the retained configurations: each label a piece of the retained union
(the recall policy places only retained configurations' pieces, no extra guess), no piece labelled
twice (the sensed record of a completed placement excludes it from the next), and at least as many
placement slots as pieces in the union; on the reference of every draw of the corridor event each
label a target window with its slot released inside it (the learned sequential placement guards); an
integrable actual count. Supplied step: none; the reference count is derived, not supplied.
Conclusion: (16.2) on the reference of every draw the count of distinct placed pieces is Q = |⋃_{c
retained} F_c|, and Q = Σ_c |F_c| when the retained configurations are disjoint; on every
realization each scored count is the number of distinct pieces placed; (16.3) each actual expected
count is within p·eps of its Q, and the actual master-minus-novice expected difference is at least
Q_M − Q_N − p(eps_M + eps_N). No worked compatible case: the builder's worlds deliver one schedule
and a run with native V reports on its actual run is not built. At constant noise this is the
corner; on the mind's own noise, result_05_16_clause_6_union_state. -/
@[clause "05.16" 6]
theorem result_05_16_clause_6_union (CM CN : AdmittedLearning Ω N n T Λ J)
    {mM mN p K : ℕ} (pieceM pieceN : Fin p → Fin N) (codingM : Function.Injective pieceM)
    (codingN : Function.Injective pieceN)
    (retainedM retainedN : Finset (Fin K)) (FM FN : Fin K → Finset (Fin p))
    (slotM : Fin mM → ℕ) (labM : Ω → Fin mM → Fin N) (pM UM : Ω → Fin mM → ℝ)
    (policyM : ∀ z j, labM z j ∈ (retainedM.biUnion FM).image pieceM)
    (freshM : ∀ z, Function.Injective (labM z))
    (completeM : (retainedM.biUnion FM).card ≤ mM)
    (routeM : ∀ z ∈ CM.run.good, ∀ j,
      LearningTargetWindow CM.run z (labM z j) (pM z j) (UM z j))
    (releaseM : ∀ z ∈ CM.run.good, ∀ j,
      pM z j ≤ (CM.run.schedule z).release (slotM j) ∧
        (CM.run.schedule z).release (slotM j) ≤ UM z j)
    (actualUIM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (CM.run.record (slotM j) z).2)) CM.run.data.μ)
    (slotN : Fin mN → ℕ) (labN : Ω → Fin mN → Fin N) (pN UN : Ω → Fin mN → ℝ)
    (policyN : ∀ z j, labN z j ∈ (retainedN.biUnion FN).image pieceN)
    (freshN : ∀ z, Function.Injective (labN z))
    (completeN : (retainedN.biUnion FN).card ≤ mN)
    (routeN : ∀ z ∈ CN.run.good, ∀ j,
      LearningTargetWindow CN.run z (labN z j) (pN z j) (UN z j))
    (releaseN : ∀ z ∈ CN.run.good, ∀ j,
      pN z j ≤ (CN.run.schedule z).release (slotN j) ∧
        (CN.run.schedule z).release (slotN j) ≤ UN z j)
    (actualUIN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (CN.run.record (slotN j) z).2)) CN.run.data.μ) :
    let QM : ℝ := (retainedM.biUnion FM).card
    let QN : ℝ := (retainedN.biUnion FN).card
    (∀ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) = QM) ∧
    (∀ z, placedCount pieceN (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit)) = QN) ∧
    ((∀ c ∈ retainedM, ∀ c' ∈ retainedM, c ≠ c' → Disjoint (FM c) (FM c')) →
      QM = ∑ c ∈ retainedM, ((FM c).card : ℝ)) ∧
    (∀ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CM.run.record (slotM j) z).2)
        (pieceM q))).image pieceM).card : ℝ)) ∧
    (∀ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CN.run.record (slotN j) z).2)
        (pieceN q))).image pieceN).card : ℝ)) ∧
    |(∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) - QM| ≤
      (p : ℝ) * CM.run.control.failure ∧
    |(∫ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) ∂CN.run.data.μ) - QN| ≤
      (p : ℝ) * CN.run.control.failure ∧
    QM - QN - (p : ℝ) * (CM.run.control.failure + CN.run.control.failure) ≤
      (∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) -
        (∫ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) ∂CN.run.data.μ) :=
  result_05_16_clause_6_union_general CM.toNoise CN.toNoise pieceM pieceN codingM codingN
    retainedM retainedN FM FN slotM labM pM UM policyM freshM completeM routeM releaseM actualUIM
    slotN labN pN UN policyN freshN completeN routeN releaseN actualUIN

/-- 05.16 clause 6 (16.1)–(16.3) with the decoded union (16.2), on the mind's own noise, on the
mind's own noise; ORDER O26 (O24's statement with no input exit). Admission-and-adapter: CM and CN,
admitted applications (the master's and the novice's reconstruction trials), each with a
continuing-learning reference and its corridor control. Own conditions: for each, an injective
piece-to-content code (distinct pieces are distinct placement contents); the retained
configurations, a finite set of configuration indices, each configuration c with its set F_c of
correct pieces; the placement acts at native slots, and on the reference of every draw the placement
labels the decoder reads from the retained configurations: each label a piece of the retained union
(the recall policy places only retained configurations' pieces, no extra guess), no piece labelled
twice (the sensed record of a completed placement excludes it from the next), and at least as many
placement slots as pieces in the union; on the reference of every draw of the corridor event each
label a target window with its slot released inside it (the learned sequential placement guards); an
integrable actual count. Supplied step: none; the reference count is derived, not supplied.
Conclusion: (16.2) on the reference of every draw the count of distinct placed pieces is Q = |⋃_{c
retained} F_c|, and Q = Σ_c |F_c| when the retained configurations are disjoint; on every
realization each scored count is the number of distinct pieces placed; (16.3) each actual expected
count is within p·eps of its Q, and the actual master-minus-novice expected difference is at least
Q_M − Q_N − p(eps_M + eps_N). No worked compatible case: the builder's worlds deliver one schedule
and a run with native V reports on its actual run is not built. No input exit (inputExit): the
control's input-exit allowance ε_u is zero, as on the Claim's own box: (14.1)–(14.4) stop on a
coefficient box that bounds the input (e ≤ e_*), and a known uniform input bound gives ε_u = 0
(02.20), so the control's world event has full mass. Each failure allowance eps is then (14.1)'s
budget for that run alone: min{1, Σ over the coordinates whose loading is not identically zero of
2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's source levels and G_c the experiment's
loading bound of row c over the truncation, the stopped bracket V_c = G_c²H. On the corridor's event
of each run the run is the mind's run on its own noise through H (`OnOwnNoise`: the bridge's state,
its noise the instance's amplitude at its own state, input and focus): the truncation contains the
corridor (`Contained`: radius at least B + C, clamp at least U, horizon at least H), so its exit
lies outside that event (`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.16" 6]
theorem result_05_16_clause_6_union_state (CM CN : StateLearning Ω N n T Λ J)
    {mM mN p K : ℕ} (pieceM pieceN : Fin p → Fin N) (codingM : Function.Injective pieceM)
    (codingN : Function.Injective pieceN)
    (retainedM retainedN : Finset (Fin K)) (FM FN : Fin K → Finset (Fin p))
    (slotM : Fin mM → ℕ) (labM : Ω → Fin mM → Fin N) (pM UM : Ω → Fin mM → ℝ)
    (policyM : ∀ z j, labM z j ∈ (retainedM.biUnion FM).image pieceM)
    (freshM : ∀ z, Function.Injective (labM z))
    (completeM : (retainedM.biUnion FM).card ≤ mM)
    (routeM : ∀ z ∈ CM.run.good, ∀ j,
      LearningTargetWindow CM.run z (labM z j) (pM z j) (UM z j))
    (releaseM : ∀ z ∈ CM.run.good, ∀ j,
      pM z j ≤ (CM.run.schedule z).release (slotM j) ∧
        (CM.run.schedule z).release (slotM j) ≤ UM z j)
    (actualUIM : Integrable (fun z ↦ placedCount pieceM
      (fun j ↦ (CM.run.record (slotM j) z).2)) CM.run.data.μ)
    (slotN : Fin mN → ℕ) (labN : Ω → Fin mN → Fin N) (pN UN : Ω → Fin mN → ℝ)
    (policyN : ∀ z j, labN z j ∈ (retainedN.biUnion FN).image pieceN)
    (freshN : ∀ z, Function.Injective (labN z))
    (completeN : (retainedN.biUnion FN).card ≤ mN)
    (routeN : ∀ z ∈ CN.run.good, ∀ j,
      LearningTargetWindow CN.run z (labN z j) (pN z j) (UN z j))
    (releaseN : ∀ z ∈ CN.run.good, ∀ j,
      pN z j ≤ (CN.run.schedule z).release (slotN j) ∧
        (CN.run.schedule z).release (slotN j) ≤ UN z j)
    (actualUIN : Integrable (fun z ↦ placedCount pieceN
      (fun j ↦ (CN.run.record (slotN j) z).2)) CN.run.data.μ)
    (containedCM : CM.Contained) (inputExitCM : CM.control.εu = 0)
    (containedCN : CN.Contained) (inputExitCN : CN.control.εu = 0) :
    (let QM : ℝ := (retainedM.biUnion FM).card
    let QN : ℝ := (retainedN.biUnion FN).card
    (∀ z, placedCount pieceM (fun j ↦ (Sum.inl (labM z j) : Fin N ⊕ Unit)) = QM) ∧
    (∀ z, placedCount pieceN (fun j ↦ (Sum.inl (labN z j) : Fin N ⊕ Unit)) = QN) ∧
    ((∀ c ∈ retainedM, ∀ c' ∈ retainedM, c ≠ c' → Disjoint (FM c) (FM c')) →
      QM = ∑ c ∈ retainedM, ((FM c).card : ℝ)) ∧
    (∀ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CM.run.record (slotM j) z).2)
        (pieceM q))).image pieceM).card : ℝ)) ∧
    (∀ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) =
      (((Finset.univ.filter (fun q ↦ reported (fun j ↦ (CN.run.record (slotN j) z).2)
        (pieceN q))).image pieceN).card : ℝ)) ∧
    |(∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) - QM| ≤
      (p : ℝ) * CM.run.control.failure ∧
    |(∫ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) ∂CN.run.data.μ) - QN| ≤
      (p : ℝ) * CN.run.control.failure ∧
    QM - QN - (p : ℝ) * (CM.run.control.failure + CN.run.control.failure) ≤
      (∫ z, placedCount pieceM (fun j ↦ (CM.run.record (slotM j) z).2) ∂CM.run.data.μ) -
        (∫ z, placedCount pieceN (fun j ↦ (CN.run.record (slotN j) z).2) ∂CN.run.data.μ)) ∧
    (∀ᵐ z ∂CM.run.data.μ, z ∈ CM.run.good →
      CM.experiment.OnOwnNoise z CM.horizon) ∧
    (∀ᵐ z ∂CN.run.data.μ, z ∈ CN.run.good →
      CN.experiment.OnOwnNoise z CN.horizon) :=
  ⟨result_05_16_clause_6_union_general CM.toNoise CN.toNoise pieceM pieceN codingM codingN
    retainedM retainedN FM FN slotM labM pM UM policyM freshM completeM routeM releaseM actualUIM
    slotN labN pN UN policyN freshN completeN routeN releaseN actualUIN,
    CM.onOwnNoise_of_good_of_exit containedCM inputExitCM,
    CN.onOwnNoise_of_good_of_exit containedCN inputExitCN⟩

/-- 05.23 clause 1 (23.1)–(23.5), the common decreasing curve; ORDER O18. Admission-and-adapter:
CA and CB, admitted applications at assigned follow-up delays DA ≤ DB, each with a
continuing-learning reference and its corridor control. Own conditions: for each, clause 2's own
conditions (the stratum's d details with cues, originals and replacements, the participant's own
report order, (23.1)'s link advantage and drift bounds, the report phase and reads, the target
support and floor, the early and late bounds, the slots released in the phases, the lab's coding
of the complete answer, and (23.4)'s competing-support law with distribution function F and
density bound L_K), for the same d, the same nondecreasing F, the same initial advantage w0 ≥ 0
and the same rewriting rate γ > 0. Supplied step: none; each run's bound (23.5) is clause 2's,
derived. Conclusion: the common curve d·F(w0e^(-γD)) never rises with the delay; each actual
expected coded count is within its error E of the curve at its delay; and when the curve's fall
exceeds EA+EB the actual count strictly falls. The same curve serves the shocking and the everyday
event, each run being either. No worked compatible case: the builder's worlds deliver one
schedule, while these trials need a randomized competing support and native V reports on the
actual run. -/
@[clause "05.23" 1]
theorem result_05_23_clause_1_full (CA CB : AdmittedLearning Ω N n T Λ J) {d : ℕ}
    (F : ℝ → ℝ) {w0 γ DA DB : ℝ} (hγ : 0 < γ) (hw0 : 0 ≤ w0) (hF : Monotone F)
    (hdelay : DA ≤ DB)
    (cueA origA replA : Fin d → Fin N) (orderA : Ω → Equiv.Perm (Fin d)) (KA : Fin d → Ω → ℝ)
    (pA : Ω → Fin d → ℝ) (codeA : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewA rwA κA ηA s0A s1A xbA bmA LKA BCA : ℝ}
    (hDA : 0 ≤ DA) (hDHA : DA ≤ CA.horizon) (hκA : 0 < κA) (hs0A : 0 < s0A)
    (hs01A : s0A ≤ s1A) (hewA : 0 ≤ ewA) (hrwA : 0 ≤ rwA) (hηA : 0 ≤ ηA)
    (hneA : ∀ j, origA j ≠ replA j)
    (houtA : ∀ j, CA.run.data.reads.outputs (origA j) = true ∧
      CA.run.data.reads.outputs (replA j) = true)
    (initialA : ∀ z ∈ CA.run.good, ∀ j, |CA.run.refCoordinate z (.inl (origA j, cueA j)) 0 -
      CA.run.refCoordinate z (.inl (replA j, cueA j)) 0 - w0| ≤ ewA)
    (coefficientsA : ∀ z ∈ CA.run.good, ∀ j, ∀ s ∈ Icc 0 DA,
      |CA.run.refDrift z s (.inl (origA j, cueA j)) - CA.run.refDrift z s (.inl (replA j, cueA j)) +
        γ * (CA.run.refCoordinate z (.inl (origA j, cueA j)) s -
          CA.run.refCoordinate z (.inl (replA j, cueA j)) s)| ≤ rwA)
    (phaseA : ∀ z ∈ CA.run.good, ∀ j, 0 ≤ pA z j ∧ pA z j + s1A ≤ CA.horizon)
    (readsA : ∀ z ∈ CA.run.good, ∀ j, ∀ t ∈ Icc (pA z j) (pA z j + s1A),
      CA.run.score z (origA j) t = CA.run.refAct z (origA j) t ∧
        CA.run.score z (replA j) t = CA.run.refAct z (replA j) t)
    (commonStartA : ∀ z ∈ CA.run.good, ∀ j,
      CA.run.refAct z (origA j) (pA z j) = xbA ∧ CA.run.refAct z (replA j) (pA z j) = xbA)
    (supportA : ∀ z ∈ CA.run.good, ∀ j, ∀ s ∈ Ioc (pA z j) (pA z j + s1A),
      |(CA.reference z).target (origA j) s - (CA.reference z).target (replA j) s -
        κA * (CA.run.refCoordinate z (.inl (origA j, cueA j)) DA -
          CA.run.refCoordinate z (.inl (replA j, cueA j)) DA - KA j z)| ≤ ηA)
    (floorA : ∀ z ∈ CA.run.good, ∀ j, ∀ s ∈ Ioc (pA z j) (pA z j + s1A),
      bmA ≤ (CA.reference z).target (origA j) s ∧ bmA ≤ (CA.reference z).target (replA j) s)
    (earlyA : xbA < CA.run.data.reads.actionBar - CA.run.error ∧
      referenceActivity CA.experiment.data.data.activity.ν
        (1 - CA.experiment.data.data.activity.g) xbA s0A < CA.run.data.reads.actionBar -
          CA.run.error)
    (lateA : CA.run.data.reads.actionBar + CA.run.error ≤
      referenceActivity CA.experiment.data.data.activity.ν bmA xbA s1A)
    (othersA : ∀ z ∈ CA.run.good, ∀ j, ∀ o, o ≠ origA j → o ≠ replA j →
      CA.run.data.reads.outputs o = true → ∀ t ∈ Icc (pA z j) (pA z j + s1A),
        CA.run.score z o t < CA.run.data.reads.actionBar - CA.run.error)
    (releaseA : ∀ z ∈ CA.run.good, ∀ j, pA z j ≤ (CA.run.schedule z).release ((orderA z).symm j) ∧
      (CA.run.schedule z).release ((orderA z).symm j) ≤ pA z j + s1A)
    (hcodeA : Measurable codeA) (hBCA : (d : ℝ) ≤ BCA) (boundedA : ∀ v, 0 ≤ codeA v ∧ codeA v ≤ BCA)
    (codingA : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origA (π k)) ∨ v k = .inl (replA (π k))) →
        codeA v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origA (π k))).card : ℝ))
    (hKA : ∀ j, Measurable (KA j))
    (lawA : ∀ j, CA.run.data.μ.real {z | KA j z ≤ w0 * Real.exp (-γ * DA)} =
      F (w0 * Real.exp (-γ * DA)))
    (densityA : ∀ j, ∀ u v, u ≤ v → CA.run.data.μ.real {z | KA j z ∈ Icc u v} ≤ LKA * (v - u))
    (cueB origB replB : Fin d → Fin N) (orderB : Ω → Equiv.Perm (Fin d)) (KB : Fin d → Ω → ℝ)
    (pB : Ω → Fin d → ℝ) (codeB : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewB rwB κB ηB s0B s1B xbB bmB LKB BCB : ℝ}
    (hDB : 0 ≤ DB) (hDHB : DB ≤ CB.horizon) (hκB : 0 < κB) (hs0B : 0 < s0B)
    (hs01B : s0B ≤ s1B) (hewB : 0 ≤ ewB) (hrwB : 0 ≤ rwB) (hηB : 0 ≤ ηB)
    (hneB : ∀ j, origB j ≠ replB j)
    (houtB : ∀ j, CB.run.data.reads.outputs (origB j) = true ∧
      CB.run.data.reads.outputs (replB j) = true)
    (initialB : ∀ z ∈ CB.run.good, ∀ j, |CB.run.refCoordinate z (.inl (origB j, cueB j)) 0 -
      CB.run.refCoordinate z (.inl (replB j, cueB j)) 0 - w0| ≤ ewB)
    (coefficientsB : ∀ z ∈ CB.run.good, ∀ j, ∀ s ∈ Icc 0 DB,
      |CB.run.refDrift z s (.inl (origB j, cueB j)) - CB.run.refDrift z s (.inl (replB j, cueB j)) +
        γ * (CB.run.refCoordinate z (.inl (origB j, cueB j)) s -
          CB.run.refCoordinate z (.inl (replB j, cueB j)) s)| ≤ rwB)
    (phaseB : ∀ z ∈ CB.run.good, ∀ j, 0 ≤ pB z j ∧ pB z j + s1B ≤ CB.horizon)
    (readsB : ∀ z ∈ CB.run.good, ∀ j, ∀ t ∈ Icc (pB z j) (pB z j + s1B),
      CB.run.score z (origB j) t = CB.run.refAct z (origB j) t ∧
        CB.run.score z (replB j) t = CB.run.refAct z (replB j) t)
    (commonStartB : ∀ z ∈ CB.run.good, ∀ j,
      CB.run.refAct z (origB j) (pB z j) = xbB ∧ CB.run.refAct z (replB j) (pB z j) = xbB)
    (supportB : ∀ z ∈ CB.run.good, ∀ j, ∀ s ∈ Ioc (pB z j) (pB z j + s1B),
      |(CB.reference z).target (origB j) s - (CB.reference z).target (replB j) s -
        κB * (CB.run.refCoordinate z (.inl (origB j, cueB j)) DB -
          CB.run.refCoordinate z (.inl (replB j, cueB j)) DB - KB j z)| ≤ ηB)
    (floorB : ∀ z ∈ CB.run.good, ∀ j, ∀ s ∈ Ioc (pB z j) (pB z j + s1B),
      bmB ≤ (CB.reference z).target (origB j) s ∧ bmB ≤ (CB.reference z).target (replB j) s)
    (earlyB : xbB < CB.run.data.reads.actionBar - CB.run.error ∧
      referenceActivity CB.experiment.data.data.activity.ν
        (1 - CB.experiment.data.data.activity.g) xbB s0B < CB.run.data.reads.actionBar -
          CB.run.error)
    (lateB : CB.run.data.reads.actionBar + CB.run.error ≤
      referenceActivity CB.experiment.data.data.activity.ν bmB xbB s1B)
    (othersB : ∀ z ∈ CB.run.good, ∀ j, ∀ o, o ≠ origB j → o ≠ replB j →
      CB.run.data.reads.outputs o = true → ∀ t ∈ Icc (pB z j) (pB z j + s1B),
        CB.run.score z o t < CB.run.data.reads.actionBar - CB.run.error)
    (releaseB : ∀ z ∈ CB.run.good, ∀ j, pB z j ≤ (CB.run.schedule z).release ((orderB z).symm j) ∧
      (CB.run.schedule z).release ((orderB z).symm j) ≤ pB z j + s1B)
    (hcodeB : Measurable codeB) (hBCB : (d : ℝ) ≤ BCB) (boundedB : ∀ v, 0 ≤ codeB v ∧ codeB v ≤ BCB)
    (codingB : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origB (π k)) ∨ v k = .inl (replB (π k))) →
        codeB v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origB (π k))).card : ℝ))
    (hKB : ∀ j, Measurable (KB j))
    (lawB : ∀ j, CB.run.data.μ.real {z | KB j z ≤ w0 * Real.exp (-γ * DB)} =
      F (w0 * Real.exp (-γ * DB)))
    (densityB : ∀ j, ∀ u v, u ≤ v → CB.run.data.μ.real {z | KB j z ∈ Icc u v} ≤ LKB * (v - u))
    :
    (d : ℝ) * F (w0 * Real.exp (-γ * DB)) ≤ (d : ℝ) * F (w0 * Real.exp (-γ * DA)) ∧
    |(∫ z, codeA (fun k ↦ (CA.run.record k z).2) ∂CA.run.data.μ) - d * F (w0 * Real.exp (-γ * DA))|
      ≤
      2 * d * LKA * ((ewA * Real.exp (-γ * DA) + rwA / γ * (1 - Real.exp (-γ * DA))) +
        (ηA + 2 * CA.run.error /
          (1 - Real.exp (-CA.experiment.data.data.activity.ν * s0A))) / κA) +
      BCA * CA.run.control.failure ∧
    |(∫ z, codeB (fun k ↦ (CB.run.record k z).2) ∂CB.run.data.μ) - d * F (w0 * Real.exp (-γ * DB))|
      ≤
      2 * d * LKB * ((ewB * Real.exp (-γ * DB) + rwB / γ * (1 - Real.exp (-γ * DB))) +
        (ηB + 2 * CB.run.error /
          (1 - Real.exp (-CB.experiment.data.data.activity.ν * s0B))) / κB) +
      BCB * CB.run.control.failure ∧
    ((2 * d * LKA * ((ewA * Real.exp (-γ * DA) + rwA / γ * (1 - Real.exp (-γ * DA))) +
        (ηA + 2 * CA.run.error /
          (1 - Real.exp (-CA.experiment.data.data.activity.ν * s0A))) / κA) +
      BCA * CA.run.control.failure) + (2 * d * LKB * ((ewB * Real.exp (-γ * DB) + rwB / γ * (1 -
        Real.exp (-γ * DB))) +
        (ηB + 2 * CB.run.error /
          (1 - Real.exp (-CB.experiment.data.data.activity.ν * s0B))) / κB) +
      BCB * CB.run.control.failure) <
      (d : ℝ) * (F (w0 * Real.exp (-γ * DA)) - F (w0 * Real.exp (-γ * DB))) →
      (∫ z, codeB (fun k ↦ (CB.run.record k z).2) ∂CB.run.data.μ) < (∫ z, codeA (fun k ↦
        (CA.run.record k z).2) ∂CA.run.data.μ)) :=
  result_05_23_clause_1_full_general CA.toNoise CB.toNoise F hγ hw0 hF hdelay
    cueA origA replA orderA KA pA codeA hDA hDHA hκA hs0A hs01A hewA hrwA hηA hneA houtA initialA
      coefficientsA phaseA readsA commonStartA supportA floorA earlyA lateA othersA releaseA hcodeA
      hBCA boundedA codingA hKA lawA densityA
    cueB origB replB orderB KB pB codeB hDB hDHB hκB hs0B hs01B hewB hrwB hηB hneB houtB initialB
      coefficientsB phaseB readsB commonStartB supportB floorB earlyB lateB othersB releaseB hcodeB
      hBCB boundedB codingB hKB lawB densityB

/-- 05.23 clause 7 (the general-noise remainder: clause 1's statement (23.1)–(23.5), the common
decreasing curve, on the mind's own noise); ORDER O26 (O24's statement with no input exit).
Admission-and-adapter, on the mind's own noise (each experiment an admitted instance whose noise
amplitude reads its state, input and focus, C3, with its ground, world, square-integrable start, the
bridge's truncation radius and input clamp, and each row's loading bound over the truncation): CA
and CB, admitted applications at assigned follow-up delays DA ≤ DB, each with a continuing-learning
reference and its corridor control. Own conditions: for each, clause 2's own conditions (the
stratum's d details with cues, originals and replacements, the participant's own report order,
(23.1)'s link advantage and drift bounds, the report phase and reads, the target support and floor,
the early and late bounds, the slots released in the phases, the lab's coding of the complete
answer, and (23.4)'s competing-support law with distribution function F and density bound L_K), for
the same d, the same nondecreasing F, the same initial advantage w0 ≥ 0 and the same rewriting rate
γ > 0. Supplied step: none; each run's bound (23.5) is clause 2's, derived. Conclusion: the common
curve d·F(w0e^(-γD)) never rises with the delay; each actual expected coded count is within its
error E of the curve at its delay; and when the curve's fall exceeds EA+EB the actual count strictly
falls. The same curve serves the shocking and the everyday event, each run being either. No worked
compatible case: the builder's worlds deliver one schedule, while these trials need a randomized
competing support and native V reports on the actual run. No input exit (inputExit): the control's
input-exit allowance ε_u is zero, as on the Claim's own box: (14.1)–(14.4) stop on a coefficient box
that bounds the input (e ≤ e_*), and a known uniform input bound gives ε_u = 0 (02.20), so the
control's world event has full mass. Each failure allowance eps is then (14.1)'s budget for that run
alone: min{1, Σ over the coordinates whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))},
b_c the allowance at the control's source levels and G_c the experiment's loading bound of row c
over the truncation, the stopped bracket V_c = G_c²H. On the corridor's event of each run the run is
the mind's run on its own noise through H (`OnOwnNoise`: the bridge's state, its noise the
instance's amplitude at its own state, input and focus): the truncation contains the corridor
(`Contained`: radius at least B + C, clamp at least U, horizon at least H), so its exit lies outside
that event (`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.23" 7]
theorem result_05_23_clause_1_full_state (CA CB : StateLearning Ω N n T Λ J) {d : ℕ}
    (F : ℝ → ℝ) {w0 γ DA DB : ℝ} (hγ : 0 < γ) (hw0 : 0 ≤ w0) (hF : Monotone F)
    (hdelay : DA ≤ DB)
    (cueA origA replA : Fin d → Fin N) (orderA : Ω → Equiv.Perm (Fin d)) (KA : Fin d → Ω → ℝ)
    (pA : Ω → Fin d → ℝ) (codeA : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewA rwA κA ηA s0A s1A xbA bmA LKA BCA : ℝ}
    (hDA : 0 ≤ DA) (hDHA : DA ≤ CA.horizon) (hκA : 0 < κA) (hs0A : 0 < s0A)
    (hs01A : s0A ≤ s1A) (hewA : 0 ≤ ewA) (hrwA : 0 ≤ rwA) (hηA : 0 ≤ ηA)
    (hneA : ∀ j, origA j ≠ replA j)
    (houtA : ∀ j, CA.run.data.reads.outputs (origA j) = true ∧
      CA.run.data.reads.outputs (replA j) = true)
    (initialA : ∀ z ∈ CA.run.good, ∀ j, |CA.run.refCoordinate z (.inl (origA j, cueA j)) 0 -
      CA.run.refCoordinate z (.inl (replA j, cueA j)) 0 - w0| ≤ ewA)
    (coefficientsA : ∀ z ∈ CA.run.good, ∀ j, ∀ s ∈ Icc 0 DA,
      |CA.run.refDrift z s (.inl (origA j, cueA j)) - CA.run.refDrift z s (.inl (replA j, cueA j)) +
        γ * (CA.run.refCoordinate z (.inl (origA j, cueA j)) s -
          CA.run.refCoordinate z (.inl (replA j, cueA j)) s)| ≤ rwA)
    (phaseA : ∀ z ∈ CA.run.good, ∀ j, 0 ≤ pA z j ∧ pA z j + s1A ≤ CA.horizon)
    (readsA : ∀ z ∈ CA.run.good, ∀ j, ∀ t ∈ Icc (pA z j) (pA z j + s1A),
      CA.run.score z (origA j) t = CA.run.refAct z (origA j) t ∧
        CA.run.score z (replA j) t = CA.run.refAct z (replA j) t)
    (commonStartA : ∀ z ∈ CA.run.good, ∀ j,
      CA.run.refAct z (origA j) (pA z j) = xbA ∧ CA.run.refAct z (replA j) (pA z j) = xbA)
    (supportA : ∀ z ∈ CA.run.good, ∀ j, ∀ s ∈ Ioc (pA z j) (pA z j + s1A),
      |(CA.reference z).target (origA j) s - (CA.reference z).target (replA j) s -
        κA * (CA.run.refCoordinate z (.inl (origA j, cueA j)) DA -
          CA.run.refCoordinate z (.inl (replA j, cueA j)) DA - KA j z)| ≤ ηA)
    (floorA : ∀ z ∈ CA.run.good, ∀ j, ∀ s ∈ Ioc (pA z j) (pA z j + s1A),
      bmA ≤ (CA.reference z).target (origA j) s ∧ bmA ≤ (CA.reference z).target (replA j) s)
    (earlyA : xbA < CA.run.data.reads.actionBar - CA.run.error ∧
      referenceActivity CA.experiment.data.data.activity.ν
        (1 - CA.experiment.data.data.activity.g) xbA s0A < CA.run.data.reads.actionBar -
          CA.run.error)
    (lateA : CA.run.data.reads.actionBar + CA.run.error ≤
      referenceActivity CA.experiment.data.data.activity.ν bmA xbA s1A)
    (othersA : ∀ z ∈ CA.run.good, ∀ j, ∀ o, o ≠ origA j → o ≠ replA j →
      CA.run.data.reads.outputs o = true → ∀ t ∈ Icc (pA z j) (pA z j + s1A),
        CA.run.score z o t < CA.run.data.reads.actionBar - CA.run.error)
    (releaseA : ∀ z ∈ CA.run.good, ∀ j, pA z j ≤ (CA.run.schedule z).release ((orderA z).symm j) ∧
      (CA.run.schedule z).release ((orderA z).symm j) ≤ pA z j + s1A)
    (hcodeA : Measurable codeA) (hBCA : (d : ℝ) ≤ BCA) (boundedA : ∀ v, 0 ≤ codeA v ∧ codeA v ≤ BCA)
    (codingA : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origA (π k)) ∨ v k = .inl (replA (π k))) →
        codeA v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origA (π k))).card : ℝ))
    (hKA : ∀ j, Measurable (KA j))
    (lawA : ∀ j, CA.run.data.μ.real {z | KA j z ≤ w0 * Real.exp (-γ * DA)} =
      F (w0 * Real.exp (-γ * DA)))
    (densityA : ∀ j, ∀ u v, u ≤ v → CA.run.data.μ.real {z | KA j z ∈ Icc u v} ≤ LKA * (v - u))
    (cueB origB replB : Fin d → Fin N) (orderB : Ω → Equiv.Perm (Fin d)) (KB : Fin d → Ω → ℝ)
    (pB : Ω → Fin d → ℝ) (codeB : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewB rwB κB ηB s0B s1B xbB bmB LKB BCB : ℝ}
    (hDB : 0 ≤ DB) (hDHB : DB ≤ CB.horizon) (hκB : 0 < κB) (hs0B : 0 < s0B)
    (hs01B : s0B ≤ s1B) (hewB : 0 ≤ ewB) (hrwB : 0 ≤ rwB) (hηB : 0 ≤ ηB)
    (hneB : ∀ j, origB j ≠ replB j)
    (houtB : ∀ j, CB.run.data.reads.outputs (origB j) = true ∧
      CB.run.data.reads.outputs (replB j) = true)
    (initialB : ∀ z ∈ CB.run.good, ∀ j, |CB.run.refCoordinate z (.inl (origB j, cueB j)) 0 -
      CB.run.refCoordinate z (.inl (replB j, cueB j)) 0 - w0| ≤ ewB)
    (coefficientsB : ∀ z ∈ CB.run.good, ∀ j, ∀ s ∈ Icc 0 DB,
      |CB.run.refDrift z s (.inl (origB j, cueB j)) - CB.run.refDrift z s (.inl (replB j, cueB j)) +
        γ * (CB.run.refCoordinate z (.inl (origB j, cueB j)) s -
          CB.run.refCoordinate z (.inl (replB j, cueB j)) s)| ≤ rwB)
    (phaseB : ∀ z ∈ CB.run.good, ∀ j, 0 ≤ pB z j ∧ pB z j + s1B ≤ CB.horizon)
    (readsB : ∀ z ∈ CB.run.good, ∀ j, ∀ t ∈ Icc (pB z j) (pB z j + s1B),
      CB.run.score z (origB j) t = CB.run.refAct z (origB j) t ∧
        CB.run.score z (replB j) t = CB.run.refAct z (replB j) t)
    (commonStartB : ∀ z ∈ CB.run.good, ∀ j,
      CB.run.refAct z (origB j) (pB z j) = xbB ∧ CB.run.refAct z (replB j) (pB z j) = xbB)
    (supportB : ∀ z ∈ CB.run.good, ∀ j, ∀ s ∈ Ioc (pB z j) (pB z j + s1B),
      |(CB.reference z).target (origB j) s - (CB.reference z).target (replB j) s -
        κB * (CB.run.refCoordinate z (.inl (origB j, cueB j)) DB -
          CB.run.refCoordinate z (.inl (replB j, cueB j)) DB - KB j z)| ≤ ηB)
    (floorB : ∀ z ∈ CB.run.good, ∀ j, ∀ s ∈ Ioc (pB z j) (pB z j + s1B),
      bmB ≤ (CB.reference z).target (origB j) s ∧ bmB ≤ (CB.reference z).target (replB j) s)
    (earlyB : xbB < CB.run.data.reads.actionBar - CB.run.error ∧
      referenceActivity CB.experiment.data.data.activity.ν
        (1 - CB.experiment.data.data.activity.g) xbB s0B < CB.run.data.reads.actionBar -
          CB.run.error)
    (lateB : CB.run.data.reads.actionBar + CB.run.error ≤
      referenceActivity CB.experiment.data.data.activity.ν bmB xbB s1B)
    (othersB : ∀ z ∈ CB.run.good, ∀ j, ∀ o, o ≠ origB j → o ≠ replB j →
      CB.run.data.reads.outputs o = true → ∀ t ∈ Icc (pB z j) (pB z j + s1B),
        CB.run.score z o t < CB.run.data.reads.actionBar - CB.run.error)
    (releaseB : ∀ z ∈ CB.run.good, ∀ j, pB z j ≤ (CB.run.schedule z).release ((orderB z).symm j) ∧
      (CB.run.schedule z).release ((orderB z).symm j) ≤ pB z j + s1B)
    (hcodeB : Measurable codeB) (hBCB : (d : ℝ) ≤ BCB) (boundedB : ∀ v, 0 ≤ codeB v ∧ codeB v ≤ BCB)
    (codingB : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origB (π k)) ∨ v k = .inl (replB (π k))) →
        codeB v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origB (π k))).card : ℝ))
    (hKB : ∀ j, Measurable (KB j))
    (lawB : ∀ j, CB.run.data.μ.real {z | KB j z ≤ w0 * Real.exp (-γ * DB)} =
      F (w0 * Real.exp (-γ * DB)))
    (densityB : ∀ j, ∀ u v, u ≤ v → CB.run.data.μ.real {z | KB j z ∈ Icc u v} ≤ LKB * (v - u))
   
    (containedCA : CA.Contained) (inputExitCA : CA.control.εu = 0)
    (containedCB : CB.Contained) (inputExitCB : CB.control.εu = 0) :
    ((d : ℝ) * F (w0 * Real.exp (-γ * DB)) ≤ (d : ℝ) * F (w0 * Real.exp (-γ * DA)) ∧
    |(∫ z, codeA (fun k ↦ (CA.run.record k z).2) ∂CA.run.data.μ) - d * F (w0 * Real.exp (-γ * DA))|
      ≤
      2 * d * LKA * ((ewA * Real.exp (-γ * DA) + rwA / γ * (1 - Real.exp (-γ * DA))) +
        (ηA + 2 * CA.run.error /
          (1 - Real.exp (-CA.experiment.data.data.activity.ν * s0A))) / κA) +
      BCA * CA.run.control.failure ∧
    |(∫ z, codeB (fun k ↦ (CB.run.record k z).2) ∂CB.run.data.μ) - d * F (w0 * Real.exp (-γ * DB))|
      ≤
      2 * d * LKB * ((ewB * Real.exp (-γ * DB) + rwB / γ * (1 - Real.exp (-γ * DB))) +
        (ηB + 2 * CB.run.error /
          (1 - Real.exp (-CB.experiment.data.data.activity.ν * s0B))) / κB) +
      BCB * CB.run.control.failure ∧
    ((2 * d * LKA * ((ewA * Real.exp (-γ * DA) + rwA / γ * (1 - Real.exp (-γ * DA))) +
        (ηA + 2 * CA.run.error /
          (1 - Real.exp (-CA.experiment.data.data.activity.ν * s0A))) / κA) +
      BCA * CA.run.control.failure) + (2 * d * LKB * ((ewB * Real.exp (-γ * DB) + rwB / γ * (1 -
        Real.exp (-γ * DB))) +
        (ηB + 2 * CB.run.error /
          (1 - Real.exp (-CB.experiment.data.data.activity.ν * s0B))) / κB) +
      BCB * CB.run.control.failure) <
      (d : ℝ) * (F (w0 * Real.exp (-γ * DA)) - F (w0 * Real.exp (-γ * DB))) →
      (∫ z, codeB (fun k ↦ (CB.run.record k z).2) ∂CB.run.data.μ) < (∫ z, codeA (fun k ↦
        (CA.run.record k z).2) ∂CA.run.data.μ))) ∧
    (∀ᵐ z ∂CA.run.data.μ, z ∈ CA.run.good →
      CA.experiment.OnOwnNoise z CA.horizon) ∧
    (∀ᵐ z ∂CB.run.data.μ, z ∈ CB.run.good →
      CB.experiment.OnOwnNoise z CB.horizon) :=
  ⟨result_05_23_clause_1_full_general CA.toNoise CB.toNoise F hγ hw0 hF hdelay
    cueA origA replA orderA KA pA codeA hDA hDHA hκA hs0A hs01A hewA hrwA hηA hneA houtA initialA
      coefficientsA phaseA readsA commonStartA supportA floorA earlyA lateA othersA releaseA hcodeA
      hBCA boundedA codingA hKA lawA densityA
    cueB origB replB orderB KB pB codeB hDB hDHB hκB hs0B hs01B hewB hrwB hηB hneB houtB initialB
      coefficientsB phaseB readsB commonStartB supportB floorB earlyB lateB othersB releaseB hcodeB
      hBCB boundedB codingB hKB lawB densityB,
    CA.onOwnNoise_of_good_of_exit containedCA inputExitCA,
    CB.onOwnNoise_of_good_of_exit containedCB inputExitCB⟩

/-- 05.23 clause 3 (23.1)–(23.5), paired 2E; ORDER O18. Admission-and-adapter: CH and CL,
admitted applications (the shocking and the everyday event) at the same assigned delay D, each
with a continuing-learning reference and its corridor control. Own conditions: for each, clause
2's own conditions for the same d, curve F, initial advantage w0 and rewriting rate γ > 0.
Supplied step: none; each run's bound (23.5) is clause 2's, derived. Conclusion: each actual
expected coded count is within its error of the same value d·F(w0e^(-γD)), and the two counts
differ by at most EH+EL, twice the error when the errors match. No worked compatible case: the
builder's worlds deliver one schedule, while these trials need a randomized competing support and
native V reports on the actual run. -/
@[clause "05.23" 3]
theorem result_05_23_clause_3_full (CH CL : AdmittedLearning Ω N n T Λ J) {d : ℕ}
    (F : ℝ → ℝ) {w0 γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D)
    (cueH origH replH : Fin d → Fin N) (orderH : Ω → Equiv.Perm (Fin d)) (KH : Fin d → Ω → ℝ)
    (pH : Ω → Fin d → ℝ) (codeH : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewH rwH κH ηH s0H s1H xbH bmH LKH BCH : ℝ}
    (hDHH : D ≤ CH.horizon) (hκH : 0 < κH) (hs0H : 0 < s0H)
    (hs01H : s0H ≤ s1H) (hewH : 0 ≤ ewH) (hrwH : 0 ≤ rwH) (hηH : 0 ≤ ηH)
    (hneH : ∀ j, origH j ≠ replH j)
    (houtH : ∀ j, CH.run.data.reads.outputs (origH j) = true ∧
      CH.run.data.reads.outputs (replH j) = true)
    (initialH : ∀ z ∈ CH.run.good, ∀ j, |CH.run.refCoordinate z (.inl (origH j, cueH j)) 0 -
      CH.run.refCoordinate z (.inl (replH j, cueH j)) 0 - w0| ≤ ewH)
    (coefficientsH : ∀ z ∈ CH.run.good, ∀ j, ∀ s ∈ Icc 0 D,
      |CH.run.refDrift z s (.inl (origH j, cueH j)) - CH.run.refDrift z s (.inl (replH j, cueH j)) +
        γ * (CH.run.refCoordinate z (.inl (origH j, cueH j)) s -
          CH.run.refCoordinate z (.inl (replH j, cueH j)) s)| ≤ rwH)
    (phaseH : ∀ z ∈ CH.run.good, ∀ j, 0 ≤ pH z j ∧ pH z j + s1H ≤ CH.horizon)
    (readsH : ∀ z ∈ CH.run.good, ∀ j, ∀ t ∈ Icc (pH z j) (pH z j + s1H),
      CH.run.score z (origH j) t = CH.run.refAct z (origH j) t ∧
        CH.run.score z (replH j) t = CH.run.refAct z (replH j) t)
    (commonStartH : ∀ z ∈ CH.run.good, ∀ j,
      CH.run.refAct z (origH j) (pH z j) = xbH ∧ CH.run.refAct z (replH j) (pH z j) = xbH)
    (supportH : ∀ z ∈ CH.run.good, ∀ j, ∀ s ∈ Ioc (pH z j) (pH z j + s1H),
      |(CH.reference z).target (origH j) s - (CH.reference z).target (replH j) s -
        κH * (CH.run.refCoordinate z (.inl (origH j, cueH j)) D -
          CH.run.refCoordinate z (.inl (replH j, cueH j)) D - KH j z)| ≤ ηH)
    (floorH : ∀ z ∈ CH.run.good, ∀ j, ∀ s ∈ Ioc (pH z j) (pH z j + s1H),
      bmH ≤ (CH.reference z).target (origH j) s ∧ bmH ≤ (CH.reference z).target (replH j) s)
    (earlyH : xbH < CH.run.data.reads.actionBar - CH.run.error ∧
      referenceActivity CH.experiment.data.data.activity.ν
        (1 - CH.experiment.data.data.activity.g) xbH s0H < CH.run.data.reads.actionBar -
          CH.run.error)
    (lateH : CH.run.data.reads.actionBar + CH.run.error ≤
      referenceActivity CH.experiment.data.data.activity.ν bmH xbH s1H)
    (othersH : ∀ z ∈ CH.run.good, ∀ j, ∀ o, o ≠ origH j → o ≠ replH j →
      CH.run.data.reads.outputs o = true → ∀ t ∈ Icc (pH z j) (pH z j + s1H),
        CH.run.score z o t < CH.run.data.reads.actionBar - CH.run.error)
    (releaseH : ∀ z ∈ CH.run.good, ∀ j, pH z j ≤ (CH.run.schedule z).release ((orderH z).symm j) ∧
      (CH.run.schedule z).release ((orderH z).symm j) ≤ pH z j + s1H)
    (hcodeH : Measurable codeH) (hBCH : (d : ℝ) ≤ BCH) (boundedH : ∀ v, 0 ≤ codeH v ∧ codeH v ≤ BCH)
    (codingH : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origH (π k)) ∨ v k = .inl (replH (π k))) →
        codeH v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origH (π k))).card : ℝ))
    (hKH : ∀ j, Measurable (KH j))
    (lawH : ∀ j, CH.run.data.μ.real {z | KH j z ≤ w0 * Real.exp (-γ * D)} =
      F (w0 * Real.exp (-γ * D)))
    (densityH : ∀ j, ∀ u v, u ≤ v → CH.run.data.μ.real {z | KH j z ∈ Icc u v} ≤ LKH * (v - u))
    (cueL origL replL : Fin d → Fin N) (orderL : Ω → Equiv.Perm (Fin d)) (KL : Fin d → Ω → ℝ)
    (pL : Ω → Fin d → ℝ) (codeL : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewL rwL κL ηL s0L s1L xbL bmL LKL BCL : ℝ}
    (hDHL : D ≤ CL.horizon) (hκL : 0 < κL) (hs0L : 0 < s0L)
    (hs01L : s0L ≤ s1L) (hewL : 0 ≤ ewL) (hrwL : 0 ≤ rwL) (hηL : 0 ≤ ηL)
    (hneL : ∀ j, origL j ≠ replL j)
    (houtL : ∀ j, CL.run.data.reads.outputs (origL j) = true ∧
      CL.run.data.reads.outputs (replL j) = true)
    (initialL : ∀ z ∈ CL.run.good, ∀ j, |CL.run.refCoordinate z (.inl (origL j, cueL j)) 0 -
      CL.run.refCoordinate z (.inl (replL j, cueL j)) 0 - w0| ≤ ewL)
    (coefficientsL : ∀ z ∈ CL.run.good, ∀ j, ∀ s ∈ Icc 0 D,
      |CL.run.refDrift z s (.inl (origL j, cueL j)) - CL.run.refDrift z s (.inl (replL j, cueL j)) +
        γ * (CL.run.refCoordinate z (.inl (origL j, cueL j)) s -
          CL.run.refCoordinate z (.inl (replL j, cueL j)) s)| ≤ rwL)
    (phaseL : ∀ z ∈ CL.run.good, ∀ j, 0 ≤ pL z j ∧ pL z j + s1L ≤ CL.horizon)
    (readsL : ∀ z ∈ CL.run.good, ∀ j, ∀ t ∈ Icc (pL z j) (pL z j + s1L),
      CL.run.score z (origL j) t = CL.run.refAct z (origL j) t ∧
        CL.run.score z (replL j) t = CL.run.refAct z (replL j) t)
    (commonStartL : ∀ z ∈ CL.run.good, ∀ j,
      CL.run.refAct z (origL j) (pL z j) = xbL ∧ CL.run.refAct z (replL j) (pL z j) = xbL)
    (supportL : ∀ z ∈ CL.run.good, ∀ j, ∀ s ∈ Ioc (pL z j) (pL z j + s1L),
      |(CL.reference z).target (origL j) s - (CL.reference z).target (replL j) s -
        κL * (CL.run.refCoordinate z (.inl (origL j, cueL j)) D -
          CL.run.refCoordinate z (.inl (replL j, cueL j)) D - KL j z)| ≤ ηL)
    (floorL : ∀ z ∈ CL.run.good, ∀ j, ∀ s ∈ Ioc (pL z j) (pL z j + s1L),
      bmL ≤ (CL.reference z).target (origL j) s ∧ bmL ≤ (CL.reference z).target (replL j) s)
    (earlyL : xbL < CL.run.data.reads.actionBar - CL.run.error ∧
      referenceActivity CL.experiment.data.data.activity.ν
        (1 - CL.experiment.data.data.activity.g) xbL s0L < CL.run.data.reads.actionBar -
          CL.run.error)
    (lateL : CL.run.data.reads.actionBar + CL.run.error ≤
      referenceActivity CL.experiment.data.data.activity.ν bmL xbL s1L)
    (othersL : ∀ z ∈ CL.run.good, ∀ j, ∀ o, o ≠ origL j → o ≠ replL j →
      CL.run.data.reads.outputs o = true → ∀ t ∈ Icc (pL z j) (pL z j + s1L),
        CL.run.score z o t < CL.run.data.reads.actionBar - CL.run.error)
    (releaseL : ∀ z ∈ CL.run.good, ∀ j, pL z j ≤ (CL.run.schedule z).release ((orderL z).symm j) ∧
      (CL.run.schedule z).release ((orderL z).symm j) ≤ pL z j + s1L)
    (hcodeL : Measurable codeL) (hBCL : (d : ℝ) ≤ BCL) (boundedL : ∀ v, 0 ≤ codeL v ∧ codeL v ≤ BCL)
    (codingL : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origL (π k)) ∨ v k = .inl (replL (π k))) →
        codeL v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origL (π k))).card : ℝ))
    (hKL : ∀ j, Measurable (KL j))
    (lawL : ∀ j, CL.run.data.μ.real {z | KL j z ≤ w0 * Real.exp (-γ * D)} =
      F (w0 * Real.exp (-γ * D)))
    (densityL : ∀ j, ∀ u v, u ≤ v → CL.run.data.μ.real {z | KL j z ∈ Icc u v} ≤ LKL * (v - u))
    :
    |(∫ z, codeH (fun k ↦ (CH.run.record k z).2) ∂CH.run.data.μ) - d * F (w0 * Real.exp (-γ * D))| ≤
      2 * d * LKH * ((ewH * Real.exp (-γ * D) + rwH / γ * (1 - Real.exp (-γ * D))) +
        (ηH + 2 * CH.run.error /
          (1 - Real.exp (-CH.experiment.data.data.activity.ν * s0H))) / κH) +
      BCH * CH.run.control.failure ∧
    |(∫ z, codeL (fun k ↦ (CL.run.record k z).2) ∂CL.run.data.μ) - d * F (w0 * Real.exp (-γ * D))| ≤
      2 * d * LKL * ((ewL * Real.exp (-γ * D) + rwL / γ * (1 - Real.exp (-γ * D))) +
        (ηL + 2 * CL.run.error /
          (1 - Real.exp (-CL.experiment.data.data.activity.ν * s0L))) / κL) +
      BCL * CL.run.control.failure ∧
    |(∫ z, codeH (fun k ↦ (CH.run.record k z).2) ∂CH.run.data.μ) - (∫ z, codeL (fun k ↦
      (CL.run.record k z).2) ∂CL.run.data.μ)| ≤
      (2 * d * LKH * ((ewH * Real.exp (-γ * D) + rwH / γ * (1 - Real.exp (-γ * D))) +
        (ηH + 2 * CH.run.error /
          (1 - Real.exp (-CH.experiment.data.data.activity.ν * s0H))) / κH) +
      BCH * CH.run.control.failure) + (2 * d * LKL * ((ewL * Real.exp (-γ * D) + rwL / γ * (1 -
        Real.exp (-γ * D))) +
        (ηL + 2 * CL.run.error /
          (1 - Real.exp (-CL.experiment.data.data.activity.ν * s0L))) / κL) +
      BCL * CL.run.control.failure) :=
  result_05_23_clause_3_full_general CH.toNoise CL.toNoise F hγ hD
    cueH origH replH orderH KH pH codeH hDHH hκH hs0H hs01H hewH hrwH hηH hneH houtH initialH
      coefficientsH phaseH readsH commonStartH supportH floorH earlyH lateH othersH releaseH hcodeH
      hBCH boundedH codingH hKH lawH densityH
    cueL origL replL orderL KL pL codeL hDHL hκL hs0L hs01L hewL hrwL hηL hneL houtL initialL
      coefficientsL phaseL readsL commonStartL supportL floorL earlyL lateL othersL releaseL hcodeL
      hBCL boundedL codingL hKL lawL densityL

/-- 05.23 clause 7 (the general-noise remainder: clause 3's statement (23.1)–(23.5), paired 2E, on
the mind's own noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the
mind's own noise (each experiment an admitted instance whose noise amplitude reads its state, input
and focus, C3, with its ground, world, square-integrable start, the bridge's truncation radius and
input clamp, and each row's loading bound over the truncation): CH and CL, admitted applications
(the shocking and the everyday event) at the same assigned delay D, each with a continuing-learning
reference and its corridor control. Own conditions: for each, clause 2's own conditions for the same
d, curve F, initial advantage w0 and rewriting rate γ > 0. Supplied step: none; each run's bound
(23.5) is clause 2's, derived. Conclusion: each actual expected coded count is within its error of
the same value d·F(w0e^(-γD)), and the two counts differ by at most EH+EL, twice the error when the
errors match. No worked compatible case: the builder's worlds deliver one schedule, while these
trials need a randomized competing support and native V reports on the actual run. No input exit
(inputExit): the control's input-exit allowance ε_u is zero, as on the Claim's own box:
(14.1)–(14.4) stop on a coefficient box that bounds the input (e ≤ e_*), and a known uniform input
bound gives ε_u = 0 (02.20), so the control's world event has full mass. Each failure allowance eps
is then (14.1)'s budget for that run alone: min{1, Σ over the coordinates whose loading is not
identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's source levels and G_c
the experiment's loading bound of row c over the truncation, the stopped bracket V_c = G_c²H. On the
corridor's event of each run the run is the mind's run on its own noise through H (`OnOwnNoise`: the
bridge's state, its noise the instance's amplitude at its own state, input and focus): the
truncation contains the corridor (`Contained`: radius at least B + C, clamp at least U, horizon at
least H), so its exit lies outside that event (`onOwnNoise_of_good_of_exit`), and no failure beyond
eps is charged. -/
@[clause "05.23" 7]
theorem result_05_23_clause_3_full_state (CH CL : StateLearning Ω N n T Λ J) {d : ℕ}
    (F : ℝ → ℝ) {w0 γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D)
    (cueH origH replH : Fin d → Fin N) (orderH : Ω → Equiv.Perm (Fin d)) (KH : Fin d → Ω → ℝ)
    (pH : Ω → Fin d → ℝ) (codeH : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewH rwH κH ηH s0H s1H xbH bmH LKH BCH : ℝ}
    (hDHH : D ≤ CH.horizon) (hκH : 0 < κH) (hs0H : 0 < s0H)
    (hs01H : s0H ≤ s1H) (hewH : 0 ≤ ewH) (hrwH : 0 ≤ rwH) (hηH : 0 ≤ ηH)
    (hneH : ∀ j, origH j ≠ replH j)
    (houtH : ∀ j, CH.run.data.reads.outputs (origH j) = true ∧
      CH.run.data.reads.outputs (replH j) = true)
    (initialH : ∀ z ∈ CH.run.good, ∀ j, |CH.run.refCoordinate z (.inl (origH j, cueH j)) 0 -
      CH.run.refCoordinate z (.inl (replH j, cueH j)) 0 - w0| ≤ ewH)
    (coefficientsH : ∀ z ∈ CH.run.good, ∀ j, ∀ s ∈ Icc 0 D,
      |CH.run.refDrift z s (.inl (origH j, cueH j)) - CH.run.refDrift z s (.inl (replH j, cueH j)) +
        γ * (CH.run.refCoordinate z (.inl (origH j, cueH j)) s -
          CH.run.refCoordinate z (.inl (replH j, cueH j)) s)| ≤ rwH)
    (phaseH : ∀ z ∈ CH.run.good, ∀ j, 0 ≤ pH z j ∧ pH z j + s1H ≤ CH.horizon)
    (readsH : ∀ z ∈ CH.run.good, ∀ j, ∀ t ∈ Icc (pH z j) (pH z j + s1H),
      CH.run.score z (origH j) t = CH.run.refAct z (origH j) t ∧
        CH.run.score z (replH j) t = CH.run.refAct z (replH j) t)
    (commonStartH : ∀ z ∈ CH.run.good, ∀ j,
      CH.run.refAct z (origH j) (pH z j) = xbH ∧ CH.run.refAct z (replH j) (pH z j) = xbH)
    (supportH : ∀ z ∈ CH.run.good, ∀ j, ∀ s ∈ Ioc (pH z j) (pH z j + s1H),
      |(CH.reference z).target (origH j) s - (CH.reference z).target (replH j) s -
        κH * (CH.run.refCoordinate z (.inl (origH j, cueH j)) D -
          CH.run.refCoordinate z (.inl (replH j, cueH j)) D - KH j z)| ≤ ηH)
    (floorH : ∀ z ∈ CH.run.good, ∀ j, ∀ s ∈ Ioc (pH z j) (pH z j + s1H),
      bmH ≤ (CH.reference z).target (origH j) s ∧ bmH ≤ (CH.reference z).target (replH j) s)
    (earlyH : xbH < CH.run.data.reads.actionBar - CH.run.error ∧
      referenceActivity CH.experiment.data.data.activity.ν
        (1 - CH.experiment.data.data.activity.g) xbH s0H < CH.run.data.reads.actionBar -
          CH.run.error)
    (lateH : CH.run.data.reads.actionBar + CH.run.error ≤
      referenceActivity CH.experiment.data.data.activity.ν bmH xbH s1H)
    (othersH : ∀ z ∈ CH.run.good, ∀ j, ∀ o, o ≠ origH j → o ≠ replH j →
      CH.run.data.reads.outputs o = true → ∀ t ∈ Icc (pH z j) (pH z j + s1H),
        CH.run.score z o t < CH.run.data.reads.actionBar - CH.run.error)
    (releaseH : ∀ z ∈ CH.run.good, ∀ j, pH z j ≤ (CH.run.schedule z).release ((orderH z).symm j) ∧
      (CH.run.schedule z).release ((orderH z).symm j) ≤ pH z j + s1H)
    (hcodeH : Measurable codeH) (hBCH : (d : ℝ) ≤ BCH) (boundedH : ∀ v, 0 ≤ codeH v ∧ codeH v ≤ BCH)
    (codingH : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origH (π k)) ∨ v k = .inl (replH (π k))) →
        codeH v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origH (π k))).card : ℝ))
    (hKH : ∀ j, Measurable (KH j))
    (lawH : ∀ j, CH.run.data.μ.real {z | KH j z ≤ w0 * Real.exp (-γ * D)} =
      F (w0 * Real.exp (-γ * D)))
    (densityH : ∀ j, ∀ u v, u ≤ v → CH.run.data.μ.real {z | KH j z ∈ Icc u v} ≤ LKH * (v - u))
    (cueL origL replL : Fin d → Fin N) (orderL : Ω → Equiv.Perm (Fin d)) (KL : Fin d → Ω → ℝ)
    (pL : Ω → Fin d → ℝ) (codeL : (ℕ → Fin N ⊕ Unit) → ℝ)
    {ewL rwL κL ηL s0L s1L xbL bmL LKL BCL : ℝ}
    (hDHL : D ≤ CL.horizon) (hκL : 0 < κL) (hs0L : 0 < s0L)
    (hs01L : s0L ≤ s1L) (hewL : 0 ≤ ewL) (hrwL : 0 ≤ rwL) (hηL : 0 ≤ ηL)
    (hneL : ∀ j, origL j ≠ replL j)
    (houtL : ∀ j, CL.run.data.reads.outputs (origL j) = true ∧
      CL.run.data.reads.outputs (replL j) = true)
    (initialL : ∀ z ∈ CL.run.good, ∀ j, |CL.run.refCoordinate z (.inl (origL j, cueL j)) 0 -
      CL.run.refCoordinate z (.inl (replL j, cueL j)) 0 - w0| ≤ ewL)
    (coefficientsL : ∀ z ∈ CL.run.good, ∀ j, ∀ s ∈ Icc 0 D,
      |CL.run.refDrift z s (.inl (origL j, cueL j)) - CL.run.refDrift z s (.inl (replL j, cueL j)) +
        γ * (CL.run.refCoordinate z (.inl (origL j, cueL j)) s -
          CL.run.refCoordinate z (.inl (replL j, cueL j)) s)| ≤ rwL)
    (phaseL : ∀ z ∈ CL.run.good, ∀ j, 0 ≤ pL z j ∧ pL z j + s1L ≤ CL.horizon)
    (readsL : ∀ z ∈ CL.run.good, ∀ j, ∀ t ∈ Icc (pL z j) (pL z j + s1L),
      CL.run.score z (origL j) t = CL.run.refAct z (origL j) t ∧
        CL.run.score z (replL j) t = CL.run.refAct z (replL j) t)
    (commonStartL : ∀ z ∈ CL.run.good, ∀ j,
      CL.run.refAct z (origL j) (pL z j) = xbL ∧ CL.run.refAct z (replL j) (pL z j) = xbL)
    (supportL : ∀ z ∈ CL.run.good, ∀ j, ∀ s ∈ Ioc (pL z j) (pL z j + s1L),
      |(CL.reference z).target (origL j) s - (CL.reference z).target (replL j) s -
        κL * (CL.run.refCoordinate z (.inl (origL j, cueL j)) D -
          CL.run.refCoordinate z (.inl (replL j, cueL j)) D - KL j z)| ≤ ηL)
    (floorL : ∀ z ∈ CL.run.good, ∀ j, ∀ s ∈ Ioc (pL z j) (pL z j + s1L),
      bmL ≤ (CL.reference z).target (origL j) s ∧ bmL ≤ (CL.reference z).target (replL j) s)
    (earlyL : xbL < CL.run.data.reads.actionBar - CL.run.error ∧
      referenceActivity CL.experiment.data.data.activity.ν
        (1 - CL.experiment.data.data.activity.g) xbL s0L < CL.run.data.reads.actionBar -
          CL.run.error)
    (lateL : CL.run.data.reads.actionBar + CL.run.error ≤
      referenceActivity CL.experiment.data.data.activity.ν bmL xbL s1L)
    (othersL : ∀ z ∈ CL.run.good, ∀ j, ∀ o, o ≠ origL j → o ≠ replL j →
      CL.run.data.reads.outputs o = true → ∀ t ∈ Icc (pL z j) (pL z j + s1L),
        CL.run.score z o t < CL.run.data.reads.actionBar - CL.run.error)
    (releaseL : ∀ z ∈ CL.run.good, ∀ j, pL z j ≤ (CL.run.schedule z).release ((orderL z).symm j) ∧
      (CL.run.schedule z).release ((orderL z).symm j) ≤ pL z j + s1L)
    (hcodeL : Measurable codeL) (hBCL : (d : ℝ) ≤ BCL) (boundedL : ∀ v, 0 ≤ codeL v ∧ codeL v ≤ BCL)
    (codingL : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (origL (π k)) ∨ v k = .inl (replL (π k))) →
        codeL v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (origL (π k))).card : ℝ))
    (hKL : ∀ j, Measurable (KL j))
    (lawL : ∀ j, CL.run.data.μ.real {z | KL j z ≤ w0 * Real.exp (-γ * D)} =
      F (w0 * Real.exp (-γ * D)))
    (densityL : ∀ j, ∀ u v, u ≤ v → CL.run.data.μ.real {z | KL j z ∈ Icc u v} ≤ LKL * (v - u))
   
    (containedCH : CH.Contained) (inputExitCH : CH.control.εu = 0)
    (containedCL : CL.Contained) (inputExitCL : CL.control.εu = 0) :
    (|(∫ z, codeH (fun k ↦ (CH.run.record k z).2) ∂CH.run.data.μ) -
        d * F (w0 * Real.exp (-γ * D))| ≤
      2 * d * LKH * ((ewH * Real.exp (-γ * D) + rwH / γ * (1 - Real.exp (-γ * D))) +
        (ηH + 2 * CH.run.error /
          (1 - Real.exp (-CH.experiment.data.data.activity.ν * s0H))) / κH) +
      BCH * CH.run.control.failure ∧
    |(∫ z, codeL (fun k ↦ (CL.run.record k z).2) ∂CL.run.data.μ) - d * F (w0 * Real.exp (-γ * D))| ≤
      2 * d * LKL * ((ewL * Real.exp (-γ * D) + rwL / γ * (1 - Real.exp (-γ * D))) +
        (ηL + 2 * CL.run.error /
          (1 - Real.exp (-CL.experiment.data.data.activity.ν * s0L))) / κL) +
      BCL * CL.run.control.failure ∧
    |(∫ z, codeH (fun k ↦ (CH.run.record k z).2) ∂CH.run.data.μ) - (∫ z, codeL (fun k ↦
      (CL.run.record k z).2) ∂CL.run.data.μ)| ≤
      (2 * d * LKH * ((ewH * Real.exp (-γ * D) + rwH / γ * (1 - Real.exp (-γ * D))) +
        (ηH + 2 * CH.run.error /
          (1 - Real.exp (-CH.experiment.data.data.activity.ν * s0H))) / κH) +
      BCH * CH.run.control.failure) + (2 * d * LKL * ((ewL * Real.exp (-γ * D) + rwL / γ * (1 -
        Real.exp (-γ * D))) +
        (ηL + 2 * CL.run.error /
          (1 - Real.exp (-CL.experiment.data.data.activity.ν * s0L))) / κL) +
      BCL * CL.run.control.failure)) ∧
    (∀ᵐ z ∂CH.run.data.μ, z ∈ CH.run.good →
      CH.experiment.OnOwnNoise z CH.horizon) ∧
    (∀ᵐ z ∂CL.run.data.μ, z ∈ CL.run.good →
      CL.experiment.OnOwnNoise z CL.horizon) :=
  ⟨result_05_23_clause_3_full_general CH.toNoise CL.toNoise F hγ hD
    cueH origH replH orderH KH pH codeH hDHH hκH hs0H hs01H hewH hrwH hηH hneH houtH initialH
      coefficientsH phaseH readsH commonStartH supportH floorH earlyH lateH othersH releaseH hcodeH
      hBCH boundedH codingH hKH lawH densityH
    cueL origL replL orderL KL pL codeL hDHL hκL hs0L hs01L hewL hrwL hηL hneL houtL initialL
      coefficientsL phaseL readsL commonStartL supportL floorL earlyL lateL othersL releaseL hcodeL
      hBCL boundedL codingL hKL lawL densityL,
    CH.onOwnNoise_of_good_of_exit containedCH inputExitCH,
    CL.onOwnNoise_of_good_of_exit containedCL inputExitCL⟩

/-- 05.17 clause 4 (17.1)–(17.5); ORDER O09. Admission-and-adapter: C, an admitted application
with a continuing-learning reference and its corridor control. Own conditions: the word's
memory content w and its word-writing response o, the recall slot k and the recall interval
[ra,rb]; a list of L words, w at serial position j (1≤j≤L), onset spacing sp≥0, encoding
duration Te≥0, filled delay D≥0 and delay-independent selection latency h≥0, the selection
time (L-1)sp+Te+D+h within the horizon; on the reference of every draw of the corridor event:
negligible trial-specific start (hstart), the matched encoding target tw while the word is shown
(hencode) and the zero-target load condition (17.2) before and after it, no refresh
(hbefore, hafter); a durable retrieval route, an event of probability b (durableLaw); the recall
route (14.5): when the durable route is present or the word's reference activity at its
selection reaches the cutoff need, a target window (any read) for o from the draw's phase p to
its deadline U, the slot released inside it and the window inside [ra,rb]; when both are absent,
o excluded throughout [ra,rb] (an exclusion window, any read). Supplied step: none; the word's
reference activity at selection, A·exp(-ν((L-j)sp+D+h)) with A=tw(1-exp(-νTe)), and the
reference recall event, the durable route or availability, are derived. Conclusion: the actual
probability that o is written in [ra,rb] in some native slot is within eps of
b+(1-b)F_j(D), F_j(D)=1[A·exp(-ν((L-j)sp+D+h))≥need]. No independence between word routes is
used. No worked compatible case: no built case has several contents with chosen targets. -/
@[clause "05.17" 4]
theorem result_05_17_clause_4 (C : AdmittedLearning Ω N n T Λ J) (w o : Fin N) (k : ℕ)
    {L j : ℕ} (hj : 1 ≤ j ∧ j ≤ L) {sp Te D h tw need b ra rb : ℝ} (hsp : 0 ≤ sp) (hTe : 0 ≤ Te)
    (hD : 0 ≤ D) (hh : 0 ≤ h) (hH : ((L : ℝ) - 1) * sp + Te + D + h ≤ C.horizon)
    (durable : Set Ω) (durableLaw : C.run.data.μ.real durable = b)
    (hstart : ∀ z ∈ C.run.good, (C.reference z).start.val (.inr (.inl w)) = 0)
    (hencode : ∀ z ∈ C.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (C.reference z).target w s = tw)
    (hbefore : ∀ z ∈ C.run.good, ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalBrownianData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalBrownianData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l))
    (hafter : ∀ z ∈ C.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te)
        (((L : ℝ) - 1) * sp + Te + D + h),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalBrownianData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalBrownianData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l))
    (p U : Ω → ℝ)
    (recallRoute : ∀ z ∈ C.run.good, (z ∈ durable ∨
        need ≤ C.run.refAct z w (((L : ℝ) - 1) * sp + Te + D + h)) →
      LearningTargetWindow C.run z o (p z) (U z))
    (release : ∀ z ∈ C.run.good, (z ∈ durable ∨
        need ≤ C.run.refAct z w (((L : ℝ) - 1) * sp + Te + D + h)) →
      ra ≤ p z ∧ p z ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U z ∧
        U z ≤ rb)
    (noRecall : ∀ z ∈ C.run.good, z ∉ durable →
      C.run.refAct z w (((L : ℝ) - 1) * sp + Te + D + h) < need →
        LearningExclusion C.run z o ra rb) :
    |C.run.data.μ.real {z | ∃ k', z ∈ C.run.act k' o ra rb} -
      (b + (1 - b) * (if need ≤ tw * (1 - Real.exp (-C.experiment.data.data.activity.ν * Te)) *
        Real.exp (-C.experiment.data.data.activity.ν * (((L : ℝ) - j) * sp + D + h))
        then 1 else 0))| ≤ C.run.control.failure :=
  result_05_17_clause_4_general C.toNoise w o k hj hsp hTe hD hh hH durable durableLaw hstart
    hencode hbefore hafter p U recallRoute release noRecall

/-- 05.17 clause 5 (the general-noise remainder: clause 4's statement (17.1)–(17.5), on the mind's
own noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the mind's own
noise (each experiment an admitted instance whose noise amplitude reads its state, input and focus,
C3, with its ground, world, square-integrable start, the bridge's truncation radius and input clamp,
and each row's loading bound over the truncation): C, an admitted application with a
continuing-learning reference and its corridor control. Own conditions: the word's memory content w
and its word-writing response o, the recall slot k and the recall interval [ra,rb]; a list of L
words, w at serial position j (1≤j≤L), onset spacing sp≥0, encoding duration Te≥0, filled delay D≥0
and delay-independent selection latency h≥0, the selection time (L-1)sp+Te+D+h within the horizon;
on the reference of every draw of the corridor event: negligible trial-specific start (hstart), the
matched encoding target tw while the word is shown (hencode) and the zero-target load condition
(17.2) before and after it, no refresh (hbefore, hafter); a durable retrieval route, an event of
probability b (durableLaw); the recall route (14.5): when the durable route is present or the word's
reference activity at its selection reaches the cutoff need, a target window (any read) for o from
the draw's phase p to its deadline U, the slot released inside it and the window inside [ra,rb];
when both are absent, o excluded throughout [ra,rb] (an exclusion window, any read). Supplied step:
none; the word's reference activity at selection, A·exp(-ν((L-j)sp+D+h)) with A=tw(1-exp(-νTe)), and
the reference recall event, the durable route or availability, are derived. Conclusion: the actual
probability that o is written in [ra,rb] in some native slot is within eps of b+(1-b)F_j(D),
F_j(D)=1[A·exp(-ν((L-j)sp+D+h))≥need]. No independence between word routes is used. No worked
compatible case: no built case has several contents with chosen targets. No input exit (inputExit):
the control's input-exit allowance ε_u is zero, as on the Claim's own box: (14.1)–(14.4) stop on a
coefficient box that bounds the input (e ≤ e_*), and a known uniform input bound gives ε_u = 0
(02.20), so the control's world event has full mass. Each failure allowance eps is then (14.1)'s
budget for that run alone: min{1, Σ over the coordinates whose loading is not identically zero of
2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's source levels and G_c the experiment's
loading bound of row c over the truncation, the stopped bracket V_c = G_c²H. On the corridor's event
of each run the run is the mind's run on its own noise through H (`OnOwnNoise`: the bridge's state,
its noise the instance's amplitude at its own state, input and focus): the truncation contains the
corridor (`Contained`: radius at least B + C, clamp at least U, horizon at least H), so its exit
lies outside that event (`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.17" 5]
theorem result_05_17_clause_4_state (C : StateLearning Ω N n T Λ J) (w o : Fin N) (k : ℕ)
    {L j : ℕ} (hj : 1 ≤ j ∧ j ≤ L) {sp Te D h tw need b ra rb : ℝ} (hsp : 0 ≤ sp) (hTe : 0 ≤ Te)
    (hD : 0 ≤ D) (hh : 0 ≤ h) (hH : ((L : ℝ) - 1) * sp + Te + D + h ≤ C.horizon)
    (durable : Set Ω) (durableLaw : C.run.data.μ.real durable = b)
    (hstart : ∀ z ∈ C.run.good, (C.reference z).start.val (.inr (.inl w)) = 0)
    (hencode : ∀ z ∈ C.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp) (((j : ℝ) - 1) * sp + Te),
      (C.reference z).target w s = tw)
    (hbefore : ∀ z ∈ C.run.good, ∀ s ∈ Ioc 0 (((j : ℝ) - 1) * sp),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalNoiseData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalNoiseData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l))
    (hafter : ∀ z ∈ C.run.good, ∀ s ∈ Ioc (((j : ℝ) - 1) * sp + Te)
        (((L : ℝ) - 1) * sp + Te + D + h),
      (1 - C.experiment.data.data.activity.g) * assembledInputs
        C.experiment.data.toPhysicalNoiseData.data ((C.reference z).input s)
        ((C.reference z).mode s) ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) w ≤
      C.experiment.data.data.activity.g * (C.experiment.data.data.activity.σ +
        ∑ l ∈ Finset.univ.erase w, assembledInputs C.experiment.data.toPhysicalNoiseData.data
          ((C.reference z).input s) ((C.reference z).mode s)
          ((C.reference z).path.IccExtend C.horizon.coe_nonneg s) l))
    (p U : Ω → ℝ)
    (recallRoute : ∀ z ∈ C.run.good, (z ∈ durable ∨
        need ≤ C.run.refAct z w (((L : ℝ) - 1) * sp + Te + D + h)) →
      LearningTargetWindow C.run z o (p z) (U z))
    (release : ∀ z ∈ C.run.good, (z ∈ durable ∨
        need ≤ C.run.refAct z w (((L : ℝ) - 1) * sp + Te + D + h)) →
      ra ≤ p z ∧ p z ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U z ∧
        U z ≤ rb)
    (noRecall : ∀ z ∈ C.run.good, z ∉ durable →
      C.run.refAct z w (((L : ℝ) - 1) * sp + Te + D + h) < need →
        LearningExclusion C.run z o ra rb)
    (containedC : C.Contained) (inputExitC : C.control.εu = 0) :
    (|C.run.data.μ.real {z | ∃ k', z ∈ C.run.act k' o ra rb} -
      (b + (1 - b) * (if need ≤ tw * (1 - Real.exp (-C.experiment.data.data.activity.ν * Te)) *
        Real.exp (-C.experiment.data.data.activity.ν * (((L : ℝ) - j) * sp + D + h))
        then 1 else 0))| ≤ C.run.control.failure) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨result_05_17_clause_4_general C.toNoise w o k hj hsp hTe hD hh hH durable durableLaw hstart
    hencode hbefore hafter p U recallRoute release noRecall,
    C.onOwnNoise_of_good_of_exit containedC inputExitC⟩

/-- 05.25 clause 4 (2), (5), (1); ORDER O11 (repairs O09). Admission-and-adapter: joint and single,
admitted experiments for the jointly held condition and the single-item comparison (an admitted
mind with its constant noise, completed Brownian ground, constructed world and measurable physical
start; no reference and no corridor control), and a draw z of their constructed runs. Own
conditions: items a (receiver) and b, a holding time t≥0; the same floor σ and gate g in both
conditions (the same mind); on the jointly held actual run of z: the link W_ab at least 0 at the
start (zero initial incoming item row, zeroRow); throughout [0,t], (2)'s actual loss rate
λ_s=M[(1-β)c_b x_b+βx_a] at most λ>0 (lossBound) and actual forcing F_s=Mc_b[(1-β)(e_a-S_a)+βx_a]
at least F (forcingBound), with every other learning, III, IV and residue in the actual
quantities; the link's weighted innovation N_t=e^{-A_t}∫_0^te^{A_s}dξ_ab(s) at least -ε, A the
accumulated actual loss (innovation: the event of (5)); c+ε>0 and K=F/λ>c+ε; the duration t later
than t_suff=λ⁻¹log(K/(K-c-ε)); and at t: coholding, the second item's actual activity Y=x_b>0; the
complete-pool cutoff χ=(JL/R-U)/Y of (1), from the two conditions' actual transformed inputs
(J=ψ(I_a⁰), R=σ+Σ_{j≠a}ψ(I_j⁰), U=ψ(I_a⁺)-J-Yℓ, L=Σ_{j≠a}(ψ(I_j⁺)-ψ(I_j⁰))), at most c; both
targets positive. Supplied step: none; the actual link's representation
ℓ(t)=e^{-A_t}(ℓ(0)+∫_0^te^{A_s}F_s ds)+N_t is derived from II on the run by variation of
constants, its lower envelope K(1-e^{-λt}) from A_t-A_s≤λ(t-s), and the target comparison from
(1). Conclusion, on that draw: the actual link is at least K(1-exp(-λt))-ε, and the jointly held
receiver's actual target strictly exceeds the single-item comparison's at t. No probability for
the event is supplied. No worked compatible case: no built case has three contents with the
shared-associate profile. -/
@[clause "05.25" 4]
theorem result_05_25_clause_4 (joint single : AdmittedExperiment Ω N n T Λ J) (a b : Fin N)
    {t lam F c ε : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam)
    (sameFloor : single.data.data.activity.σ = joint.data.data.activity.σ)
    (sameGate : single.data.data.activity.g = joint.data.data.activity.g)
    (hcε : 0 < c + ε) (hK : c + ε < F / lam)
    (duration : passageTime lam (F / lam) 0 (c + ε) < t) (z : Ω)
    (zeroRow : 0 ≤ mindRelation ((joint.data.toPhysicalBrownianData.globalData z).state 0) a b)
    (lossBound : ∀ s ∈ Icc 0 t,
      actualLoss (joint.data.toPhysicalBrownianData.globalData z) a b s ≤ lam)
    (forcingBound : ∀ s ∈ Icc 0 t,
      F ≤ actualForcing (joint.data.toPhysicalBrownianData.globalData z) a b s)
    (innovation : -ε ≤ linkInnovation (joint.data.toPhysicalBrownianData.globalData z) a b t)
    (coholding : 0 < mindActivity ((joint.data.toPhysicalBrownianData.globalData z).state t) b)
    (cutoff : coholdCutoff joint.data.data.activity.σ
      (actualInputsOf (single.data.toPhysicalBrownianData.globalData z) t)
      (actualInputsOf (joint.data.toPhysicalBrownianData.globalData z) t) a
      (mindActivity ((joint.data.toPhysicalBrownianData.globalData z).state t) b)
      (mindRelation ((joint.data.toPhysicalBrownianData.globalData z).state t) a b) ≤ c)
    (positiveTargets :
      0 < actualInputsOf (single.data.toPhysicalBrownianData.globalData z) t a /
        pool joint.data.data.activity.σ
          (actualInputsOf (single.data.toPhysicalBrownianData.globalData z) t) -
          joint.data.data.activity.g ∧
      0 < actualInputsOf (joint.data.toPhysicalBrownianData.globalData z) t a /
        pool joint.data.data.activity.σ
          (actualInputsOf (joint.data.toPhysicalBrownianData.globalData z) t) -
          joint.data.data.activity.g) :
    F / lam * (1 - Real.exp (-lam * t)) - ε ≤
        mindRelation ((joint.data.toPhysicalBrownianData.globalData z).state t) a b ∧
      normalizedTarget single.data.data.activity.σ single.data.data.activity.g
          (actualInputsOf (single.data.toPhysicalBrownianData.globalData z) t) a <
        normalizedTarget joint.data.data.activity.σ joint.data.data.activity.g
          (actualInputsOf (joint.data.toPhysicalBrownianData.globalData z) t) a :=
  result_05_25_clause_4_general joint.toNoise single.toNoise a b ht hlam sameFloor sameGate hcε hK
    duration z zeroRow lossBound forcingBound innovation coholding cutoff positiveTargets

/-- 05.25 clause 6 (the general-noise remainder: clause 4's statement (2), (5), (1), on the mind's
own noise); ORDER O24 (O23 closed on the draw). Admission-and-adapter, on the mind's own noise (each
experiment an admitted instance whose noise amplitude reads its state, input and focus, C3, with its
ground, world, square-integrable start, the bridge's truncation radius and input clamp, and each
row's loading bound over the truncation): joint and single, admitted experiments for the jointly
held condition and the single-item comparison (an admitted mind with its constant noise, completed
Brownian ground, constructed world and measurable physical start; no reference and no corridor
control), and a draw z of their constructed runs. Own conditions: items a (receiver) and b, a
holding time t≥0 within both horizons; for each experiment, sets B of states and V of inputs with z
one of the draws on which its run is on its own noise while it stays in B with its input in V
(`OwnDraws`; almost every draw when B lies strictly inside the truncation's ball and V within its
clamp, result_02_12_own), and its run of z staying in B with its input in V through t; the same
floor σ and gate g in both conditions (the same mind); on the jointly held actual run of z: the link
W_ab at least 0 at the start (zero initial incoming item row, zeroRow); throughout [0,t], (2)'s
actual loss rate λ_s=M[(1-β)c_b x_b+βx_a] at most λ>0 (lossBound) and actual forcing
F_s=Mc_b[(1-β)(e_a-S_a)+βx_a] at least F (forcingBound), with every other learning, III, IV and
residue in the actual quantities; the link's weighted innovation N_t=e^{-A_t}∫_0^te^{A_s}dξ_ab(s) at
least -ε, A the accumulated actual loss (innovation: the event of (5)); c+ε>0 and K=F/λ>c+ε; the
duration t later than t_suff=λ⁻¹log(K/(K-c-ε)); and at t: coholding, the second item's actual
activity Y=x_b>0; the complete-pool cutoff χ=(JL/R-U)/Y of (1), from the two conditions' actual
transformed inputs (J=ψ(I_a⁰), R=σ+Σ_{j≠a}ψ(I_j⁰), U=ψ(I_a⁺)-J-Yℓ, L=Σ_{j≠a}(ψ(I_j⁺)-ψ(I_j⁰))), at
most c; both targets positive. Supplied step: none; the actual link's representation
ℓ(t)=e^{-A_t}(ℓ(0)+∫_0^te^{A_s}F_s ds)+N_t is derived from II on the run by variation of constants,
its lower envelope K(1-e^{-λt}) from A_t-A_s≤λ(t-s), and the target comparison from (1). Conclusion,
on that draw: through t both runs are the mind's runs on their own noise (`OnOwnNoise`: each the
bridge's state, its noise the instance's amplitude at its own state, input and focus); the actual
link is at least K(1-exp(-λt))-ε, and the jointly held receiver's actual target strictly exceeds the
single-item comparison's at t. No probability for the event is supplied. No worked compatible case:
no built case has three contents with the shared-associate profile. On the mind's own noise the
innovation is the state's own driver. -/
@[clause "05.25" 6]
theorem result_05_25_clause_4_state (joint single : StateExperiment Ω N n T Λ J) (a b : Fin N)
    {t lam F c ε : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam)
    (sameFloor : single.data.data.activity.σ = joint.data.data.activity.σ)
    (sameGate : single.data.data.activity.g = joint.data.data.activity.g)
    (hcε : 0 < c + ε) (hK : c + ε < F / lam)
    (duration : passageTime lam (F / lam) 0 (c + ε) < t) (z : Ω)
    {Bj Bs : Set (MindState (Fin N) n T Λ)} {Vj Vs : Set (Fin N → ℝ)}
    (ownJoint : z ∈ joint.OwnDraws Bj Vj) (ownSingle : z ∈ single.OwnDraws Bs Vs)
    (htJ : t.toNNReal ≤ joint.horizon) (htS : t.toNNReal ≤ single.horizon)
    (insideJoint : ∀ s ≤ t.toNNReal,
      ((joint.toNoise.data.toPhysicalNoiseData.globalData z).path s).val ∈ Bj ∧
        (joint.toNoise.data.toPhysicalNoiseData.globalData z).input s ∈ Vj)
    (insideSingle : ∀ s ≤ t.toNNReal,
      ((single.toNoise.data.toPhysicalNoiseData.globalData z).path s).val ∈ Bs ∧
        (single.toNoise.data.toPhysicalNoiseData.globalData z).input s ∈ Vs)
    (zeroRow : 0 ≤ mindRelation ((joint.data.toPhysicalNoiseData.globalData z).state 0) a b)
    (lossBound : ∀ s ∈ Icc 0 t,
      actualLoss (joint.data.toPhysicalNoiseData.globalData z) a b s ≤ lam)
    (forcingBound : ∀ s ∈ Icc 0 t,
      F ≤ actualForcing (joint.data.toPhysicalNoiseData.globalData z) a b s)
    (innovation : -ε ≤ linkInnovation (joint.data.toPhysicalNoiseData.globalData z) a b t)
    (coholding : 0 < mindActivity ((joint.data.toPhysicalNoiseData.globalData z).state t) b)
    (cutoff : coholdCutoff joint.data.data.activity.σ
      (actualInputsOf (single.data.toPhysicalNoiseData.globalData z) t)
      (actualInputsOf (joint.data.toPhysicalNoiseData.globalData z) t) a
      (mindActivity ((joint.data.toPhysicalNoiseData.globalData z).state t) b)
      (mindRelation ((joint.data.toPhysicalNoiseData.globalData z).state t) a b) ≤ c)
    (positiveTargets :
      0 < actualInputsOf (single.data.toPhysicalNoiseData.globalData z) t a /
        pool joint.data.data.activity.σ
          (actualInputsOf (single.data.toPhysicalNoiseData.globalData z) t) -
          joint.data.data.activity.g ∧
      0 < actualInputsOf (joint.data.toPhysicalNoiseData.globalData z) t a /
        pool joint.data.data.activity.σ
          (actualInputsOf (joint.data.toPhysicalNoiseData.globalData z) t) -
          joint.data.data.activity.g) :
    joint.OnOwnNoise z t.toNNReal ∧ single.OnOwnNoise z t.toNNReal ∧
    F / lam * (1 - Real.exp (-lam * t)) - ε ≤
        mindRelation ((joint.data.toPhysicalNoiseData.globalData z).state t) a b ∧
      normalizedTarget single.data.data.activity.σ single.data.data.activity.g
          (actualInputsOf (single.data.toPhysicalNoiseData.globalData z) t) a <
        normalizedTarget joint.data.data.activity.σ joint.data.data.activity.g
          (actualInputsOf (joint.data.toPhysicalNoiseData.globalData z) t) a :=
  ⟨ownJoint _ htJ insideJoint, ownSingle _ htS insideSingle,
  result_05_25_clause_4_general joint.toNoise single.toNoise a b ht hlam sameFloor sameGate hcε hK
    duration z zeroRow lossBound forcingBound innovation coholding cutoff positiveTargets⟩

/-- 05.14 clause 3 (14.5)–(14.7), row mean; ORDER O11 (repairs O09). Admission-and-adapter: C, an
admitted application (the partial-report trials) with a continuing-learning reference and its
corridor control; its rate ν>0. Own conditions: R>0 rows of r>0 positions, N=Rr; on every draw a
protected set S of k positions, a cue row ρ and a row selection order σ, with measurable
configuration events; the randomized cue row uniform and independent of S:
P(S=S0,ρ=ρ0)=P(S=S0)/R (cue); the row order exchangeable relative to S: the protected pattern
along the cued row's selection order, j ↦ [the j-th selected position is protected], has a law
unchanged by every permutation of the serial places (exchangeable; met by a uniform random order
with any S, and by a fixed serial order with exchangeable protected positions); the cued row's
report slots `slot` with prepared correct symbols `truth` (measurable) and matched guesses
`guess`; matched guessing: at every position unavailable under
a configuration the guess is correct with probability c0 given that configuration (matched);
cutoff a>0, start x0>0, cue delay d≥0, row latency ℓ≥0 and spacing Δ>0, the last selection
d+ℓ+(r-1)Δ within the horizon; on the reference of every draw of the corridor event, with
position q's selection at d+ℓ+σ⁻¹(q)Δ: protected positions available at their selection,
reference activity at least a (protectedAvailable); every other position's content starts at
x0 and has reference target zero until selected (fadingStart, fadingTarget); the report route
(14.5): a target window (any read) for the correct symbol when the position's content is
available at its selection, for the matched guess when it is not, from the slot's phase p to its
deadline U, the slot released inside it. Supplied step: none; each position's availability (the
fading x0·exp(-νt) against a), the timely count J=timelySelections, its closed form (14.6) and
the reference mean (from the cue's independence of S and the exchangeable order: the cued row
holds k/R protected positions in expectation and each serial place is protected with
probability k/N) are derived. Conclusion: J equals min(r,max(0,1+⌊(L-d-ℓ)/Δ⌋)) with
L=ν⁻¹log(x0/a), and the actual expected row-extrapolated score (R times the correctly written
row positions) is within N·eps of Nc0+(1-c0)[k+(N-k)J/r]. No worked compatible case: no built
case has several contents with chosen targets. -/
@[clause "05.14" 3]
theorem result_05_14_clause_3 (C : AdmittedLearning Ω N n T Λ J) {R r k : ℕ}
    (hR : 0 < R) (hr : 0 < r) (S : Ω → Finset (Fin R × Fin r)) (ρ : Ω → Fin R)
    (σ : Ω → Equiv.Perm (Fin r)) (content truth guess : Ω → Fin r → Fin N) (slot : Fin r → ℕ)
    (p U : Ω → Fin r → ℝ) {x0 a d ℓ Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hH : d + ℓ + ((r : ℝ) - 1) * Δ ≤ C.horizon)
    (hcard : ∀ z, (S z).card = k)
    (hcfg : ∀ c, MeasurableSet {z | (S z, ρ z, σ z) = c})
    (cue : ∀ S0 ρ0, C.run.data.μ.real {z | S z = S0 ∧ ρ z = ρ0} =
      C.run.data.μ.real {z | S z = S0} / R)
    (exchangeable : ∀ (π : Equiv.Perm (Fin r)) (B : Set (Fin r → Bool)),
      C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z (π j)) ∈ S z)) ∈ B} =
        C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z j) ∈ S z)) ∈ B})
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ c q,
      ¬ rowAvail (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ) c q →
        C.run.data.μ.real ({z | (S z, ρ z, σ z) = c} ∩ {z | guess z q = truth z q}) =
          c0 * C.run.data.μ.real {z | (S z, ρ z, σ z) = c})
    (protectedAvailable : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∈ S z →
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ))
    (fadingStart : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z → C.run.refAct z (content z q) 0 = x0)
    (fadingTarget : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z →
      ∀ s ∈ Ioc 0 (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ),
        (C.reference z).target (content z q) s = 0)
    (reportRoute : ∀ z ∈ C.run.good, ∀ q,
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) →
        LearningTargetWindow C.run z (truth z q) (p z q) (U z q))
    (guessRoute : ∀ z ∈ C.run.good, ∀ q,
      C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) < a →
        LearningTargetWindow C.run z (guess z q) (p z q) (U z q))
    (release : ∀ z ∈ C.run.good, ∀ q,
      p z q ≤ (C.run.schedule z).release (slot q) ∧ (C.run.schedule z).release (slot q) ≤ U z q) :
    ((timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℕ) : ℤ) =
      min (r : ℤ) (max 0 (1 + ⌊(Real.log (x0 / a) / C.experiment.data.data.activity.ν - d - ℓ) /
        Δ⌋)) ∧
    |(∫ z, rowRead ((R : ℝ) * r) truth z (fun q ↦ (C.run.record (slot q) z).2) ∂C.run.data.μ) -
      (((R : ℝ) * r) * c0 + (1 - c0) * (k + ((R : ℝ) * r - k) *
        (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℝ) / r))| ≤
      ((R : ℝ) * r) * C.run.control.failure :=
  result_05_14_clause_3_general C.toNoise hR hr S ρ σ content truth guess slot p U hx0 ha hΔ hd hℓ
    hH hcard hcfg cue exchangeable htruth hguess matched protectedAvailable fadingStart fadingTarget
    reportRoute guessRoute release

/-- 05.14 clause 6 (the general-noise remainder: clause 3's statement (14.5)–(14.7), row mean, on
the mind's own noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the
mind's own noise (each experiment an admitted instance whose noise amplitude reads its state, input
and focus, C3, with its ground, world, square-integrable start, the bridge's truncation radius and
input clamp, and each row's loading bound over the truncation): C, an admitted application (the
partial-report trials) with a continuing-learning reference and its corridor control; its rate ν>0.
Own conditions: R>0 rows of r>0 positions, N=Rr; on every draw a protected set S of k positions, a
cue row ρ and a row selection order σ, with measurable configuration events; the randomized cue row
uniform and independent of S: P(S=S0,ρ=ρ0)=P(S=S0)/R (cue); the row order exchangeable relative to
S: the protected pattern along the cued row's selection order, j ↦ [the j-th selected position is
protected], has a law unchanged by every permutation of the serial places (exchangeable; met by a
uniform random order with any S, and by a fixed serial order with exchangeable protected positions);
the cued row's report slots `slot` with prepared correct symbols `truth` (measurable) and matched
guesses `guess`; matched guessing: at every position unavailable under a configuration the guess is
correct with probability c0 given that configuration (matched); cutoff a>0, start x0>0, cue delay
d≥0, row latency ℓ≥0 and spacing Δ>0, the last selection d+ℓ+(r-1)Δ within the horizon; on the
reference of every draw of the corridor event, with position q's selection at d+ℓ+σ⁻¹(q)Δ: protected
positions available at their selection, reference activity at least a (protectedAvailable); every
other position's content starts at x0 and has reference target zero until selected (fadingStart,
fadingTarget); the report route (14.5): a target window (any read) for the correct symbol when the
position's content is available at its selection, for the matched guess when it is not, from the
slot's phase p to its deadline U, the slot released inside it. Supplied step: none; each position's
availability (the fading x0·exp(-νt) against a), the timely count J=timelySelections, its closed
form (14.6) and the reference mean (from the cue's independence of S and the exchangeable order: the
cued row holds k/R protected positions in expectation and each serial place is protected with
probability k/N) are derived. Conclusion: J equals min(r,max(0,1+⌊(L-d-ℓ)/Δ⌋)) with L=ν⁻¹log(x0/a),
and the actual expected row-extrapolated score (R times the correctly written row positions) is
within N·eps of Nc0+(1-c0)[k+(N-k)J/r]. No worked compatible case: no built case has several
contents with chosen targets. No input exit (inputExit): the control's input-exit allowance ε_u is
zero, as on the Claim's own box: (14.1)–(14.4) stop on a coefficient box that bounds the input (e ≤
e_*), and a known uniform input bound gives ε_u = 0 (02.20), so the control's world event has full
mass. Each failure allowance eps is then (14.1)'s budget for that run alone: min{1, Σ over the
coordinates whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at the
control's source levels and G_c the experiment's loading bound of row c over the truncation, the
stopped bracket V_c = G_c²H. On the corridor's event of each run the run is the mind's run on its
own noise through H (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own
state, input and focus): the truncation contains the corridor (`Contained`: radius at least B + C,
clamp at least U, horizon at least H), so its exit lies outside that event
(`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.14" 6]
theorem result_05_14_clause_3_state (C : StateLearning Ω N n T Λ J) {R r k : ℕ}
    (hR : 0 < R) (hr : 0 < r) (S : Ω → Finset (Fin R × Fin r)) (ρ : Ω → Fin R)
    (σ : Ω → Equiv.Perm (Fin r)) (content truth guess : Ω → Fin r → Fin N) (slot : Fin r → ℕ)
    (p U : Ω → Fin r → ℝ) {x0 a d ℓ Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hH : d + ℓ + ((r : ℝ) - 1) * Δ ≤ C.horizon)
    (hcard : ∀ z, (S z).card = k)
    (hcfg : ∀ c, MeasurableSet {z | (S z, ρ z, σ z) = c})
    (cue : ∀ S0 ρ0, C.run.data.μ.real {z | S z = S0 ∧ ρ z = ρ0} =
      C.run.data.μ.real {z | S z = S0} / R)
    (exchangeable : ∀ (π : Equiv.Perm (Fin r)) (B : Set (Fin r → Bool)),
      C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z (π j)) ∈ S z)) ∈ B} =
        C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z j) ∈ S z)) ∈ B})
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ c q,
      ¬ rowAvail (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ) c q →
        C.run.data.μ.real ({z | (S z, ρ z, σ z) = c} ∩ {z | guess z q = truth z q}) =
          c0 * C.run.data.μ.real {z | (S z, ρ z, σ z) = c})
    (protectedAvailable : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∈ S z →
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ))
    (fadingStart : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z → C.run.refAct z (content z q) 0 = x0)
    (fadingTarget : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z →
      ∀ s ∈ Ioc 0 (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ),
        (C.reference z).target (content z q) s = 0)
    (reportRoute : ∀ z ∈ C.run.good, ∀ q,
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) →
        LearningTargetWindow C.run z (truth z q) (p z q) (U z q))
    (guessRoute : ∀ z ∈ C.run.good, ∀ q,
      C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) < a →
        LearningTargetWindow C.run z (guess z q) (p z q) (U z q))
    (release : ∀ z ∈ C.run.good, ∀ q,
      p z q ≤ (C.run.schedule z).release (slot q) ∧ (C.run.schedule z).release (slot q) ≤ U z q)
    (containedC : C.Contained) (inputExitC : C.control.εu = 0) :
    (((timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℕ) : ℤ) =
      min (r : ℤ) (max 0 (1 + ⌊(Real.log (x0 / a) / C.experiment.data.data.activity.ν - d - ℓ) /
        Δ⌋)) ∧
    |(∫ z, rowRead ((R : ℝ) * r) truth z (fun q ↦ (C.run.record (slot q) z).2) ∂C.run.data.μ) -
      (((R : ℝ) * r) * c0 + (1 - c0) * (k + ((R : ℝ) * r - k) *
        (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℝ) / r))| ≤
      ((R : ℝ) * r) * C.run.control.failure) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨result_05_14_clause_3_general C.toNoise hR hr S ρ σ content truth guess slot p U hx0 ha hΔ hd hℓ
    hH hcard hcfg cue exchangeable htruth hguess matched protectedAvailable fadingStart fadingTarget
    reportRoute guessRoute release,
    C.onOwnNoise_of_good_of_exit containedC inputExitC⟩

/-- 05.14 clause 5 (14.6)–(14.7), strict gap; ORDER O11 (repairs O09). Admission-and-adapter: C (the
partial-report trials) and W (the whole-report trials), admitted applications of one mind (the
same rate ν, sameMind), each with a continuing-learning reference and its corridor control. Own
conditions: for C, every own condition of clause 3 (rows, protected set, a uniform cue independent
of S, an order exchangeable relative to S, matched guessing, protected availability, fading,
report and guess routes, releases);
for W, its N=Rr positions with a protected set SW of the same k on every draw, measurable,
matched guessing at unprotected positions with the same c0, protected positions available at
their whole-report selection, every other position selected no earlier than kΔ and within W's
horizon (whole report takes the protected first), starting at x0 with zero reference target
until selected, the regime L=ν⁻¹log(x0/a)<kΔ of (14.6), and W's report and guess routes
(target windows, any read) with releases; and the reference advantage (1-c0)(N-k)J/r larger
than N(eps_C+eps_W) (gap). Supplied step: none; both reference means, the row's
Nc0+(1-c0)[k+(N-k)J/r] and the whole report's Nc0+(1-c0)k, are derived. Conclusion: the actual
expected whole-report score is strictly below the actual expected row-extrapolated score. No
worked compatible case: no built case has several contents with chosen targets. -/
@[clause "05.14" 5]
theorem result_05_14_clause_5 (C W : AdmittedLearning Ω N n T Λ J) {R r k : ℕ}
    (hR : 0 < R) (hr : 0 < r) (S : Ω → Finset (Fin R × Fin r)) (ρ : Ω → Fin R)
    (σ : Ω → Equiv.Perm (Fin r)) (content truth guess : Ω → Fin r → Fin N) (slot : Fin r → ℕ)
    (p U : Ω → Fin r → ℝ) {x0 a d ℓ Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hH : d + ℓ + ((r : ℝ) - 1) * Δ ≤ C.horizon)
    (hcard : ∀ z, (S z).card = k)
    (hcfg : ∀ c, MeasurableSet {z | (S z, ρ z, σ z) = c})
    (cue : ∀ S0 ρ0, C.run.data.μ.real {z | S z = S0 ∧ ρ z = ρ0} =
      C.run.data.μ.real {z | S z = S0} / R)
    (exchangeable : ∀ (π : Equiv.Perm (Fin r)) (B : Set (Fin r → Bool)),
      C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z (π j)) ∈ S z)) ∈ B} =
        C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z j) ∈ S z)) ∈ B})
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ c q,
      ¬ rowAvail (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ) c q →
        C.run.data.μ.real ({z | (S z, ρ z, σ z) = c} ∩ {z | guess z q = truth z q}) =
          c0 * C.run.data.μ.real {z | (S z, ρ z, σ z) = c})
    (protectedAvailable : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∈ S z →
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ))
    (fadingStart : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z → C.run.refAct z (content z q) 0 = x0)
    (fadingTarget : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z →
      ∀ s ∈ Ioc 0 (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ),
        (C.reference z).target (content z q) s = 0)
    (reportRoute : ∀ z ∈ C.run.good, ∀ q,
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) →
        LearningTargetWindow C.run z (truth z q) (p z q) (U z q))
    (guessRoute : ∀ z ∈ C.run.good, ∀ q,
      C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) < a →
        LearningTargetWindow C.run z (guess z q) (p z q) (U z q))
    (release : ∀ z ∈ C.run.good, ∀ q,
      p z q ≤ (C.run.schedule z).release (slot q) ∧ (C.run.schedule z).release (slot q) ≤ U z q)
    (SW : Ω → Finset (Fin (R * r))) (contentW truthW guessW : Ω → Fin (R * r) → Fin N)
    (slotW : Fin (R * r) → ℕ) (pW UW selW : Ω → Fin (R * r) → ℝ)
    (sameMind : W.experiment.data.data.activity.ν = C.experiment.data.data.activity.ν)
    (regime : Real.log (x0 / a) / C.experiment.data.data.activity.ν < k * Δ)
    (hcardW : ∀ z, (SW z).card = k) (hSW : ∀ S0, MeasurableSet {z | SW z = S0})
    (htruthW : ∀ q, Measurable (fun z ↦ truthW z q))
    (hguessW : ∀ q, MeasurableSet {z | guessW z q = truthW z q})
    (matchedW : ∀ S0 q, q ∉ S0 →
      W.run.data.μ.real ({z | SW z = S0} ∩ {z | guessW z q = truthW z q}) =
        c0 * W.run.data.μ.real {z | SW z = S0})
    (protectedAvailableW : ∀ z ∈ W.run.good, ∀ q ∈ SW z,
      a ≤ W.run.refAct z (contentW z q) (selW z q))
    (lateSelectionW : ∀ z ∈ W.run.good, ∀ q ∉ SW z, k * Δ ≤ selW z q ∧ selW z q ≤ W.horizon)
    (fadingStartW : ∀ z ∈ W.run.good, ∀ q ∉ SW z, W.run.refAct z (contentW z q) 0 = x0)
    (fadingTargetW : ∀ z ∈ W.run.good, ∀ q ∉ SW z, ∀ s ∈ Ioc 0 (selW z q),
      (W.reference z).target (contentW z q) s = 0)
    (reportRouteW : ∀ z ∈ W.run.good, ∀ q, a ≤ W.run.refAct z (contentW z q) (selW z q) →
      LearningTargetWindow W.run z (truthW z q) (pW z q) (UW z q))
    (guessRouteW : ∀ z ∈ W.run.good, ∀ q, W.run.refAct z (contentW z q) (selW z q) < a →
      LearningTargetWindow W.run z (guessW z q) (pW z q) (UW z q))
    (releaseW : ∀ z ∈ W.run.good, ∀ q,
      pW z q ≤ (W.run.schedule z).release (slotW q) ∧
        (W.run.schedule z).release (slotW q) ≤ UW z q)
    (gap : ((R : ℝ) * r) * (C.run.control.failure + W.run.control.failure) <
      (1 - c0) * ((R : ℝ) * r - k) *
        (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℝ) / r) :
    (∫ z, correctCount (truthW z) (fun q ↦ (W.run.record (slotW q) z).2) ∂W.run.data.μ) <
      ∫ z, rowRead ((R : ℝ) * r) truth z (fun q ↦ (C.run.record (slot q) z).2) ∂C.run.data.μ :=
  result_05_14_clause_5_general C.toNoise W.toNoise hR hr S ρ σ content truth guess slot p U hx0 ha
    hΔ hd hℓ hH hcard hcfg cue exchangeable htruth hguess matched protectedAvailable fadingStart
    fadingTarget reportRoute guessRoute release SW contentW truthW guessW slotW pW UW selW sameMind
    regime hcardW hSW htruthW hguessW matchedW protectedAvailableW lateSelectionW fadingStartW
    fadingTargetW reportRouteW guessRouteW releaseW gap

/-- 05.14 clause 6 (the general-noise remainder: clause 5's statement (14.6)–(14.7), strict gap, on
the mind's own noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the
mind's own noise (each experiment an admitted instance whose noise amplitude reads its state, input
and focus, C3, with its ground, world, square-integrable start, the bridge's truncation radius and
input clamp, and each row's loading bound over the truncation): C (the partial-report trials) and W
(the whole-report trials), admitted applications of one mind (the same rate ν, sameMind), each with
a continuing-learning reference and its corridor control. Own conditions: for C, every own condition
of clause 3 (rows, protected set, a uniform cue independent of S, an order exchangeable relative to
S, matched guessing, protected availability, fading, report and guess routes, releases); for W, its
N=Rr positions with a protected set SW of the same k on every draw, measurable, matched guessing at
unprotected positions with the same c0, protected positions available at their whole-report
selection, every other position selected no earlier than kΔ and within W's horizon (whole report
takes the protected first), starting at x0 with zero reference target until selected, the regime
L=ν⁻¹log(x0/a)<kΔ of (14.6), and W's report and guess routes (target windows, any read) with
releases; and the reference advantage (1-c0)(N-k)J/r larger than N(eps_C+eps_W) (gap). Supplied
step: none; both reference means, the row's Nc0+(1-c0)[k+(N-k)J/r] and the whole report's
Nc0+(1-c0)k, are derived. Conclusion: the actual expected whole-report score is strictly below the
actual expected row-extrapolated score. No worked compatible case: no built case has several
contents with chosen targets. No input exit (inputExit): the control's input-exit allowance ε_u is
zero, as on the Claim's own box: (14.1)–(14.4) stop on a coefficient box that bounds the input (e ≤
e_*), and a known uniform input bound gives ε_u = 0 (02.20), so the control's world event has full
mass. Each failure allowance eps is then (14.1)'s budget for that run alone: min{1, Σ over the
coordinates whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at the
control's source levels and G_c the experiment's loading bound of row c over the truncation, the
stopped bracket V_c = G_c²H. On the corridor's event of each run the run is the mind's run on its
own noise through H (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own
state, input and focus): the truncation contains the corridor (`Contained`: radius at least B + C,
clamp at least U, horizon at least H), so its exit lies outside that event
(`onOwnNoise_of_good_of_exit`), and no failure beyond eps is charged. -/
@[clause "05.14" 6]
theorem result_05_14_clause_5_state (C W : StateLearning Ω N n T Λ J) {R r k : ℕ}
    (hR : 0 < R) (hr : 0 < r) (S : Ω → Finset (Fin R × Fin r)) (ρ : Ω → Fin R)
    (σ : Ω → Equiv.Perm (Fin r)) (content truth guess : Ω → Fin r → Fin N) (slot : Fin r → ℕ)
    (p U : Ω → Fin r → ℝ) {x0 a d ℓ Δ c0 : ℝ} (hx0 : 0 < x0) (ha : 0 < a) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (hℓ : 0 ≤ ℓ) (hH : d + ℓ + ((r : ℝ) - 1) * Δ ≤ C.horizon)
    (hcard : ∀ z, (S z).card = k)
    (hcfg : ∀ c, MeasurableSet {z | (S z, ρ z, σ z) = c})
    (cue : ∀ S0 ρ0, C.run.data.μ.real {z | S z = S0 ∧ ρ z = ρ0} =
      C.run.data.μ.real {z | S z = S0} / R)
    (exchangeable : ∀ (π : Equiv.Perm (Fin r)) (B : Set (Fin r → Bool)),
      C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z (π j)) ∈ S z)) ∈ B} =
        C.run.data.μ.real {z | (fun j ↦ decide ((ρ z, σ z j) ∈ S z)) ∈ B})
    (htruth : ∀ q, Measurable (fun z ↦ truth z q))
    (hguess : ∀ q, MeasurableSet {z | guess z q = truth z q})
    (matched : ∀ c q,
      ¬ rowAvail (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ) c q →
        C.run.data.μ.real ({z | (S z, ρ z, σ z) = c} ∩ {z | guess z q = truth z q}) =
          c0 * C.run.data.μ.real {z | (S z, ρ z, σ z) = c})
    (protectedAvailable : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∈ S z →
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ))
    (fadingStart : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z → C.run.refAct z (content z q) 0 = x0)
    (fadingTarget : ∀ z ∈ C.run.good, ∀ q, (ρ z, q) ∉ S z →
      ∀ s ∈ Ioc 0 (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ),
        (C.reference z).target (content z q) s = 0)
    (reportRoute : ∀ z ∈ C.run.good, ∀ q,
      a ≤ C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) →
        LearningTargetWindow C.run z (truth z q) (p z q) (U z q))
    (guessRoute : ∀ z ∈ C.run.good, ∀ q,
      C.run.refAct z (content z q) (d + ℓ + (((σ z).symm q : ℕ) : ℝ) * Δ) < a →
        LearningTargetWindow C.run z (guess z q) (p z q) (U z q))
    (release : ∀ z ∈ C.run.good, ∀ q,
      p z q ≤ (C.run.schedule z).release (slot q) ∧ (C.run.schedule z).release (slot q) ≤ U z q)
    (SW : Ω → Finset (Fin (R * r))) (contentW truthW guessW : Ω → Fin (R * r) → Fin N)
    (slotW : Fin (R * r) → ℕ) (pW UW selW : Ω → Fin (R * r) → ℝ)
    (sameMind : W.experiment.data.data.activity.ν = C.experiment.data.data.activity.ν)
    (regime : Real.log (x0 / a) / C.experiment.data.data.activity.ν < k * Δ)
    (hcardW : ∀ z, (SW z).card = k) (hSW : ∀ S0, MeasurableSet {z | SW z = S0})
    (htruthW : ∀ q, Measurable (fun z ↦ truthW z q))
    (hguessW : ∀ q, MeasurableSet {z | guessW z q = truthW z q})
    (matchedW : ∀ S0 q, q ∉ S0 →
      W.run.data.μ.real ({z | SW z = S0} ∩ {z | guessW z q = truthW z q}) =
        c0 * W.run.data.μ.real {z | SW z = S0})
    (protectedAvailableW : ∀ z ∈ W.run.good, ∀ q ∈ SW z,
      a ≤ W.run.refAct z (contentW z q) (selW z q))
    (lateSelectionW : ∀ z ∈ W.run.good, ∀ q ∉ SW z, k * Δ ≤ selW z q ∧ selW z q ≤ W.horizon)
    (fadingStartW : ∀ z ∈ W.run.good, ∀ q ∉ SW z, W.run.refAct z (contentW z q) 0 = x0)
    (fadingTargetW : ∀ z ∈ W.run.good, ∀ q ∉ SW z, ∀ s ∈ Ioc 0 (selW z q),
      (W.reference z).target (contentW z q) s = 0)
    (reportRouteW : ∀ z ∈ W.run.good, ∀ q, a ≤ W.run.refAct z (contentW z q) (selW z q) →
      LearningTargetWindow W.run z (truthW z q) (pW z q) (UW z q))
    (guessRouteW : ∀ z ∈ W.run.good, ∀ q, W.run.refAct z (contentW z q) (selW z q) < a →
      LearningTargetWindow W.run z (guessW z q) (pW z q) (UW z q))
    (releaseW : ∀ z ∈ W.run.good, ∀ q,
      pW z q ≤ (W.run.schedule z).release (slotW q) ∧
        (W.run.schedule z).release (slotW q) ≤ UW z q)
    (gap : ((R : ℝ) * r) * (C.run.control.failure + W.run.control.failure) <
      (1 - c0) * ((R : ℝ) * r - k) *
        (timelySelections r x0 a C.experiment.data.data.activity.ν d ℓ Δ : ℝ) / r)
    (containedC : C.Contained) (inputExitC : C.control.εu = 0)
    (containedW : W.Contained) (inputExitW : W.control.εu = 0) :
    ((∫ z, correctCount (truthW z) (fun q ↦ (W.run.record (slotW q) z).2) ∂W.run.data.μ) <
      ∫ z, rowRead ((R : ℝ) * r) truth z (fun q ↦ (C.run.record (slot q) z).2) ∂C.run.data.μ) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) ∧
    (∀ᵐ z ∂W.run.data.μ, z ∈ W.run.good →
      W.experiment.OnOwnNoise z W.horizon) :=
  ⟨result_05_14_clause_5_general C.toNoise W.toNoise hR hr S ρ σ content truth guess slot p U hx0 ha
    hΔ hd hℓ hH hcard hcfg cue exchangeable htruth hguess matched protectedAvailable fadingStart
    fadingTarget reportRoute guessRoute release SW contentW truthW guessW slotW pW UW selW sameMind
    regime hcardW hSW htruthW hguessW matchedW protectedAvailableW lateSelectionW fadingStartW
    fadingTargetW reportRouteW guessRouteW releaseW gap,
    C.onOwnNoise_of_good_of_exit containedC inputExitC,
    W.onOwnNoise_of_good_of_exit containedW inputExitW⟩

/-- 05.18 clause 4 (18.6)–(18.7); ORDER O09. Admission-and-adapter: C, an admitted application
with a continuing-learning reference and its corridor control; its gate g and rate ν. Own
conditions: the probe's answer slot k with distinct `matching` and `nonmatching` responses; the
tested set, every probed item in it; the root x* of the regime, whose tested components are
A_i/P-g for residue inputs A_i (`input`) and pool P (root); the settling interval [t0,tp]⊆[0,H]
ending at the probe; (18.6)'s contraction on the reference of every draw of the corridor event:
the activities start within E0 of x* at t0 (startNear), and through [t0,tp] every reference
target lies within L·B+δ of x* whenever every activity lies within B of it, 0≤L<1
(contraction: the target map's Lipschitz constant L<1 about its root, with δ the learning and
attention departures); every compared distance |x*_i-a_i| of a tested item to its comparison
level a_i (`need`) above the settling bound e=A+(E0-A)exp(-ν(1-L)(tp-t0)), A=δ/(1-L) (margins);
balanced probes, a nonmatching event of probability 1/2, each tested item probed on nonmatching
trials with probability 1/(2|T|), measurable; (14.5) with the default-matching read: on the
corridor event a nonmatching probe of an item whose reference activity at tp reaches a_i gives
`nonmatching` a target window (any read), a matching probe or an unavailable item gives
`matching` one, from the draw's phase p to its deadline U, the slot released inside it.
Supplied step: none; the settling bound (18.6) is derived from the contraction by a
maximum-coordinate comparison, the probed item's availability from it and the margins, and the
reference accuracy (18.7) from the balanced uniform probes. Conclusion: the actual probability
of a correct native probe response is within eps of 1/2+|{i∈T: A_i/P-g≥a_i}|/(2|T|). No worked
compatible case: no built case has several contents with chosen targets. -/
@[clause "05.18" 4]
theorem result_05_18_clause_4 (C : AdmittedLearning Ω N n T Λ J) (k : ℕ)
    (tested : Finset (Fin N)) (matching nonmatching : Fin N) (hmn : matching ≠ nonmatching)
    (nonmatch : Set Ω) (probe : Ω → Fin N) (input need xs : Fin N → ℝ) (p U : Ω → ℝ)
    {P L δ E0 t0 tp : ℝ}
    (root : ∀ i ∈ tested, xs i = input i / P - C.experiment.data.data.activity.g)
    (h0 : 0 ≤ t0) (htp : t0 ≤ tp) (hH : tp ≤ C.horizon) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (startNear : ∀ z ∈ C.run.good, ∀ i, |C.run.refAct z i t0 - xs i| ≤ E0)
    (contraction : ∀ z ∈ C.run.good, ∀ s ∈ Icc t0 tp, ∀ B,
      (∀ j, |C.run.refAct z j s - xs j| ≤ B) →
        ∀ i, |(C.reference z).target i s - xs i| ≤ L * B + δ)
    (margins : ∀ i ∈ tested, δ / (1 - L) + (E0 - δ / (1 - L)) *
      Real.exp (-(C.experiment.data.data.activity.ν * (1 - L)) * (tp - t0)) < |xs i - need i|)
    (hnonmatch : MeasurableSet nonmatch) (hprobe : ∀ i, MeasurableSet {z | probe z = i})
    (probeTested : ∀ z, probe z ∈ tested)
    (balanced : C.run.data.μ.real nonmatch = 1 / 2)
    (uniformProbe : ∀ i ∈ tested,
      C.run.data.μ.real (nonmatch ∩ {z | probe z = i}) = 1 / (2 * tested.card))
    (changedRoute : ∀ z ∈ C.run.good, z ∈ nonmatch →
      need (probe z) ≤ C.run.refAct z (probe z) tp →
        LearningTargetWindow C.run z nonmatching (p z) (U z))
    (sameRoute : ∀ z ∈ C.run.good, (z ∉ nonmatch ∨ C.run.refAct z (probe z) tp < need (probe z)) →
      LearningTargetWindow C.run z matching (p z) (U z))
    (release : ∀ z ∈ C.run.good,
      p z ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U z) :
    |C.run.data.μ.real {z | (C.run.record k z).2 =
        .inl (if z ∈ nonmatch then nonmatching else matching)} -
      (1 / 2 + ((tested.filter (fun i ↦ need i ≤ input i / P -
        C.experiment.data.data.activity.g)).card : ℝ) / (2 * tested.card))| ≤
      C.run.control.failure :=
  result_05_18_clause_4_general C.toNoise k tested matching nonmatching hmn nonmatch probe input
    need xs p U root h0 htp hH hL0 hL1 startNear contraction margins hnonmatch hprobe probeTested
    balanced uniformProbe changedRoute sameRoute release

/-- 05.18 clause 6 (the general-noise remainder: clause 4's statement (18.6)–(18.7), on the mind's
own noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the mind's own
noise (each experiment an admitted instance whose noise amplitude reads its state, input and focus,
C3, with its ground, world, square-integrable start, the bridge's truncation radius and input clamp,
and each row's loading bound over the truncation): C, an admitted application with a
continuing-learning reference and its corridor control; its gate g and rate ν. Own conditions: the
probe's answer slot k with distinct `matching` and `nonmatching` responses; the tested set, every
probed item in it; the root x* of the regime, whose tested components are A_i/P-g for residue inputs
A_i (`input`) and pool P (root); the settling interval [t0,tp]⊆[0,H] ending at the probe; (18.6)'s
contraction on the reference of every draw of the corridor event: the activities start within E0 of
x* at t0 (startNear), and through [t0,tp] every reference target lies within L·B+δ of x* whenever
every activity lies within B of it, 0≤L<1 (contraction: the target map's Lipschitz constant L<1
about its root, with δ the learning and attention departures); every compared distance |x*_i-a_i| of
a tested item to its comparison level a_i (`need`) above the settling bound
e=A+(E0-A)exp(-ν(1-L)(tp-t0)), A=δ/(1-L) (margins); balanced probes, a nonmatching event of
probability 1/2, each tested item probed on nonmatching trials with probability 1/(2|T|),
measurable; (14.5) with the default-matching read: on the corridor event a nonmatching probe of an
item whose reference activity at tp reaches a_i gives `nonmatching` a target window (any read), a
matching probe or an unavailable item gives `matching` one, from the draw's phase p to its deadline
U, the slot released inside it. Supplied step: none; the settling bound (18.6) is derived from the
contraction by a maximum-coordinate comparison, the probed item's availability from it and the
margins, and the reference accuracy (18.7) from the balanced uniform probes. Conclusion: the actual
probability of a correct native probe response is within eps of 1/2+|{i∈T: A_i/P-g≥a_i}|/(2|T|). No
worked compatible case: no built case has several contents with chosen targets. No input exit
(inputExit): the control's input-exit allowance ε_u is zero, as on the Claim's own box:
(14.1)–(14.4) stop on a coefficient box that bounds the input (e ≤ e_*), and a known uniform input
bound gives ε_u = 0 (02.20), so the control's world event has full mass. Each failure allowance eps
is then (14.1)'s budget for that run alone: min{1, Σ over the coordinates whose loading is not
identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's source levels and G_c
the experiment's loading bound of row c over the truncation, the stopped bracket V_c = G_c²H. On the
corridor's event of each run the run is the mind's run on its own noise through H (`OnOwnNoise`: the
bridge's state, its noise the instance's amplitude at its own state, input and focus): the
truncation contains the corridor (`Contained`: radius at least B + C, clamp at least U, horizon at
least H), so its exit lies outside that event (`onOwnNoise_of_good_of_exit`), and no failure beyond
eps is charged. -/
@[clause "05.18" 6]
theorem result_05_18_clause_4_state (C : StateLearning Ω N n T Λ J) (k : ℕ)
    (tested : Finset (Fin N)) (matching nonmatching : Fin N) (hmn : matching ≠ nonmatching)
    (nonmatch : Set Ω) (probe : Ω → Fin N) (input need xs : Fin N → ℝ) (p U : Ω → ℝ)
    {P L δ E0 t0 tp : ℝ}
    (root : ∀ i ∈ tested, xs i = input i / P - C.experiment.data.data.activity.g)
    (h0 : 0 ≤ t0) (htp : t0 ≤ tp) (hH : tp ≤ C.horizon) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (startNear : ∀ z ∈ C.run.good, ∀ i, |C.run.refAct z i t0 - xs i| ≤ E0)
    (contraction : ∀ z ∈ C.run.good, ∀ s ∈ Icc t0 tp, ∀ B,
      (∀ j, |C.run.refAct z j s - xs j| ≤ B) →
        ∀ i, |(C.reference z).target i s - xs i| ≤ L * B + δ)
    (margins : ∀ i ∈ tested, δ / (1 - L) + (E0 - δ / (1 - L)) *
      Real.exp (-(C.experiment.data.data.activity.ν * (1 - L)) * (tp - t0)) < |xs i - need i|)
    (hnonmatch : MeasurableSet nonmatch) (hprobe : ∀ i, MeasurableSet {z | probe z = i})
    (probeTested : ∀ z, probe z ∈ tested)
    (balanced : C.run.data.μ.real nonmatch = 1 / 2)
    (uniformProbe : ∀ i ∈ tested,
      C.run.data.μ.real (nonmatch ∩ {z | probe z = i}) = 1 / (2 * tested.card))
    (changedRoute : ∀ z ∈ C.run.good, z ∈ nonmatch →
      need (probe z) ≤ C.run.refAct z (probe z) tp →
        LearningTargetWindow C.run z nonmatching (p z) (U z))
    (sameRoute : ∀ z ∈ C.run.good, (z ∉ nonmatch ∨ C.run.refAct z (probe z) tp < need (probe z)) →
      LearningTargetWindow C.run z matching (p z) (U z))
    (release : ∀ z ∈ C.run.good,
      p z ≤ (C.run.schedule z).release k ∧ (C.run.schedule z).release k ≤ U z)
    (containedC : C.Contained) (inputExitC : C.control.εu = 0) :
    (|C.run.data.μ.real {z | (C.run.record k z).2 =
        .inl (if z ∈ nonmatch then nonmatching else matching)} -
      (1 / 2 + ((tested.filter (fun i ↦ need i ≤ input i / P -
        C.experiment.data.data.activity.g)).card : ℝ) / (2 * tested.card))| ≤
      C.run.control.failure) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨result_05_18_clause_4_general C.toNoise k tested matching nonmatching hmn nonmatch probe input
    need xs p U root h0 htp hH hL0 hL1 startNear contraction margins hnonmatch hprobe probeTested
    balanced uniformProbe changedRoute sameRoute release,
    C.onOwnNoise_of_good_of_exit containedC inputExitC⟩

/-- 05.23 clause 2 (23.1)–(23.5), count error; ORDER O12 (repairs O11). Admission-and-adapter: C, an
admitted application for one event type at one assigned follow-up delay D, with a
continuing-learning reference and its corridor control; its rate ν and gate g. Own conditions: d
details of the stratum, each with its event cue c_j, original detail o_j and replacement e_j
(distinct outputs); the participant's own report order on each draw (order: native slot k of the
session reports detail order(k)), which may differ between draws; (23.1) on the reference of every
draw of the corridor event: the link advantage w_j=W_{o_j c_j}-W_{e_j c_j} starts within e_w≥0 of
w0, and the difference of the two complete II drifts stays within r_w≥0 of -γw_j (γ>0) through
[0,D]; the report phase of each detail from its own start p to p+s1 within the horizon
(0<s0≤s1): o_j and e_j read by their activity (O=x), starting at a common x_b; their reference
targets differing by κ(w_j(D)-K_j) within η≥0, κ>0 being the cue activity over the common pool and
K_j the competing support in cue-link units, both targets at least b_-; the early bound x_b and
the held curve toward 1-g from x_b at s0 below the action bar minus the score error E; the late
bound, the held curve toward b_- from x_b at s1 at least the bar plus E; every other output below
the bar minus E; the detail's slot in the participant's order released anywhere in [p,p+s1]; the
lab's coding of the complete answer (code: any measurable reading of the session's record of
native labels through its end, the horizon, the record of every slot, at least 0 and at most
B_C≥d consistent units on every record, and on a record whose first d slots answer the d details
in some order, each with its original or its replacement, the number answered with the original,
whatever acts follow the d-th answer); (23.4) each K_j a random variable with
P(K_j≤w0e^{-γD})=F(w0e^{-γD}) and density at most L_K, P(K_j∈[u,v])≤L_K(v-u). Supplied step:
none; (23.1)'s bound |w_j(D)-w0e^{-γD}|≤E_w=e_we^{-γD}+(r_w/γ)(1-e^{-γD}) is derived by variation
of constants, (23.3)'s race (the original reported when K_j<w0e^{-γD}-Δ, the replacement when
K_j>w0e^{-γD}+Δ, Δ=E_w+(η+2E/(1-e^{-νs0}))/κ) from the activity gap under V's largest-score rule,
and on the corridor event the session's record: an answer at the original or the replacement in
each detail's slot, any acts after the d-th answer allowed. Conclusion: the actual expected coded
consistent count of the complete answer is within 2dL_KΔ+B_C·eps of d·F(w0e^{-γD}), (23.5). No
independence between details is used. No worked compatible case: no built case has several
contents with chosen targets. -/
@[clause "05.23" 2]
theorem result_05_23_clause_2 (C : AdmittedLearning Ω N n T Λ J) {d : ℕ}
    (cue orig repl : Fin d → Fin N) (order : Ω → Equiv.Perm (Fin d)) (K : Fin d → Ω → ℝ)
    (p : Ω → Fin d → ℝ) (F : ℝ → ℝ) (code : (ℕ → Fin N ⊕ Unit) → ℝ)
    {w0 γ D ew rw κ η s0 s1 xb bm LK BC : ℝ}
    (hγ : 0 < γ) (hD : 0 ≤ D) (hDH : D ≤ C.horizon) (hκ : 0 < κ) (hs0 : 0 < s0)
    (hs01 : s0 ≤ s1) (hew : 0 ≤ ew) (hrw : 0 ≤ rw) (hη : 0 ≤ η)
    (hne : ∀ j, orig j ≠ repl j)
    (hout : ∀ j, C.run.data.reads.outputs (orig j) = true ∧
      C.run.data.reads.outputs (repl j) = true)
    (initial : ∀ z ∈ C.run.good, ∀ j, |C.run.refCoordinate z (.inl (orig j, cue j)) 0 -
      C.run.refCoordinate z (.inl (repl j, cue j)) 0 - w0| ≤ ew)
    (coefficients : ∀ z ∈ C.run.good, ∀ j, ∀ s ∈ Icc 0 D,
      |C.run.refDrift z s (.inl (orig j, cue j)) - C.run.refDrift z s (.inl (repl j, cue j)) +
        γ * (C.run.refCoordinate z (.inl (orig j, cue j)) s -
          C.run.refCoordinate z (.inl (repl j, cue j)) s)| ≤ rw)
    (phase : ∀ z ∈ C.run.good, ∀ j, 0 ≤ p z j ∧ p z j + s1 ≤ C.horizon)
    (reads : ∀ z ∈ C.run.good, ∀ j, ∀ t ∈ Icc (p z j) (p z j + s1),
      C.run.score z (orig j) t = C.run.refAct z (orig j) t ∧
        C.run.score z (repl j) t = C.run.refAct z (repl j) t)
    (commonStart : ∀ z ∈ C.run.good, ∀ j,
      C.run.refAct z (orig j) (p z j) = xb ∧ C.run.refAct z (repl j) (p z j) = xb)
    (support : ∀ z ∈ C.run.good, ∀ j, ∀ s ∈ Ioc (p z j) (p z j + s1),
      |(C.reference z).target (orig j) s - (C.reference z).target (repl j) s -
        κ * (C.run.refCoordinate z (.inl (orig j, cue j)) D -
          C.run.refCoordinate z (.inl (repl j, cue j)) D - K j z)| ≤ η)
    (floor : ∀ z ∈ C.run.good, ∀ j, ∀ s ∈ Ioc (p z j) (p z j + s1),
      bm ≤ (C.reference z).target (orig j) s ∧ bm ≤ (C.reference z).target (repl j) s)
    (early : xb < C.run.data.reads.actionBar - C.run.error ∧
      referenceActivity C.experiment.data.data.activity.ν
        (1 - C.experiment.data.data.activity.g) xb s0 < C.run.data.reads.actionBar - C.run.error)
    (late : C.run.data.reads.actionBar + C.run.error ≤
      referenceActivity C.experiment.data.data.activity.ν bm xb s1)
    (others : ∀ z ∈ C.run.good, ∀ j, ∀ o, o ≠ orig j → o ≠ repl j →
      C.run.data.reads.outputs o = true → ∀ t ∈ Icc (p z j) (p z j + s1),
        C.run.score z o t < C.run.data.reads.actionBar - C.run.error)
    (release : ∀ z ∈ C.run.good, ∀ j, p z j ≤ (C.run.schedule z).release ((order z).symm j) ∧
      (C.run.schedule z).release ((order z).symm j) ≤ p z j + s1)
    (hcode : Measurable code) (hBC : (d : ℝ) ≤ BC) (bounded : ∀ v, 0 ≤ code v ∧ code v ≤ BC)
    (coding : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (orig (π k)) ∨ v k = .inl (repl (π k))) →
        code v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (orig (π k))).card : ℝ))
    (hK : ∀ j, Measurable (K j))
    (law : ∀ j, C.run.data.μ.real {z | K j z ≤ w0 * Real.exp (-γ * D)} =
      F (w0 * Real.exp (-γ * D)))
    (density : ∀ j, ∀ u v, u ≤ v → C.run.data.μ.real {z | K j z ∈ Icc u v} ≤ LK * (v - u)) :
    |(∫ z, code (fun k ↦ (C.run.record k z).2) ∂C.run.data.μ) - d * F (w0 * Real.exp (-γ * D))| ≤
      2 * d * LK * ((ew * Real.exp (-γ * D) + rw / γ * (1 - Real.exp (-γ * D))) +
        (η + 2 * C.run.error /
          (1 - Real.exp (-C.experiment.data.data.activity.ν * s0))) / κ) +
      BC * C.run.control.failure :=
  result_05_23_clause_2_general C.toNoise cue orig repl order K p F code hγ hD hDH hκ hs0 hs01 hew
    hrw hη hne hout initial coefficients phase reads commonStart support floor early late others
    release hcode hBC bounded coding hK law density

/-- 05.23 clause 7 (the general-noise remainder: clause 2's statement (23.1)–(23.5), count error, on
the mind's own noise); ORDER O26 (O24's statement with no input exit). Admission-and-adapter, on the
mind's own noise (each experiment an admitted instance whose noise amplitude reads its state, input
and focus, C3, with its ground, world, square-integrable start, the bridge's truncation radius and
input clamp, and each row's loading bound over the truncation): C, an admitted application for one
event type at one assigned follow-up delay D, with a continuing-learning reference and its corridor
control; its rate ν and gate g. Own conditions: d details of the stratum, each with its event cue
c_j, original detail o_j and replacement e_j (distinct outputs); the participant's own report order
on each draw (order: native slot k of the session reports detail order(k)), which may differ between
draws; (23.1) on the reference of every draw of the corridor event: the link advantage w_j=W_{o_j
c_j}-W_{e_j c_j} starts within e_w≥0 of w0, and the difference of the two complete II drifts stays
within r_w≥0 of -γw_j (γ>0) through [0,D]; the report phase of each detail from its own start p to
p+s1 within the horizon (0<s0≤s1): o_j and e_j read by their activity (O=x), starting at a common
x_b; their reference targets differing by κ(w_j(D)-K_j) within η≥0, κ>0 being the cue activity over
the common pool and K_j the competing support in cue-link units, both targets at least b_-; the
early bound x_b and the held curve toward 1-g from x_b at s0 below the action bar minus the score
error E; the late bound, the held curve toward b_- from x_b at s1 at least the bar plus E; every
other output below the bar minus E; the detail's slot in the participant's order released anywhere
in [p,p+s1]; the lab's coding of the complete answer (code: any measurable reading of the session's
record of native labels through its end, the horizon, the record of every slot, at least 0 and at
most B_C≥d consistent units on every record, and on a record whose first d slots answer the d
details in some order, each with its original or its replacement, the number answered with the
original, whatever acts follow the d-th answer); (23.4) each K_j a random variable with
P(K_j≤w0e^{-γD})=F(w0e^{-γD}) and density at most L_K, P(K_j∈[u,v])≤L_K(v-u). Supplied step: none;
(23.1)'s bound |w_j(D)-w0e^{-γD}|≤E_w=e_we^{-γD}+(r_w/γ)(1-e^{-γD}) is derived by variation of
constants, (23.3)'s race (the original reported when K_j<w0e^{-γD}-Δ, the replacement when
K_j>w0e^{-γD}+Δ, Δ=E_w+(η+2E/(1-e^{-νs0}))/κ) from the activity gap under V's largest-score rule,
and on the corridor event the session's record: an answer at the original or the replacement in each
detail's slot, any acts after the d-th answer allowed. Conclusion: the actual expected coded
consistent count of the complete answer is within 2dL_KΔ+B_C·eps of d·F(w0e^{-γD}), (23.5). No
independence between details is used. No worked compatible case: no built case has several contents
with chosen targets. No input exit (inputExit): the control's input-exit allowance ε_u is zero, as
on the Claim's own box: (14.1)–(14.4) stop on a coefficient box that bounds the input (e ≤ e_*), and
a known uniform input bound gives ε_u = 0 (02.20), so the control's world event has full mass. Each
failure allowance eps is then (14.1)'s budget for that run alone: min{1, Σ over the coordinates
whose loading is not identically zero of 2exp(−b_c²/(2G_c²H))}, b_c the allowance at the control's
source levels and G_c the experiment's loading bound of row c over the truncation, the stopped
bracket V_c = G_c²H. On the corridor's event of each run the run is the mind's run on its own noise
through H (`OnOwnNoise`: the bridge's state, its noise the instance's amplitude at its own state,
input and focus): the truncation contains the corridor (`Contained`: radius at least B + C, clamp at
least U, horizon at least H), so its exit lies outside that event (`onOwnNoise_of_good_of_exit`),
and no failure beyond eps is charged. -/
@[clause "05.23" 7]
theorem result_05_23_clause_2_state (C : StateLearning Ω N n T Λ J) {d : ℕ}
    (cue orig repl : Fin d → Fin N) (order : Ω → Equiv.Perm (Fin d)) (K : Fin d → Ω → ℝ)
    (p : Ω → Fin d → ℝ) (F : ℝ → ℝ) (code : (ℕ → Fin N ⊕ Unit) → ℝ)
    {w0 γ D ew rw κ η s0 s1 xb bm LK BC : ℝ}
    (hγ : 0 < γ) (hD : 0 ≤ D) (hDH : D ≤ C.horizon) (hκ : 0 < κ) (hs0 : 0 < s0)
    (hs01 : s0 ≤ s1) (hew : 0 ≤ ew) (hrw : 0 ≤ rw) (hη : 0 ≤ η)
    (hne : ∀ j, orig j ≠ repl j)
    (hout : ∀ j, C.run.data.reads.outputs (orig j) = true ∧
      C.run.data.reads.outputs (repl j) = true)
    (initial : ∀ z ∈ C.run.good, ∀ j, |C.run.refCoordinate z (.inl (orig j, cue j)) 0 -
      C.run.refCoordinate z (.inl (repl j, cue j)) 0 - w0| ≤ ew)
    (coefficients : ∀ z ∈ C.run.good, ∀ j, ∀ s ∈ Icc 0 D,
      |C.run.refDrift z s (.inl (orig j, cue j)) - C.run.refDrift z s (.inl (repl j, cue j)) +
        γ * (C.run.refCoordinate z (.inl (orig j, cue j)) s -
          C.run.refCoordinate z (.inl (repl j, cue j)) s)| ≤ rw)
    (phase : ∀ z ∈ C.run.good, ∀ j, 0 ≤ p z j ∧ p z j + s1 ≤ C.horizon)
    (reads : ∀ z ∈ C.run.good, ∀ j, ∀ t ∈ Icc (p z j) (p z j + s1),
      C.run.score z (orig j) t = C.run.refAct z (orig j) t ∧
        C.run.score z (repl j) t = C.run.refAct z (repl j) t)
    (commonStart : ∀ z ∈ C.run.good, ∀ j,
      C.run.refAct z (orig j) (p z j) = xb ∧ C.run.refAct z (repl j) (p z j) = xb)
    (support : ∀ z ∈ C.run.good, ∀ j, ∀ s ∈ Ioc (p z j) (p z j + s1),
      |(C.reference z).target (orig j) s - (C.reference z).target (repl j) s -
        κ * (C.run.refCoordinate z (.inl (orig j, cue j)) D -
          C.run.refCoordinate z (.inl (repl j, cue j)) D - K j z)| ≤ η)
    (floor : ∀ z ∈ C.run.good, ∀ j, ∀ s ∈ Ioc (p z j) (p z j + s1),
      bm ≤ (C.reference z).target (orig j) s ∧ bm ≤ (C.reference z).target (repl j) s)
    (early : xb < C.run.data.reads.actionBar - C.run.error ∧
      referenceActivity C.experiment.data.data.activity.ν
        (1 - C.experiment.data.data.activity.g) xb s0 < C.run.data.reads.actionBar - C.run.error)
    (late : C.run.data.reads.actionBar + C.run.error ≤
      referenceActivity C.experiment.data.data.activity.ν bm xb s1)
    (others : ∀ z ∈ C.run.good, ∀ j, ∀ o, o ≠ orig j → o ≠ repl j →
      C.run.data.reads.outputs o = true → ∀ t ∈ Icc (p z j) (p z j + s1),
        C.run.score z o t < C.run.data.reads.actionBar - C.run.error)
    (release : ∀ z ∈ C.run.good, ∀ j, p z j ≤ (C.run.schedule z).release ((order z).symm j) ∧
      (C.run.schedule z).release ((order z).symm j) ≤ p z j + s1)
    (hcode : Measurable code) (hBC : (d : ℝ) ≤ BC) (bounded : ∀ v, 0 ≤ code v ∧ code v ≤ BC)
    (coding : ∀ (π : Equiv.Perm (Fin d)) (v : ℕ → Fin N ⊕ Unit),
      (∀ k : Fin d, v k = .inl (orig (π k)) ∨ v k = .inl (repl (π k))) →
        code v = ((Finset.univ.filter fun k : Fin d ↦ v k = .inl (orig (π k))).card : ℝ))
    (hK : ∀ j, Measurable (K j))
    (law : ∀ j, C.run.data.μ.real {z | K j z ≤ w0 * Real.exp (-γ * D)} =
      F (w0 * Real.exp (-γ * D)))
    (density : ∀ j, ∀ u v, u ≤ v → C.run.data.μ.real {z | K j z ∈ Icc u v} ≤ LK * (v - u))
    (containedC : C.Contained) (inputExitC : C.control.εu = 0) :
    (|(∫ z, code (fun k ↦ (C.run.record k z).2) ∂C.run.data.μ) - d * F (w0 * Real.exp (-γ * D))| ≤
      2 * d * LK * ((ew * Real.exp (-γ * D) + rw / γ * (1 - Real.exp (-γ * D))) +
        (η + 2 * C.run.error /
          (1 - Real.exp (-C.experiment.data.data.activity.ν * s0))) / κ) +
      BC * C.run.control.failure) ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      C.experiment.OnOwnNoise z C.horizon) :=
  ⟨result_05_23_clause_2_general C.toNoise cue orig repl order K p F code hγ hD hDH hκ hs0 hs01 hew
    hrw hη hne hout initial coefficients phase reads commonStart support floor early late others
    release hcode hBC bounded coding hK law density,
    C.onOwnNoise_of_good_of_exit containedC inputExitC⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory CoholdingSource

/-- 05.25 clause 1; L85. P: an ambient measurable space and a completed
probability ground carrying the source's 15 independent Brownian sources.
E: confidence 0<zeta<1. Supplied steps: none. The three-content pair is
constructed at epsilon=1e-18 with zero incoming item rows, associate links
W_ha=W_hb=epsilon, W_hh=1/10, matched first-item drive and activity, and the
source's full I--V coefficients, scalar III reward and D4 trace. All required
activity, relation and value innovations have the same strictly positive
constant size in both arms. One measurable event of probability at least
1-zeta pays all 15+15 row errors and the complete x/W/v/trace drift residual.
Its actual native record focuses a at zero by fixed priority, releases at
one, and has no intervening focus or act through 40 epsilon<1. Awareness
AND Y remain qualified throughout. The complete target starts at a cost;
the direct link exceeds the positive full cutoff at 15 epsilon, with the
printed 3/40 and 103/4000 coefficients and paid remainders; the target and
activity have the printed 149/5050 and 198/505 late gains. Activity has a
strict early deficit and later benefit on the same event. Uniform Taylor
remainders and the 199/202000 initial deterministic target-rate coefficient
are proved from the moving complete drift. The derivative here is the
target's derivative in that drift direction, rather than a noisy-path
derivative. This is the source's selectable small-positive-noise existence
family on a finite horizon; probability claims for arbitrary fixed minds,
recall or an awareness improvement are outside its conclusion. -/
@[clause "05.25" 1]
theorem result_05_25_acquired_reversal {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    (∀ ε : ℝ, ε ∈ Icc (0 : ℝ) (1/1000000) → 0 < ε → ∀ joint,
      HasDerivAt (fun t ↦ sourceTarget joint ε (linearizedState joint ε t))
        (initialTargetRate joint ε) 0) ∧
    (∀ ε : ℝ, ε ∈ Icc (0 : ℝ) (1/1000000) →
      |initialTargetRate true ε-initialTargetRate false ε-199/202000| ≤ 1000000*ε) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      ∀ ω ∈ good, Realization (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω := by
  exact ⟨fun ε he hp joint ↦ complete_target_initial_derivative joint he hp,
    fun ε he ↦ initial_target_rate_bound he,source_realization hζ hζ1 G hG⟩

end
end MindFormal


namespace MindFormal
noncomputable section
/-- 05.29.4, L436. P: arbitrary finite admitted own-noise experiment,
coordinates and nonnegative finite intervals. Equal presences are required
only in that named specialization. E: the actual sender contrast W_ij-W_il,
receiver clock beta*M*x_i, full forcing (p_j-p_l)[(1-beta)E_i+beta*x_i]
and both original, possibly correlated innovations. All physical equations,
local integrability, exact history and forcing cancellation are proved in
SourceIdentity's fields; its clock is admission-derived nonnegative. U: none
for this clause. Full scope is every complete native finite run, with all
other columns, changing gain, values, focus, traces and acts retained.
Boundary: source presences cancel the forcing only; they remove neither
writer nor innovation. Different receivers have different clocks. This is
a source distinction, and supplies no equality of detail loss or observed
report consistency. The separate retained-value/sign/separation assertions
of 05.29.1,2,5 remain open and are not credited by this identity. -/
@[clause "05.29" 4]
theorem result_05_29_clause_4_L436 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    Retelling.SourceIdentity Ω N n T Λ J := Retelling.sourceIdentity Ω N n T Λ J

/-- 05.29.6, L436. P: the complete finite histories and the source's
explicit actual-contrast residual, initial, whole-state/exposure and original
innovation allowances; gamma>0 in F2.4. Named noise-free corners hold exactly
the printed gain, presences, receiver/cue activities, drive difference and
other-column prediction difference. E: full F2.4 residual and its sharp
initial-exponential + residual/gamma + 2b bound; F2.6 actual receiver kernel
and approximate-presence forcing +2b; F2.7 duration times the complete two
writers plus the original innovation-increment allowance, summed separately
on disjoint intervals. Both named exponentials have their exact gamma and
settling level. FiniteBounds states all these universal native conclusions.
Its finite_native_application constructs the common measurable event from
primitive strict compact-box faces and arbitrary integrated stopped original
brackets, including zero bracket, then removes the artificial stop; no desired
native event or pointwise loading cap is assumed. P for that application are
the primitive box/world/stream/variance hypotheses and complete statewise
residual bounds, rather than bounds on an assumed good unknown path. U: none
for this clause. Boundary: all input, focus, value, other-column and native
clock changes remain in the residual and forcing. Small external detail input
alone is insufficient. F2.7 bounds the direct changes on the specified
intervals only; all subsequent indirect state/report effects require their
own propagation. No lab-arm equality, empirical retelling result, new FB5.3
report theorem, or full 05.28/15.8 claim is made. -/
@[clause "05.29" 6]
theorem result_05_29_clause_6_L436 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    Retelling.FiniteBounds Ω N n T Λ J := Retelling.finiteBounds Ω N n T Λ J

/-- 05.29.7, L436. P: two arbitrary complete native finite histories,
possibly different receivers/cues, a nonnegative interval and any declared
loss tolerance. Exact sufficient matching uses equal entering contrasts and
matching complete loss, forcing and original innovation paths on that
interval. E: MatchedHistories derives the two exact loss-difference formulas,
their necessary-and-sufficient computed-history tolerance criteria, and
sufficient exact-matching implications from the original native equations.
Each receiver's realized exposure clock stays separate; detail forcing
contains every other column and all later alternative support, and source
forcing contains the full receiver prediction error. U: none for this
conditional mechanism. No matching outcome is an extra premise. Full source
Boundary: age, event value/confidence, absent external detail input, or equal
source-link decay alone do not supply matching detail histories. Which
detail/source returns determines the writer's direction; repetition permits
preservation, replacement or little change. The theorem concludes matching
of the specified native contrasts, and the computed criterion for similar
contrast loss. Converting this into equal open-report consistency additionally
requires the source's later support/native V scoring conditions; neither
report equality nor an empirical flashbulb conclusion is asserted here. -/
@[clause "05.29" 7]
theorem result_05_29_clause_7_L436 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    Retelling.MatchedHistories Ω N n T Λ J := Retelling.matchedHistories Ω N n T Λ J
end
end MindFormal


namespace MindFormal
noncomputable section
/-- 05.28.3, L442. P: any admitted complete finite native experiment, with
all original state-dependent Brownian amplitudes. The exact/approximate
presence histories are required only in their named specializations, with
ell and epsilon nonnegative. E: VectorIdentity gives F1.1 on every phase,
component, rate and value horizon, using the full signed vector response to
the complete other-content forecast and received input. F1.2 retains the
original event/detail innovation difference; its approximate version pays
eta_m times the integral of epsilon times the absolute response component.
Response integrability follows from the primitive bounded strict-past world
and compact continuous state image. One common probability-one construction
event identifies the complete native state and both original innovations.
U: none for this clause. There is no identity-response restriction or
pointwise noise/factor cap. Values remain signed; aversive components,
flat response and co-valued details are compatible. This identity does not
supply access, an unsaturated drive, a rival/category margin, retention or
a native confidence report; those require the source's separate conditions.
The original full pool, both writers, focus, actions and returns continue. -/
@[clause "05.28" 3]
theorem result_05_28_clause_3_L442 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    ValueRetention.VectorIdentity Ω N n T Λ J :=
  ValueRetention.vectorIdentity Ω N n T Λ J

/-- 05.28.4, L442. P: the same arbitrary admitted complete native runs and
printed proportional presence histories. E: AllocationIdentity proves that
III scales the common full signed vector response by each content's presence,
with no event/detail-label selector. After explicitly subtracting each
original innovation, co-present detail writes equal ell times event writes;
for ell>0 their positive-learning conditions are equivalent. A different
corrected allocation requires an actual distinction somewhere in the presence
history. The inherited approximate bound retains both original innovations.
Nonpositive and zero response give nonpositive and zero III drift, respectively;
large absolute surprise or monotonicity alone therefore supplies no positive
write. These are derived implications, not an assumed acquired value or rating.
U: none for this clause. Aversive components and co-valued details remain;
noise may decide a thin margin. Different later returns or unrewarded exposure
can separate histories. Access despite stored value, drive saturation, moving
competitors, category thresholds, ties/tangency/deferral and actual IV/V reports
retain their separate source conditions. No empirical flashbulb headline or
full acquisition/retention/confidence result is claimed by this allocation. -/
@[clause "05.28" 4]
theorem result_05_28_clause_4_L442 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    ValueRetention.AllocationIdentity Ω N n T Λ J :=
  ValueRetention.allocationIdentity Ω N n T Λ J
end
end MindFormal

namespace MindFormal
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- 05.27.2; L453. P: two complete raw-input arrays of the same ReLU
instance, sigma>0, a positive sender activity and both positive receiver
targets. E: CH1.1's exact complete-pool difference and strict cutoff test.
U: none for this pointwise clause. All rows, drives, residue, vector values,
focus and returned input enter the arrays; no other input is held matched.
At a closed target gate use the positive parts, not the unclipped identity. -/
@[clause "05.27" 2]
theorem result_05_27_clause_2_L453 {C : Type*} [Fintype C]
    {σ g sender link : ℝ} (hσ : 0 < σ) (single joint : C → ℝ)
    (i : C) (hx : 0 < sender)
    (ha : 0 < CoholdingCH1.reluLoad single i / pool σ (CoholdingCH1.reluLoad single)-g)
    (hb : 0 < CoholdingCH1.reluLoad joint i / pool σ (CoholdingCH1.reluLoad joint)-g) :
    normalizedTarget σ g (CoholdingCH1.reluLoad joint) i-
        normalizedTarget σ g (CoholdingCH1.reluLoad single) i =
      CoholdingCH1.restPool σ (CoholdingCH1.reluLoad single) i*sender*
        (link-CoholdingCH1.cutoff σ (CoholdingCH1.reluLoad single)
          (CoholdingCH1.reluLoad joint) i sender link) /
        (pool σ (CoholdingCH1.reluLoad single)*pool σ (CoholdingCH1.reluLoad joint)) ∧
    (normalizedTarget σ g (CoholdingCH1.reluLoad single) i <
        normalizedTarget σ g (CoholdingCH1.reluLoad joint) i ↔
      CoholdingCH1.cutoff σ (CoholdingCH1.reluLoad single)
        (CoholdingCH1.reluLoad joint) i sender link < link) := by
  exact ⟨CoholdingCH1.target_difference hσ _ _
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i hx ha hb,
    CoholdingCH1.help_iff hσ _ _ (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      i hx ha hb⟩

/-- 05.27.3; L453. P: the same positive-target ReLU paired state,
g>=0, positive sender and 0<complete chi<link. E: current help, and cost
after deleting ONLY that link's present raw-input contribution. The entire
other pool is retained; deletion may close the receiver gate, in which case
its zero target remains below the positive comparison target. U: none.
This is a current-state deletion, not another run with a disabled writer. -/
@[clause "05.27" 3]
theorem result_05_27_clause_3_L453 {C : Type*} [Fintype C]
    {σ g sender link : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g)
    (single joint : C → ℝ) (i : C) (hx : 0 < sender)
    (ha : 0 < CoholdingCH1.reluLoad single i / pool σ (CoholdingCH1.reluLoad single)-g)
    (hb : 0 < CoholdingCH1.reluLoad joint i / pool σ (CoholdingCH1.reluLoad joint)-g)
    (hc : 0 < CoholdingCH1.cutoff σ (CoholdingCH1.reluLoad single)
      (CoholdingCH1.reluLoad joint) i sender link)
    (hw : CoholdingCH1.cutoff σ (CoholdingCH1.reluLoad single)
      (CoholdingCH1.reluLoad joint) i sender link < link) :
    normalizedTarget σ g (CoholdingCH1.reluLoad single) i <
        normalizedTarget σ g (CoholdingCH1.reluLoad joint) i ∧
      normalizedTarget σ g
        (CoholdingCH1.reluLoad (Function.update joint i (joint i-sender*link))) i <
        normalizedTarget σ g (CoholdingCH1.reluLoad single) i :=
  CoholdingCH1.relu_indispensable hσ hg single joint i hx ha hb hc hw

/-- 05.27.4; L453. P: a differentiable interval of the FULL deterministic
reference obeying its original assembled II and the derivative of its
complete current cutoff. E: CH1.3, contact velocity, local upward crossing
when that velocity is positive, and Delta z=-Delta chi at a continuous-link
input/focus switch. Both writers and the entire D3 value array enter the
gain. U: none for this identity. The law is universal in differentiable chi,
so includes CH1.1 evaluated on any compatible paired references. A rough
or noisy cutoff has only the pointwise test; no derivative, equality at first
help, global monotonicity or solved physical-time clock is asserted there. -/
@[clause "05.27" 4]
theorem result_05_27_clause_4_L453 : CoholdingCH1.MovingCutoffLaw :=
  CoholdingCH1.movingCutoffLaw

/-- 05.27.5; L453. P: any admitted instance at any physical state with
positive receiver activity. E: the simultaneous full incoming-row drift is
zero iff EVERY entry equals CH1.4. All prediction columns and both II
writers are included; positive beta*receiver and nonnegative presences make
the denominator positive and the row unique. Full D3 gain cancels because
it is strictly positive. U: none. This instantaneous writer balance alone
does not settle I, III, D4, native focus/actions or the received stream. -/
@[clause "05.27" 5]
theorem result_05_27_clause_5_L453 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (i : Fin N) (hi : 0 < mindActivity s i) :
    (∀ j, assembledDrift I.drift u q s (.inl (i,j)) = 0) ↔
      ∀ j, mindRelation s i j = CoholdingCH1.rowBalance I.β (mindActivity s i)
        (I.drive (u i) (q i) (mindValue s i))
        (fun k ↦ I.presence (mindTrace s k)) (mindActivity s) j :=
  CoholdingCH1.admitted_row_balance I hI u q s hs i hi

/-- 05.27.6; L453. P: fixed state/input/focus and the complete Equation
II bracket, with two ordered gains. E: larger gain increases positive writes,
makes negative writes more negative, and preserves a zero write. U: none.
The identity also covers every admitted positive pair of gains. It supplies
no ordering of full histories, moving cutoffs or subsequent native events. -/
@[clause "05.27" 6]
theorem result_05_27_clause_6_L453 {C T Λ : Type*} {n : ℕ} [Fintype C]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ) (i j : C)
    {low high : ℝ} (h : low < high) :
    (0 < CoholdingCH1.fullWriterBracket d u q s i j →
      low*CoholdingCH1.fullWriterBracket d u q s i j <
        high*CoholdingCH1.fullWriterBracket d u q s i j) ∧
    (CoholdingCH1.fullWriterBracket d u q s i j < 0 →
      high*CoholdingCH1.fullWriterBracket d u q s i j <
        low*CoholdingCH1.fullWriterBracket d u q s i j) ∧
    (CoholdingCH1.fullWriterBracket d u q s i j = 0 →
      low*CoholdingCH1.fullWriterBracket d u q s i j = 0 ∧
        high*CoholdingCH1.fullWriterBracket d u q s i j = 0) :=
  CoholdingCH1.signed_gain h

/-- 05.27.7; L453. P: physical fixed row coefficients, beta in(0,1),
positive receiver and two positive gains. E: each gain gives EXACTLY the
same unique full-row zero CH1.4. All competitors learn in the row condition;
none is frozen as an omitted predictor. U: none. An instantaneous balance
does not imply convergence or a simultaneous whole-mind settled state. -/
@[clause "05.27" 7]
theorem result_05_27_clause_7_L453 {C : Type*} [Fintype C]
    {β receiver input low high : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hr : 0 < receiver) (hl : 0 < low) (hh : 0 < high)
    (p x w : C → ℝ) (hp : ∀ j, 0 ≤ p j) (hx : ∀ j, 0 ≤ x j) :
    ((∀ j, low*writerFactor β (p j) receiver (input-∑ k, w k*x k) (w j) = 0) ↔
      ∀ j, w j = CoholdingCH1.rowBalance β receiver input p x j) ∧
    ((∀ j, high*writerFactor β (p j) receiver (input-∑ k, w k*x k) (w j) = 0) ↔
      ∀ j, w j = CoholdingCH1.rowBalance β receiver input p x j) :=
  ⟨CoholdingCH1.full_row_zero_iff hβ hβ1 hr hl p x w hp hx,
    CoholdingCH1.full_row_zero_iff hβ hβ1 hr hh p x w hp hx⟩

/-- 05.27.8; L453. P: any admitted instance, state and complete input/focus
arrays. E: its ACTUAL assembled relation drift is positive, negative or
zero exactly when its full II bracket is. Strict positivity of the full D3
gain follows from admission and the absolute residual array; it is not
supplied separately. U: none. Values, their separate rates and D4 remain
inside the actual residual; surprise alone determines no write direction. -/
@[clause "05.27" 8]
theorem result_05_27_clause_8_L453 {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    (0 < assembledDrift I.drift u q s (.inl (i,j)) ↔
      0 < CoholdingCH1.fullWriterBracket I.drift u q s i j) ∧
    (assembledDrift I.drift u q s (.inl (i,j)) < 0 ↔
      CoholdingCH1.fullWriterBracket I.drift u q s i j < 0) ∧
    (assembledDrift I.drift u q s (.inl (i,j)) = 0 ↔
      CoholdingCH1.fullWriterBracket I.drift u q s i j = 0) :=
  CoholdingCH1.admitted_gain_sign I hI u q s i j

end
end MindFormal

namespace MindFormal
noncomputable section

/-- 05.27.16; ORDER L458. P: any admitted one-element, one-horizon instance,
physical nonnegative start, binary held attention, positive receiver activity
and sender presence, and the literal CH1 held-writer comparison: fixed
activities, presences and receiver drive, constant primary delivery, full II
and III on the interval, and an initially zero entire incoming row. Identity
response and CH1's saturating gain apply. The full single/joint pools remain
in their positive branches with a positive constant cutoff below the limit.
E: derive the actual TD residual, changing gain, every row entry and CH1.7's
explicit quadratic/logarithmic first equality; full-pool cost, equality and
strict help are exactly before, at and after that time within the held
interval. Damping, limit and TD-rate positivity follow from admission.
U: none for this conditional comparison clock; no native history is asserted. -/
@[clause "05.27" 16]
theorem result_05_27_clause_16_L458 : CoholdingCH1.MovingGainClockLaw :=
  CoholdingCH1.moving_gain_clock_law

/-- 05.27.17; ORDER L458. P: any admitted instance with the literal CH1
held-writer comparison, physical nonnegative start, binary held attention,
positive receiver activity and sender presence, positive constant gain, and
full positive single/joint pools with constant cutoff strictly between zero
and the link limit. The entire initially zero incoming row obeys II; III and
each value element's own learning and horizon rates remain in the contract.
E: derive every incoming row entry and CH1.8's logarithmic first equality;
full-pool cost, equality and strict help hold exactly before, at and after
that time within the held interval. The required damping and limit
positivity are consequences of admission and the physical hypotheses.
U: none for this conditional comparison clock; no native history is asserted. -/
@[clause "05.27" 17]
theorem result_05_27_clause_17_L458 : CoholdingCH1.ConstantGainClockLaw :=
  CoholdingCH1.constant_gain_clock_law

end
end MindFormal

namespace MindFormal
noncomputable section

/-- 05.27.1; ORDER L463. P: any completed independent Brownian ground on
the eighteen CH1 scalar innovation sources and any failure allowance in(0,1).
The exact section-5 constructor fixes epsilon=10^-100, eta=(1,2), both
deliveries, bounded value-sensitive drive, epsilon^2 residue and full gain.
E: construct a strictly positive constant amplitude and measurable common
event of mass at least1-zeta for both original StateExperiment histories.
On it all FamilyFacts hold: zero incoming item rows, native IV/V at zero,
strict-past action-returned input and refractory silence, coholding, initial
and early cost, a later indispensable cross-link, sustained target help,
activity recovery, distinct moving values and actually changing gain.
U: none for this admitted existence family. No unrestricted crossing clock,
general history ordering, perpetual holding or recall claim is made. -/
@[clause "05.27" 1]
theorem result_05_27_clause_1_L463 {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω CoholdingCH1.Sources) (hG : CompletedEquationGround G) :
    CoholdingCH1.ActiveFamilyCertificate ζ hζ hζ1 G hG :=
  CoholdingCH1.active_family hζ hζ1 G hG

/-- 05.27.18; ORDER L463. P: the completed eighteen-source Brownian ground
and failure allowance0<zeta<1. E: the same complete native section-5 family,
with both item incoming rows and all values initially zero, actual positive
receiver targets and strict initial target cost before the action's return,
then early target and activity cost at epsilon. The constructed probability
event, unequal rates1,2, both full writers, moving values/gain, native focus
and returned sensory increment are retained in the whole FamilyFacts
certificate. U: none for this finite existence claim; no successful event,
trajectory, native guard or error estimate is supplied as a premise. -/
@[clause "05.27" 18]
theorem result_05_27_clause_18_L463 {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω CoholdingCH1.Sources) (hG : CompletedEquationGround G) :
    CoholdingCH1.ActiveFamilyCertificate ζ hζ hζ1 G hG :=
  CoholdingCH1.active_family hζ hζ1 G hG

/-- 05.27.19; ORDER L463. P: the same completed ground and0<zeta<1.
E: in the identical full native two-value family, at15epsilon the complete
current cutoff is positive and strictly below the learned cross-link;
their leading coefficients are103/4000 and3/40 with explicit paid errors.
The actual joint target exceeds the actual single target, while deleting
only that link's current input from the actual assembled joint input array
makes its target strictly smaller than the unchanged single target. Every
other drive, state coordinate and pool input is kept in that deletion test.
The whole FamilyFacts event is constructed with mass at least1-zeta.
U: none for this finite indispensable-link existence claim. -/
@[clause "05.27" 19]
theorem result_05_27_clause_19_L463 {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω CoholdingCH1.Sources) (hG : CompletedEquationGround G) :
    CoholdingCH1.ActiveFamilyCertificate ζ hζ hζ1 G hG :=
  CoholdingCH1.active_family hζ hζ1 G hG

/-- 05.27.20; ORDER L463. P: the same completed ground and0<zeta<1.
E: the full FamilyFacts event has strict activity cost at epsilon, strict
actual target help throughout[15epsilon,40epsilon], and strict activity help
at40epsilon after paying both original noise errors and the full equation
remainder. Its final activity difference is198epsilon^2/505 within
2*10^30*epsilon^3. Both held activities, moving distinct values/gain and
native action/focus remain in the same constructed event of mass at
least1-zeta. U: none for this finite recovery existence claim. Awareness
and recall improvements are not conclusions. -/
@[clause "05.27" 20]
theorem result_05_27_clause_20_L463 {Ω : Type*} [MeasurableSpace Ω]
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω CoholdingCH1.Sources) (hG : CompletedEquationGround G) :
    CoholdingCH1.ActiveFamilyCertificate ζ hζ hζ1 G hG :=
  CoholdingCH1.active_family hζ hζ1 G hG

end
end MindFormal

namespace MindFormal
noncomputable section
/-- 05.29.3, L468. P: arbitrary complete admitted own-noise finite runs,
all original coordinates, and arbitrary original/replacement/cue indices.
The actual loss and forcing are merely locally integrable, as derived from
the original equations; no C1 loss, global loading cap, expected original
energy, independent state coordinates or desired integral is supplied.
E: DetailIdentity derives both complete II writers (F2.1), the full signed
forcing including every other column, and the nonnegative native exposure
clock (F2.2). It constructs the forward-factor stochastic integral from
the original common-filtration L2 integrals, proves adaptation and continuous
paths, and removes the joint state/energy/factor/variation stops uniformly
over every time in the finite run on one probability-one event. This gives
the complete F2.3 identity and its pathwise 2b original-innovation noise bill.
Both possibly correlated relation innovations, changing gain, values,
focus, traces and acts remain present. Exchanging the two detail indices
also gives the reversed contrast; the asymmetry is only algebraic.
U: none for this conditional identity. The general K2 comparison with the
published Levy integral/version/cross-QV remains unfinished and is not
required as a premise here. Boundary: the coefficients are those of the
unknown complete run; this is not their closed-form solution. The endpoint
retention is not taken outside an expectation. Repetition can preserve,
replace or leave a detail nearly unchanged according to the actual signed
forcing and exposures. Event-only input does not ensure small internal
detail exposure, and equal source decay does not ensure equal reported
consistency. This clause supplies no compatible acquired lab histories,
native open-report equality, or retained-value/confidence conclusion. -/
@[clause "05.29" 3]
theorem result_05_29_clause_3_L468 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    Retelling.DetailIdentity Ω N n T Λ J := Retelling.detailIdentity Ω N n T Λ J
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 05.27.22; ORDER L467. P: two admitted StateExperiments on the same
probability measure, any finite horizon within both runs, physical reference
starts and CH1 section6's FullComparison conditions. These are a measurable
stream/event event with its failure allowance, initial error d0, local full
drift Lipschitz L, the integral delta of the EXACT input/focus discrepancy
at the reference state, every scalar row's loading/positive allowance, and
strict artificial clearance. E: construct the complete zero-driver reference
from each original world's own native IV/V solver and action-conditioned
input; all II/III/D4 writers and value rates remain. Construct one measurable
event with probability at least1-min(1,failure+both two-sided row sums), on
which both original own-noise paths have uniform full-state error at most
2(d0+max allowance+delta)exp(2LH), strict artificial containment and all
original primitive allowances. The stream failure is charged once; arbitrary
correlations and zero trace rows are allowed. U: none for this conditional
general bound. Input/focus discrepancy is not inferred zero from state
closeness, and the exact reference is not identified with the mean. -/
@[clause "05.27" 22]
theorem result_05_27_clause_22_L467
    {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : CoholdingCH1.Transfer.FullComparison E H) :
    CoholdingCH1.Transfer.DistanceCertificate B :=
  CoholdingCH1.Transfer.distance_certificate B

/-- 05.27.23; ORDER L467. P: the full admitted/native FullComparison and
a ReadControl on any specified read set: local complete-target state modulus
L_T and the SUM of both instantaneous input/focus target discrepancies.
E: construct the same-price measurable own-noise event, prove the uniform
gap error2L_T*epsilon_s+epsilon_mode at those reads and both strict help/cost
margin implications. Prove the clipped random-reference probability sandwich.
For every ReLU LinkControl with the common floor/gate, positive-sender/rest
box, verified cutoff modulus and its separately paid mode discrepancy, strict
reference target/cutoff/link margins imply the actual positive cutoff and
excess link and that deleting ONLY that link's complete raw/current input
restores cost. Every other pool input and every writer remains present.
U: none for these source-qualified general sign and isolated-link transfers.
No sign is certified inside the error band and integrated input error alone
is not substituted for an instantaneous target error. -/
@[clause "05.27" 23]
theorem result_05_27_clause_23_L467
    {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : CoholdingCH1.Transfer.FullComparison E H} {i : Fin N}
    (C : CoholdingCH1.Transfer.ReadControl B i) :
    CoholdingCH1.Transfer.SignCertificate C :=
  CoholdingCH1.Transfer.sign_certificate C

/-- 05.27.24; ORDER L467. P: the complete FullComparison and ReadControl
uniformly on[0,H], with the reference initially below the negative gap-error
band. E: construct the same-price measurable event with actual starting cost
and CH1.13's lower/actual/upper first-STRICT-help infimum inequalities, using
infinity for the empty set and requiring no monotonicity. Every verified
local Transversal (positive derivative across the two shifted levels, no
earlier lower-band approach, and room to exceed the upper level before the
deadline) additionally gives the epsilon_G/b bound on both sides of the
reference zero, derived by the mean value theorem. U: none for this general
conditional bracket; no physical closed-form clock or certain crossing is
asserted without the stated margins. -/
@[clause "05.27" 24]
theorem result_05_27_clause_24_L467
    {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : CoholdingCH1.Transfer.FullComparison E H} {i : Fin N}
    (C : CoholdingCH1.Transfer.ReadControl B i) (uniform : ∀ t, t ∈ C.reads)
    (start_cost : ∀ ω ∈ B.stream,
      CoholdingCH1.Transfer.referenceGap B i ω 0 < -C.error) :
    CoholdingCH1.Transfer.CrossingCertificate C :=
  CoholdingCH1.Transfer.crossing_certificate C uniform start_cost

/-- 05.27.25; ORDER L467. P: any complete admitted/native FullComparison
and the same positive activity rate in its two conditions. E: construct the
same-price measurable own-noise event and the2epsilon_s activity-difference
error. At EVERY finite subinterval, an exact reference deficit-D with D>=0,
complete target difference at least d>2epsilon_s, and duration greater than
nu^-1 log((D+d)/(d-2epsilon_s)) imply strict actual activity help. The exact
integrated-target margin is also sufficient. These follow by subtracting the
full reference convolutions; its nonnegative target has no floor push and
the actual reflection is already paid by the state bound. Awareness requires
the separate above/below-threshold clearances included in the certificate.
U: none for the source-qualified activity transfer; no Equation V recall or
capacity conclusion is inferred. -/
@[clause "05.27" 25]
theorem result_05_27_clause_25_L467
    {E : Bool → StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : CoholdingCH1.Transfer.FullComparison E H)
    (same_rate : (E false).mind.drift.activity.ν = (E true).mind.drift.activity.ν)
    (i : Fin N) : CoholdingCH1.Transfer.ActivityCertificate B i :=
  CoholdingCH1.Transfer.activity_certificate B same_rate i

end
end MindFormal

namespace MindFormal
noncomputable section
/-- 05.28.2, L476. P: arbitrary complete admitted finite own-noise runs,
all value components and horizons, with the original common filtration and
possibly correlated original loading. The full vector-response law keeps
its arbitrary response. The sharper exposure formula has precisely the
source's componentwise identity-response restriction; presence derivatives,
loss regularity, joint stops and their removal are derived from admission.
E: ExposureIdentity retains the complete III drift and all other contents'
forecast, derives the squared-presence clock with its signed endpoint
correction, and constructs the adapted continuous forward-factor integral
from the original native L2 integrals. State, original row energy, factor
and factor variation use a common exhausting stop. One probability-one
event identifies the integral for all times of the finite run. F1.4 and
the later-phase balance display the actual exposure, full signed teaching
and original accumulated innovation; the realized endpoint noise bill is
b(1+J exp J) for total absolute loss at most J. No random endpoint factor
is taken outside an expectation. The stated zero-delivery comparison is
identified with the original path under its named constant-presence,
zero-other-forecast and zero-innovation holds. Its strict squared-dose
comparison at a fixed calendar endpoint shows why elapsed time alone is
not a retention law. These holds apply only to that displayed comparison.
U: none for the conditional exposure-clock assertion. The complete source
Claim and Boundary remain: all spontaneous returns, retellings and ratings
contribute to presence, full other-content teaching and C2 value noise can
remove retention, and co-present details retain the vector co-allocation
law. An accessed event, responsive drive, its full pool and competitors,
fixed scale and native IV/V margins are still needed for confidence.
Stored value alone supplies no access. This theorem does not assert an
acquired 32-week laboratory history, deterministic permanent preservation,
stationary-distribution existence, or the separate full acquisition,
retained-value and confidence margins of 05.28.1/.5/.6. No stronger loading,
moment, coordinate-independence, nonnegative-loss or C1-loss premise is
introduced. General published-Levy version/cross-QV identification remains
unfinished; the original native construction needed here is proved. -/
@[clause "05.28" 2]
theorem result_05_28_clause_2_L476 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    ValueRetention.ExposureIdentity Ω N n T Λ J :=
  ValueRetention.exposureIdentity Ω N n T Λ J
open Set MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 05.27.9; ORDER L475. P: any completed eighteen-source Brownian ground
and any strictly positive constant innovation amplitude. E: construct two
opposed complete native paired preparations. In each pair the physical
state is identical before/after increasing ONLY the reward delivery element;
the cost element is fixed, all targets are positive, the helper link is
positive and both items are held. One increase changes current help to cost;
the other changes current cost to help. These are actual original-run reads
on a constructed measurable mass-one event, with native IV/V at zero,
refractory silence and strict-past action-returned input derived. Full II,
both separate III rates, nonlinear full gain, value-sensitive drive, residue,
all other rows and all scalar innovations remain admitted and evolving.
U: none for CH1 section2's local nonordering of the COMPLETE crossing test.
No comparison of entire policies or unconditional first-passage ordering is
inferred from these pointwise dependencies. -/
@[clause "05.27" 9]
theorem result_05_27_clause_9_L475 (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω CoholdingCH1.Sources) (hG : CompletedEquationGround G) :
    CoholdingCH1.Order.DeliveryCertificate true e he G hG :=
  CoholdingCH1.Order.delivery_certificate true e he G hG

/-- 05.27.10; ORDER L475. P: the same completed original-source ground
and any positive innovation amplitude. E: the complete native paired
counterexamples with ONLY the cost delivery element increased and reward
fixed. At identical prepared physical states within each comparison, one
increase changes current cost to help, and the opposed context changes
current help to cost. All full-state writers, two unequal value rates,
positive helper/coholding and positive receiver-target branches remain.
The common measurable mass-one event and native focus, act, return and
original-run target identification are derived, never supplied. U: none
for the source's local complete-crossing nonordering; no scalar signed
net-reward replacement or comparison of entire policies is asserted. -/
@[clause "05.27" 10]
theorem result_05_27_clause_10_L475 (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω CoholdingCH1.Sources) (hG : CompletedEquationGround G) :
    CoholdingCH1.Order.DeliveryCertificate false e he G hG :=
  CoholdingCH1.Order.delivery_certificate false e he G hG

/-- 05.27.12; ORDER L475. P: a completed original eighteen-source ground
and any positive constant innovation amplitude. E: construct two complete
native paired preparations. In each opposed joint pair, ONLY the shared
associate's activity increases from1/100 to1/50; every relation, trace,
separate value, held item, native initial focus and external input matches.
In one context its extra load changes current help to cost; in the other
its feedback changes current cost to help. The helper link stays positive,
receiver targets are positive, and both items remain initially coheld.
Construct the measurable mass-one original-run event and derive both native
initial selections, half-open focus and strict-past returned action input.
Full I--III/D4 and all nonzero innovation rows remain. U: none for this
local complete-crossing nonordering. This is not a disabled-writer model,
a prescribed native focus, an entire-policy ordering or a recall claim. -/
@[clause "05.27" 12]
theorem result_05_27_clause_12_L475 (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω CoholdingCH1.Sources) (hG : CompletedEquationGround G) :
    CoholdingCH1.Order.AssociateCertificate e he G hG :=
  CoholdingCH1.Order.associate_certificate e he G hG

end
end MindFormal

namespace MindFormal
noncomputable section
/-- 05.28 clause 5, entire source Claim/Boundary; ORDER L478 continuing L452.
P: every admitted complete finite own-noise run, all value components and
horizons, the full moving state and every other content's forecast. The
sharper exposure and margin statements use precisely the source's
componentwise identity response. Training starts at zero and is certified
by presence, its actual D4 derivative, received delivery plus the complete
other forecast, and original accumulated innovation bounds. No learned
value, activity advantage, confidence or native answer is supplied.
E: F1.3--4 retains the signed squared-presence clock, its endpoint
correction, and the genuinely constructed adapted continuous integral of
the original innovation. Its exhausting joint state/row-energy/factor/
variation stops and uniform all-time removal are proved from admission.
F1.5 proves the exact lower acquisition formula using only the stated
lower delivery; the optional upper forcing gives the growing-kernel upper
bound. Two actual training histories yield their learned difference.
F1.6 proves the exact retained-value bound with G=eta(Q/tau+p^2/2), the
absolute signed teaching bill and b(1+J exp J). A joined native caller
derives the retention start from acquisition on the same run; every
internal return, retelling and rating counts toward the later bills.
F1.7 is identified with the actual path under its named constant presence,
constant primary delivery, zero other forecast and zero phase-innovation
holds. The explicit solution, higher-delivery comparison, deviation decay
and limit tau K/p concern that held comparison. The zero-delivery strict
squared-presence comparison is also retained. F1.8 proves the necessary
componentwise stationary value balance under the source's integrable
state/drift and finite-interval L2 innovation hypotheses. The original
noise's zero mean is derived from its native L2 integral, not assumed;
the stationary balance even retains the arbitrary vector response.
U: none mathematically for this conditional F1.3--8 clause. The full
source Claim/Boundary still requires access, responsive drive, the full
pool and strongest competitors, a fixed scale and the separate strict
finite-noise/native-response certificate for a confidence conclusion.
Frequent unrewarded returns, noise, saturation, thresholds and changing
competitors can remove the advantage; co-valued details need separated
later histories. No laboratory history, permanent preservation, general
presence monotonicity, stationary-distribution existence or settling of
the whole mind is asserted. All coefficient/noise holds belong only to
the displayed held comparison. No independence, nonnegative-loss,
deterministic factor/loading or stronger uncut moment premise is added.
This supplies no separate full-clause credit for 05.28.1 or 05.28.6. -/
@[clause "05.28" 5]
theorem result_05_28_clause_5_L478 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    ValueRetention.MarginIdentity Ω N n T Λ J :=
  ValueRetention.marginIdentity Ω N n T Λ J
open Set MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 05.27.11; ORDER L480. P: any completed original eighteen-source
Brownian ground and any strictly positive constant innovation amplitude.
E: construct two opposed complete native paired preparations. Only IV's
attention threshold changes, from10 to1/20, at identical physical states and
external input. The initial native focus increases from none to receiver0;
one context changes current help to cost, the other current cost to help.
Derive native V at zero and strict-past action-returned input through1/2 in
both arms, and a common measurable mass-one original-run event with positive
receiver-target branches, positive helper link and both items initially held.
The complete I--III/D4 drift is identical across the attention intervention:
full nonlinear surprise gain, both writers, two separate value elements and
unequal rates, residue and all eighteen nonzero innovation rows remain.
No successful path, focus, guard, act, target sign or event is a premise.
U: none for section2's local nonordering of the COMPLETE crossing criterion.
Future IV in the initially unattended arm remains endogenous; no ordering of
entire policies, deterministic crossing clock or noise-outcome claim follows. -/
@[clause "05.27" 11]
theorem result_05_27_clause_11_L480 (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω CoholdingCH1.Sources) (hG : CompletedEquationGround G) :
    CoholdingCH1.Attention.Certificate e he G hG :=
  CoholdingCH1.Attention.certificate e he G hG

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 05.27.13; ORDER L483. P: any completed original eighteen-source
Brownian ground and any strictly positive constant innovation amplitude.
E: construct full admitted native preparations with a positive helper link20
and both items initially coheld. Only an additional nonprimary received load
changes from0 to5; the paired single baseline stays fixed. The entire joint
physical start, both separate TD residuals, nonlinear gain, receiver drive,
and complete incoming receiver-row writer coincide across the load change.
The complete positive cutoff moves from below20 to above20, changing actual
current target help to cost with positive receiver targets. Derive native
IV/V selection at zero, refractory focus and the exact action-returned input
through1/2, on a constructed common measurable original-run event of mass1.
On that event the low-load FIRST strict-help time is0; the high-load first
time is strictly positive or infinity. Continuity of the original full state
and strict right-phase cost derive a positive interval with no help after
the actual action step at0. Hence no first-time predictor based on even the
full identical instantaneous state/residual/gain/receiver-writer information
can cover these two preparations without the missing received pool load.
Both II writers, all relation/value/trace coordinates, separate value rates1
and2, full nonlinear value-sensitive drive and surprise gain, endogenous
native algorithms, and all eighteen nonzero innovation rows are retained.
No path, successful guard/event, first time or target sign is a premise.
U: none for section3's moving-complete-cutoff obstruction to a clock from
coholding and surprise alone. A fully specified input calendar is additional
information; no analytic-unsolvability claim is made. The distinct positive-
probability crossing/noncrossing outcome claim has its separate scope. -/
@[clause "05.27" 13]
theorem result_05_27_clause_13_L483 (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω CoholdingCH1.Sources) (hG : CompletedEquationGround G) :
    CoholdingCH1.Obstruction.ClockCertificate e he G hG :=
  CoholdingCH1.Obstruction.clock_certificate e he G hG

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 05.27.14; ORDER L485. P: any confidence loss0<zeta<1 and any completed
original36-source Brownian ground. The explicit independent additive subclass
uses18 separate sources in each continuation, an allowed choice of the source's
arbitrary cross-continuation correlations. E: construct one strictly positive
common innovation amplitude, two full admitted native continuations and two
disjoint measurable original-run events of strictly positive probability.
The crossing event has probability at least1-zeta; the noncrossing event has
the explicit positive finite-energy translated-tube lower bound. Each compares
joint versus single holding with exactly the same physical initial state and
actual received calendar across the two outcomes. Derive native IV/V at zero,
refractory silence, focus and strict-past action-returned input through40epsilon,
epsilon=10^-100. On the crossing full-state corridor the receiver-target gap
starts strictly negative and is strictly positive at15epsilon, so the first
strict-help time in this window is at most15epsilon. On the other full-state
corridor the gap stays strictly negative throughout0..40epsilon, so its window
first-help time is infinity. In particular that time has no almost-everywhere
constant value even with this entire received calendar and initial state fixed.
Construct the second control by holding incoming item rows at zero and all
activities at their initial values, cancelling the COMPLETE II drift through
relation primitives. The two separate values solve full III exactly with zero
value-control derivative; their unequal rates1 and2 remain. All inverse-loading
control derivatives have finite L2 energy. The exact full I--III/D4 forcing,
both writers, nonlinear value-sensitive drive and surprise gain, all physical
coordinates and all18 nonzero stochastic innovation rows per continuation are
retained in the original actual runs. Full-state stability and original
Brownian tube positivity transfer BOTH controls; no successful event, path,
guard, input-match or target sign is a premise. U: none for section3's two
positive-probability noise outcomes and absence of a deterministic crossing
clock. Infinity here means no strict help on the displayed finite window;
no permanent noncrossing, monotone gap or analytic-unsolvability claim. -/
@[clause "05.27" 14]
theorem result_05_27_clause_14_L485 {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω CoholdingCH1.Controls.PairSources) (hG : CompletedEquationGround G) :
    CoholdingCH1.Controls.Certificate ζ hζ hζ1 G hG :=
  CoholdingCH1.Controls.certificate hζ hζ1 G hG

end
end MindFormal

namespace MindFormal
noncomputable section
/-- 05.28 clause 1, entire source Claim/Boundary; ORDER L482 continuing L452.
P: every admitted complete finite own-noise run, the indicated received
presence/delivery histories, every content and value horizon, and the full
moving state. The sharper acquisition/retention calculation uses the
source's componentwise identity response. The event value starts at zero;
training and the entire subsequent interval, including transitions, returns,
retellings and rating, pay their complete III forecast and innovation bills.
E: computed positive acquisition feeds retained positive value on the SAME
original run. Its learned interval is propagated through the query phase
by the complete III drift. Coefficient tests substitute that interval into
D + residue + every signed incoming W x for every content and native mode.
The opposite bounds for every other pool member yield the exact F1.9
normalized target intervals. Actual reflected I yields clipped lower and
upper activity bounds, with both original noise endpoints and the 4b bill.
The strongest alternative is a maximum over a nonempty account set, and
may change identity. The recalled account is separate from the motor answer.
Fixed seven-category maps read its lead; persuadability is reversed before
the two-answer mean. Primitive IV/V tests on the computed enclosure check
awareness/qualification, every eligible rival, earlier crossings, and the
actual distinct refractory releases. They derive the original native records.
A common measurable event follows from all original scalar stopped brackets
and strict whole-state faces; both state and innovation stops are removed.
Computed bin cutoffs and the strict F1.10 noise budget give a positive-mass
event with positive acquired/retained value and higher observed confidence,
and a strictly higher expected native two-answer mean at each queried delay.
The bundle retains the accepted arbitrary-vector/proportional allocation,
exposure/noise boundary, and all F1.3--8 held-comparison qualifications.
U: none mathematically for this conditional mechanism. There is no completed
numerical student history or laboratory confidence/consistency fit. The
assigned follow-up may be part of preparation; Unit indexes its actual two
answers, so no participant is required to receive all three lab delays.
Access and a responsive encountered drive range are necessary; D(0,0,v)=0.
Full-pool changes, alternatives, saturation, category thresholds, unrewarded
returns and value noise can remove the advantage. Proportionally co-valued
details require separated later histories. No prescribed focus, assumed
acquired value/activity lead/high rating, independent innovations, suppressed
C2 row, stationary existence or unconditional permanence is introduced. -/
@[clause "05.28" 1]
theorem result_05_28_clause_1_L482 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    ValueRetention.RecollectionIdentity Ω N n T Λ J :=
  ValueRetention.recollectionIdentity Ω N n T Λ J

/-- 05.28 clause 6, entire source Claim/Boundary; ORDER L482 continuing L452.
P: the admitted finite original run with received zero-start training,
complete later exposure/delivery bills, the stated identity-response subclass
for the sharper value bounds, strict whole-state and original stopped-QV
bounds for every scalar coordinate, and primitive full-input/native-read
coefficient tests. Every signed link, content, value component, trace and
native mode remains. No final activity advantage, winner or high rating is
an input. The fixed measurement map is the source's brought competence;
its implementation by V is proved separately from its definition.
E: the original-noise event closes all physical faces and removes both
state/innovation stops. The computed learned-value interval enters each
complete transformed-input bound. Full opposite-pool normalization and
actual reflected I give F1.9, retaining reflection at zero and the 4b bill.
D4 and both full writers are included in the same whole-state closure.
Taking maxima over all alternatives yields the account-lead interval;
its strongest competitor may change. Fixed scored seven-category maps,
with reverse-scored persuadability, are applied to the two native answers.
The final cutoff tests use the COMPUTED interval categories, rather than
an observed high report. They determine both observed records on the same
measurable finite-bracket event, with no independence assumption. Original
record measurability and bounded finite coding derive mean integrability.
F1.10 gives |E QH-bH| <= 6 epsilon and E QH-E QL >=
(bH-bL)(1-epsilon)-6 epsilon; epsilon < gap/(6+gap) gives strict direction.
Both native clocks retain actual releases, awareness/qualification,
all eligible rivals, pre-crossing exclusion and strict score gaps. Primitive
reference/error bounds construct those tests. A one-sided transversal slope
gives the source radius 2 epsilon/s; earlier crossings still need exclusion.
All-mode/world coefficient tests include pulse-duration, changed-action-input
and next-phase errors. An uncertified tie or tangency receives no winner.
The direct positive-branch share increment is proved only for an actual
responsive transformed-input increase with other inputs fixed; cross-run
claims use the full pools. The access boundary D(0,0,v)=0 is retained.
U: none mathematically for this conditional confidence certificate. No
numerical certificate for actual students, match to consistency, all-delay
protocol for a single participant, empirical small-noise claim, general
stationary solution or unconditional effect of value/presence is asserted.
Frequent unrewarded returns, changing competitors, saturation, category
thresholds and innovations can remove the advantage. Co-valued details
remain subject to the separate later-history requirement. -/
@[clause "05.28" 6]
theorem result_05_28_clause_6_L482 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    ValueRetention.ConfidenceIdentity Ω N n T Λ J :=
  ValueRetention.confidenceIdentity Ω N n T Λ J

/-- 05.29.1, entire Claim and Boundary; ORDER L499, checked S1--S26.
P: any admitted complete finite physical run for the universal F2.1--3
identity, with all contents, both signed writers, the original own noise,
moving values/gain, native IV/V and strict-past returned inputs retained.
H: the universal identity has its literal admission and finite-run hypotheses.
For the compatible examples, on any completed 255-coordinate Brownian ground
and each 0 < failure < 1/10, the theorem constructs a strictly positive
amplitude, the admitted fifteen-content mind and full preparation, and a
measurable event of mass at least 1-failure. No corridor, successful clock,
answer, held value/gain or independent replacement innovation is supplied.
C: common-preparation original/replacement/no-detail continuations give
contrasts >20, <-18 and a change <E/1000, and the same open old-cue question
actually emits d/b/d. The family includes both subsequent native confidence
answers with their fixed forward/reverse scoring, all earlier and competing
outputs, both clocks, washout and causal returns through horizon 301.
The complete joint bounds suffice for little direct change; small cue
presence alone is neither necessary nor sufficient, and opposing writes can
cancel. The source-specific counterexamples are existential; every admitted
mind need not realize them. Prepared representational/report competence is
allowed. No from-zero acquisition, independently verified truth, empirical
scale, lab forgetting-rate equality or confirmation is inferred. -/
@[clause "05.29" 1]
theorem result_05_29_clause_1_L499 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    Retelling.DetailIdentity Ω N n T Λ J ∧
      ∀ (G : EquationGround Ω RetellingSeparation.Sources) (hG : CompletedEquationGround G)
        (failure : ℝ),0<failure → failure<1/10 →
          RetellingSeparation.PreservationWitness G hG failure :=
  ⟨Retelling.detailIdentity Ω N n T Λ J,
    fun G hG _ hf hf1 ↦ RetellingSeparation.preservation_witness G hG hf hf1⟩

/-- 05.29.2, entire Claim and Boundary; ORDER L499, checked S1--S26.
P: F2.5 on arbitrary complete admitted finite runs retains both original
source innovations, the actual receiver clock and every term of the signed
forcing. Equal source presence cancels forcing, and leaves the receiver's
loss and noise. Event retention has its separate III/presence history.
H: all universal F2.5 identities carry their literal finite-run hypotheses.
For every completed original Brownian ground and 0<failure<1/10, the
compatible finite family constructs positive amplitudes and its measurable
joint event; no decay, retained value, alternative answer or confidence
rating is assumed. Initial prepared source links are allowed, with all
other states/values/gain and the entire normalized pool continuing.
C: ordinary use gives receiver exposure >7 and a strictly positive source
contrast below .01, while event value stays within its original innovation
bill of 1 throughout 301. The matched no-detail-use continuation retains
its source contrast within E of 8. The same open source query emits b/d;
the expectations of the actual consistency scores differ by at least
1-2 failure. The two native forward/reverse confidence answers each score
7 on the event; their mean expectations are within 6 failure of 7 and
within 12 failure of one another. All native clocks, competitors, washouts
and returned inputs are derived. Source decay alone is not an answer or a
lab-rate theorem; equally old memories need not have equal receiver clocks.
This is a compatible prepared example, not a universal contraction or a
from-zero acquisition claim, and consistency is against the first report. -/
@[clause "05.29" 2]
theorem result_05_29_clause_2_L499 (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] :
    Retelling.SourceIdentity Ω N n T Λ J ∧
      ∀ (G : EquationGround Ω RetellingSeparation.Sources) (hG : CompletedEquationGround G)
        (failure : ℝ),0<failure → failure<1/10 →
          RetellingSeparation.SourceWitness G hG failure :=
  ⟨Retelling.sourceIdentity Ω N n T Λ J,
    fun G hG _ hf hf1 ↦ RetellingSeparation.source_witness G hG hf hf1⟩

/-- 05.29.5, entire Claim and Boundary; ORDER L499, checked S27--S32.
P: the same admitted fifteen-content mind, original innovations, full signed
II/III, moving gain/value, physical reflection, all native clocks and actual
causal returns through horizon 301. Fixed-state gain still multiplies its
existing signed writer bracket; that identity remains exact.
H: on any completed original Brownian ground and each 0<failure<1/10,
the construction chooses strictly positive amplitudes and one measurable
joint event of mass at least 1-failure. Exact permutation/uniqueness proves
all matched paths and native records from the primitive worlds and drivers.
No equality of independent real-valued observations, tolerance box, supplied
history/corridor or presumed successful response enters the witness.
C: the receiver pair has one common FULL 7/7 preparation, exactly equal
entire event-value/confidence-margin, event-input and gain paths, actual
native d/b question answers and both scored confidence answers. Yet its
named receiver clocks are >7 and <E, cue contrasts >19 and <-19, initial
before-gain signed forcings +5/2 and -5/2, and attenuated forcing integrals
>18 and <-18. The separate cue/source permutation has its explicitly
PERMUTED full preparation and the same event observations, but named source
presence integrals 0 and the full delay. It is not the common-start pair.
From the original 8/6 full preparation a second pair has strictly greater
gain at EVERY time through 301, the same initial positive writer 79/40 and
larger initial acceleration; nevertheless its final original link and
contrast have the opposite order and its native answer is b against d.
Both emit the two scored high-confidence answers, with full continuing
focus/value/margin and all rivals retained. Thus event observations do not
determine these exposures or forcing, and larger gain has no global
history order when the signed writer changes. This existential finite
counterfamily asserts no effect for every mind and no lab calibration,
stationary law or expectation factorization; finite expected loading energy
and Fubini assumptions remain required wherever such results are used.
The confirmed general adapted-factor clause .3 is retained unchanged. -/
@[clause "05.29" 5]
theorem result_05_29_clause_5_L499 (Ω : Type*) [MeasurableSpace Ω] :
    (∀ hi lo β p x e w : ℝ,
      hi*writerFactor β p x e w-lo*writerFactor β p x e w=
        (hi-lo)*writerFactor β p x e w) ∧
    ∀ (G : EquationGround Ω RetellingSeparation.Sources) (hG : CompletedEquationGround G)
      (failure : ℝ),0<failure → failure<1/10 →
        RetellingSeparation.SeparationWitness G hG failure :=
  ⟨Retelling.gain_change,
    fun G hG _ hf hf1 ↦ RetellingSeparation.separation_witness G hG hf hf1⟩
end
end MindFormal
