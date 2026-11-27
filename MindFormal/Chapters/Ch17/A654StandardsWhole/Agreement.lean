import MindFormal.Chapters.Ch17.A654StandardsWhole.Game

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision MenuGames
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J Q X O Atom Union : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Nonempty A] [Finite Q] [Fintype O] [Fintype Atom] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- SM2.4--6, on ONE continuing experiment, query family, complete
record instrument, fixed unit/bar and fixed game. P hypotheses are the
primitive coefficient/stream/clock and physical routing/calibration
holds, the independently declared semantics and game, and comparator
optimality. H: finite queries, finite original noise, the ordinary zero
activity floor and positive completion mass; no independence inside a
record or desired good event is input. The encounter reads the certified
native index through the same closed time window, so its decoded act is
derived from the actual first winner. C: the constructed
common full - state event yields D/P/U simultaneously, atom normalization,
each union's own calibrated read and native atom - sum error, separate
inconsistent queries, and the actual - law game prices.
Exact agreement is conditional on the additional exact holds printed
below. The game - specific modulus is constructed, not a universal rate. -/
@[clause "19.62" 4]
theorem result_19_62_4_L655
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (C : ∀ a, OrdinaryCertificateData (E := E) a H)
    (P : ∀ a, OrdinaryProfileData (C a))
    (player : Q → A) (time : Q → HorizonTime (H : ℝ))
    (port : ∀ q, Fin (N (player q))) {χ ε α : ℝ} (hχ : 0 < χ) (hε : 0 ≤ ε)
    (failure : familyBill E C < 1 / 2)
    (target : Q → ℝ) (entails inconsistent : Q → Prop)
    (bounded : ∀ q, target q ≤ 1) (certain : ∀ q, target q = 1 ↔ entails q)
    (qYes : Q) (yes : entails qYes) (nonempty : ∃ q, ¬ entails q)
    (inc_target : ∀ q, inconsistent q → target q = 1)
    (atom : Atom → Q) (atom_total : ∑ k, target (atom k) = 1)
    (union : Union → Q) (members : Union → Finset Atom)
    (union_target : ∀ s, target (union s) = ∑ k ∈ members s, target (atom k))
    (allowance : ∀ q, |(P (player q)).comparison (port q) (time q) / χ - target q| +
      (P (player q)).error (port q) (time q) / χ ≤ ε)
    (index : A → ℕ) (winner : ∀ a, Fin (N a)) (entry deadline : A → ℝ)
    (R : ∀ a, RaceMarginData (C a) (index a) (winner a) (entry a) (deadline a))
    (Lx Lv Ex Ev : A → ℝ)
    (score_price : ∀ a, (R a).es ≤ Lx a * Ex a + Lv a * Ev a)
    (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X)) (π : Measure X) [IsProbabilityMeasure π]
    (actualπ : π = μ.map p.enter) (entry_zero : p.entry = fun _ ↦ 0)
    (exit_H : p.exit = fun _ ↦ (H : WithTop ℝ≥0))
    (protocol_index : p.index = index) (round_covers : H ≤ (p.round : ℝ≥0))
    (entry_closed : p.entryBefore = true) (deadline_closed : p.deadlineClosed = true)
    (entry_nonnegative : ∀ a, 0 ≤ entry a) (deadline_horizon : ∀ a, deadline a ≤ H)
    {D : A → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]
    (decode : (i : A) → Fin (N i) → Option (D i)) (fallback : (i : A) → D i)
    (positive : 0 < (p.kernel E ∘ₘ π).real (p.completeRecords decode))
    (outcome : A → O → Q) (U : (i : A) → D i → O → ℝ)
    (u : A → ((i : A) → D i) → ℝ)
    (comparator route : (i : A) → OfferRecord A N n V Λ Unit → D i → ℝ)
    (εopt κ range : A → ℝ) (hεopt : ∀ i, 0 ≤ εopt i) (hκ : ∀ i, 0 ≤ κ i)
    (hrange : ∀ i, 0 ≤ range i)
    (calibration : ∀ i d, (p.completedLaw E π decode fallback positive).payoff u i d =
      ∑ o, target (outcome i o) * U i d o)
    (best : (i : A) → D i)
    (winner_meaning : ∀ i, decode i (winner i) = some (best i) ∧
      ∀ d, (p.completedLaw E π decode fallback positive).payoff u i d ≤
        (p.completedLaw E π decode fallback positive).payoff u i (best i))
    (bridge : ∀ i, ∀ r ∈ recordReads player (fun q ↦ (time q).val.toNNReal) port χ ε target,
      ∀ d, comparator i r d = (∑ o, recordActivity (player (outcome i o))
        (time (outcome i o)).val.toNNReal (port (outcome i o)) r / χ * U i d o) + route i r d)
    (route_bound : ∀ i, ∀ r ∈ recordReads player (fun q ↦ (time q).val.toNNReal) port χ ε target,
      ∀ a b, |route i r a - route i r b| ≤ κ i)
    (optimal : ∀ i, ∀ r ∈ recordReads player (fun q ↦ (time q).val.toNNReal) port χ ε target,
      ∀ d, comparator i r d - comparator i r (p.completeProfile decode fallback r i) ≤ εopt i)
    (payoff_range : ∀ i a b, (p.completedLaw E π decode fallback positive).payoff u i a -
      (p.completedLaw E π decode fallback positive).payoff u i b ≤ range i) :
    let δ := familyBill E C
    let records := recordReads player (fun q ↦ (time q).val.toNNReal) port χ ε target
    let S := p.completedLaw E π decode fallback positive
    let mass := (p.kernel E ∘ₘ π).real (p.completeRecords decode)
    let γ := fun i ↦ contrastPrice (U i) ε (κ i)
    let bill := fun i ↦ εopt i + γ i + range i * (δ/mass)
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - δ ≤ μ.real good ∧
      (∀ ω ∈ good, ∀ a, ω ∈ (C a).stream ∧
        Nonempty (NativeGeometry E a H ω) ∧ (H : WithTop ℝ≥0) < (C a).toCertificate.stop ω ∧
        ∀ t ≤ H, InCertificateBox (C a).X (C a).W (C a).v (C a).R (E.observed.path a t ω) ∧
          ∀ c, |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω| <
            (C a).allowance c) ∧
      (∀ ω ∈ good, ∀ q,
        |likelihood E.observed (player q) χ (time q).val.toNNReal ω (port q) - target q| ≤ ε) ∧
      (∀ q, 1 - δ ≤ μ.real {ω |
        |likelihood E.observed (player q) χ (time q).val.toNNReal ω (port q) - target q| ≤ ε}) ∧
      (∃ qNo, ¬ entails qNo ∧ 0 < 1 - target qNo ∧
        (∀ q, ¬ entails q → 1 - target qNo ≤ 1 - target q) ∧
        ((∀ q x, |x - target q| ≤ ε → (α/χ ≤ x ↔ entails q)) ↔
          target qNo + ε < α/χ ∧ α/χ ≤ 1 - ε) ∧
        ((target qNo + ε < α/χ ∧ α/χ ≤ 1 - ε) → ∀ q,
          (1/2 < μ.real {ω | α ≤ activity E.observed (player q)
            (time q).val.toNNReal ω (port q)}) ↔ entails q) ∧
        ((∃ θ : ℝ, target qNo + ε < θ ∧ θ ≤ 1 - ε) ↔ 2 * ε < 1 - target qNo)) ∧
      (∀ ω ∈ good, |(∑ k, likelihood E.observed (player (atom k)) χ
        (time (atom k)).val.toNNReal ω (port (atom k))) - 1| ≤ (Fintype.card Atom : ℝ) * ε) ∧
      (∀ ω ∈ good, ∀ s,
        |likelihood E.observed (player (union s)) χ (time (union s)).val.toNNReal
          ω (port (union s)) - ∑ k ∈ members s, target (atom k)| ≤ ε ∧
        |likelihood E.observed (player (union s)) χ (time (union s)).val.toNNReal
          ω (port (union s)) - ∑ k ∈ members s, likelihood E.observed (player (atom k)) χ
            (time (atom k)).val.toNNReal ω (port (atom k))| ≤
          (1 + (members s).card : ℝ) * ε) ∧
      (∀ q, inconsistent q → α/χ ≤ 1 - ε →
        1/2 < μ.real {ω | α ≤ activity E.observed (player q) (time q).val.toNNReal ω (port q)}) ∧
      (∀ ω ∈ good, ∀ a, FirstEligible (E := E) (a := a) (H := H)
        ω (index a) (winner a) (entry a) (deadline a)) ∧
      (∀ a, 1/2 < μ.real {ω | FirstEligible (E := E) (a := a) (H := H)
        ω (index a) (winner a) (entry a) (deadline a)}) ∧
      (∀ i, decode i (winner i) = some (best i) ∧ ∀ d, S.payoff u i d ≤ S.payoff u i (best i)) ∧
      (∀ ω ∈ good, ∀ a,
        (p.actRead (actualRecord E p ω)).2.1 a = some (winner a) ∧
        p.completeProfile decode fallback (actualRecord E p ω) a = best a) ∧
      (∀ ω ∈ good, ∀ a, ∀ t ∈ Icc (R a).L (R a).U, ∀ i,
        |E.observed.nativeScore H ω a false t i - (R a).score t i| ≤ Lx a * Ex a + Lv a * Ev a) ∧
      (p.kernel E ∘ₘ π = μ.map (actualRecord E p)) ∧
      (p.kernel E ∘ₘ π).real recordsᶜ ≤ δ ∧
      (∀ i, ∀ r ∈ records, ∀ a b,
        |(comparator i r a - comparator i r b) - (S.payoff u i a - S.payoff u i b)| ≤ γ i) ∧
      (p.completedMeasure E π decode).real recordsᶜ ≤ δ/mass ∧
      (∀ i, Finset.univ.sup' Finset.univ_nonempty (S.payoff u i)-
        mean (S.marginal i) (S.payoff u i) ≤ bill i) ∧
      MarkError.tv (rawProfile E p π decode fallback) S.joint ≤ 1 - mass ∧
      (∀ h, 0 < h → 0 < Law.regretModulus u h) ∧
      (∀ h, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty bill) <
        Law.regretModulus u h → ∃ Q : Law A D, Q.Nash u ∧
          MarkError.tv (rawProfile E p π decode fallback) Q.joint <
            (1 - mass) + MarkError.tv S.joint S.productJoint + h) ∧
      (∀ i, ∀ r ∈ records, ∀ best, (∀ d, d ≠ best → εopt i + γ i <
        S.payoff u i best - S.payoff u i d) → p.completeProfile decode fallback r i = best) ∧
      (mass = 1 → S.Product → (∀ i, bill i ≤ 0) → S.Nash u) := by
  dsimp only
  obtain ⟨good, hm, hp, hs, hread, hwin⟩ := shared_family E C P player time port hχ
    target allowance index winner entry deadline R
  have mark (ω) (hω : ω ∈ good) (a) :
      (p.actRead (actualRecord E p ω)).2.1 a = some (winner a) := by
    obtain ⟨t,ht,slot,_⟩ := hwin ω hω a
    apply recordAct_actual E p entry_zero exit_H round_covers entry_closed deadline_closed
      a ω ⟨(entry_nonnegative a).trans ht.1,ht.2.trans (deadline_horizon a)⟩ (winner a)
    simpa only [protocol_index] using slot
  have decoded (ω) (hω : ω ∈ good) (a) :
      p.completeProfile decode fallback (actualRecord E p ω) a = best a := by
    simp only [EncounterProtocol.completeProfile,EncounterProtocol.menuRead,
      mark ω hω a,Option.bind_some,(winner_meaning a).1,Option.getD_some]
  have hrecords : MeasurableSet (recordReads (n := n) (V := V) (Λ := Λ)
      player (fun q ↦ (time q).val.toNNReal) port χ ε target) :=
    recordReads_measurable _ _ _ _ _ _
  have hlaw : p.kernel E ∘ₘ π = μ.map (actualRecord E p) := by
    rw [actualπ]; exact actualRecord_law E p
  have hr (ω) (hω : ω ∈ good) : actualRecord E p ω ∈
      recordReads player (fun q ↦ (time q).val.toNNReal) port χ ε target := by
    intro q
    rw [recordActivity_actual E p (Real.toNNReal_le_iff_le_coe.mpr (time q).property.2)
      entry_zero exit_H]
    exact hread ω hω q
  have hf : (p.kernel E ∘ₘ π).real
      (recordReads player (fun q ↦ (time q).val.toNNReal) port χ ε target)ᶜ ≤ familyBill E C := by
    rw [hlaw, map_measureReal_apply (actualRecord_measurable E p) hrecords.compl]
    have hsub : (actualRecord E p) ⁻¹'
        (recordReads player (fun q ↦ (time q).val.toNNReal) port χ ε target)ᶜ ⊆ goodᶜ :=
      fun ω hω hw ↦ hω (hr ω hw)
    have hh := measureReal_mono (μ := μ) hsub
    have hc := probReal_add_probReal_compl (μ := μ) hm
    linarith
  obtain ⟨qNo, hno, hgap, hmin, hsharp, hmajor, hnonempty, _⟩ :=
    result_19_61_4_L641 (fun _ : Q ↦ E) player (fun q ↦ (time q).val.toNNReal)
      port hχ target entails bounded certain qYes yes nonempty hε failure
      (fun _ ↦ good) (fun _ ↦ hm) (fun _ ↦ hp) (fun q ω hω ↦ hread ω hω q)
  refine ⟨good, hm, hp, hs, hread, ?_,
    ⟨qNo, hno, hgap, hmin, hsharp, hmajor, hnonempty⟩, ?_, ?_, ?_, hwin, ?_,
      winner_meaning, (fun ω hω a ↦ ⟨mark ω hω a,decoded ω hω a⟩), ?_, hlaw, hf, ?_⟩
  · intro q
    exact hp.trans (measureReal_mono (fun ω hω ↦ hread ω hω q))
  · intro ω hω
    rw [← atom_total, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun k _ ↦ hread ω hω (atom k))).trans_eq (by simp))
  · intro ω hω s
    let value : Q → ℝ := fun q ↦
      likelihood E.observed (player q) χ (time q).val.toNNReal ω (port q)
    have hv : ∀ q, |value q - target q| ≤ ε := hread ω hω
    have hu : |value (union s) - ∑ k ∈ members s, target (atom k)| ≤ ε := by
      simpa only [union_target s] using hv (union s)
    have ha : |(∑ k ∈ members s, value (atom k)) -
        ∑ k ∈ members s, target (atom k)| ≤ ((members s).card : ℝ) * ε := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (fun k _ ↦ hv (atom k))).trans_eq (by simp))
    refine ⟨hu, ?_⟩
    change |value (union s) - ∑ k ∈ members s, value (atom k)| ≤
      (1 + (members s).card : ℝ) * ε
    have ht := abs_sub_le (value (union s)) (∑ k ∈ members s, target (atom k))
      (∑ k ∈ members s, value (atom k))
    rw [abs_sub_comm (∑ k ∈ members s, target (atom k))
      (∑ k ∈ members s, value (atom k))] at ht
    nlinarith
  · intro q hi hα
    have hsub : good ⊆ {ω | α ≤ activity E.observed (player q)
        (time q).val.toNNReal ω (port q)} := by
      intro ω hω
      have he := (abs_le.mp (hread ω hω q)).1
      rw [inc_target q hi] at he
      change - ε ≤ activity E.observed (player q) (time q).val.toNNReal ω (port q)/χ - 1 at he
      exact (div_le_div_iff_of_pos_right hχ).mp (by linarith)
    have hh := hp.trans (measureReal_mono hsub)
    linarith
  · intro a
    have hh := hp.trans (measureReal_mono (fun ω hω ↦ hwin ω hω a))
    exact lt_of_lt_of_le (show (1/2 : ℝ) < 1 - familyBill E C by linarith) hh
  · intro ω hω a t ht i
    have he := (R a).enclosure ω (hs ω hω a).1
      (fun t ht ↦ ((hs ω hω a).2.2.2 t ht).1)
    exact (he.2 t ht i).trans (score_price a)
  · exact game_on_records E p π decode fallback positive player
      (fun q ↦ (time q).val.toNNReal) port target hf outcome U u comparator route
      εopt κ range hεopt hκ hrange calibration bridge route_bound optimal payoff_range

end
end MindFormal.A654StandardsWhole
