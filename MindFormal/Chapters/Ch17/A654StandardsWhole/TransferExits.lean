import MindFormal.Chapters.Ch17.A654StandardsWhole.TransferData

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards A640Standards.NativeRows FiniteDecision MenuGames
open scoped NNReal ENNReal BigOperators

private theorem event_majority {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {good event : Set Ω} {δ : ℝ}
    (hp : 1 - δ ≤ μ.real good) (hs : δ < 1 / 2) (h : good ⊆ event) :
    1/2 < μ.real event := by
  have hh := hp.trans (measureReal_mono h)
  linarith

private theorem event_not_majority {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {good event : Set Ω} {δ : ℝ}
    (hm : MeasurableSet good) (hp : 1 - δ ≤ μ.real good) (hs : δ < 1 / 2)
    (h : ∀ ω ∈ good, ω ∉ event) : ¬ 1/2 < μ.real event := by
  have hb := measureReal_mono (μ := μ) (show event ⊆ goodᶜ from
    fun ω he hg ↦ h ω hg he)
  have hc := probReal_add_probReal_compl (μ := μ) hm
  linarith

variable {Ω A J Q X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {D : A → Type*} [∀ a, Fintype (D a)] [∀ a, Nonempty (D a)]
  [∀ a, MeasurableSpace (D a)] [∀ a, MeasurableSingletonClass (D a)]
  (T : TransferData (N := N) (n := n) (V := V) (Λ := Λ)
    (Q := Q) (X := X) (D := D) hB)

omit [Finite J] [∀ a, Nonempty (D a)] in
theorem normalized_profile_error {l : ℝ≥0} {ω : Ω} (q : Q)
    (he : |activity (T.E l).observed (T.player q) (T.time q).val.toNNReal ω (T.port q) -
        (T.P l (T.player q)).comparison (T.port q) (T.time q)| ≤
      (T.P l (T.player q)).error (T.port q) (T.time q)) :
    |likelihood (T.E l).observed (T.player q) T.chi (T.time q).val.toNNReal ω (T.port q) -
        (T.P l (T.player q)).comparison (T.port q) (T.time q)/T.chi| ≤
      (T.P l (T.player q)).error (T.port q) (T.time q)/T.chi := by
  change |activity (T.E l).observed (T.player q) (T.time q).val.toNNReal ω (T.port q)/
    T.chi-(T.P l (T.player q)).comparison (T.port q) (T.time q)/T.chi| ≤ _
  rw [← sub_div,abs_div,abs_of_pos T.chi_pos]
  exact div_le_div_of_nonneg_right he T.chi_pos.le

omit [∀ a, Nonempty (D a)] in
theorem transfer_inside (k : Fin 4) (l : ℝ≥0) (hl : 0 < l) (hL : l < T.lower k) :
    transferTests T l k := by
  obtain ⟨good,hm,hp,_,hread,hwin⟩ := transfer_event T l
  fin_cases k
  · change ∀ q, _ ↔ T.semantic q
    intro q
    have hd := T.d_inside l hl hL q
    by_cases hq : T.semantic q
    · simp only [hq,ite_true] at hd
      have hh := event_majority hp (T.bill_small l) (show good ⊆ {ω |
          T.bar ≤ activity (T.E l).observed (T.player q) (T.time q).val.toNNReal ω
            (T.port q)} from fun ω hω ↦ by
        have he := (abs_le.mp (hread ω hω q)).1
        dsimp only [mem_ofPred_eq]
        linarith)
      exact iff_of_true hh hq
    · simp only [hq,ite_false] at hd
      have hh := event_not_majority hm hp (T.bill_small l)
        (event := {ω | T.bar ≤ activity (T.E l).observed (T.player q)
          (T.time q).val.toNNReal ω (T.port q)}) (fun ω hω ↦ by
          have he := (abs_le.mp (hread ω hω q)).2
          dsimp only [mem_ofPred_eq]
          linarith)
      exact iff_of_false hh hq
  · change 1-T.failure ≤ μ.real _
    have hs : good ⊆ {ω | ∀ q, |likelihood (T.E l).observed (T.player q) T.chi
        (T.time q).val.toNNReal ω (T.port q)-T.target q| ≤ T.tolerance} := by
      intro ω hω q
      have he := normalized_profile_error T q (hread ω hω q)
      have ht := abs_sub_le (likelihood (T.E l).observed (T.player q) T.chi
        (T.time q).val.toNNReal ω (T.port q))
        ((T.P l (T.player q)).comparison (T.port q) (T.time q)/T.chi) (T.target q)
      linarith [T.p_inside l hl hL q]
    exact (by linarith [T.p_inside_failure l hl hL] :
      1-T.failure ≤ 1-familyBill (T.E l) (T.C l)).trans (hp.trans (measureReal_mono hs))
  · change ∀ a, 1/2 < μ.real _
    intro a
    apply event_majority hp (T.bill_small l)
    intro ω hω
    have hw := hwin ω hω a
    rw [T.u_inside l hl hL a] at hw
    exact hw
  · change _ ∧ (transferLaw T l).Nash T.payoff
    refine ⟨T.complete_inside l hl hL,T.product_hold l hl hL,?_⟩
    intro a
    apply (bestReply_iff _ _).mpr
    intro d
    have hmlo : mean ((transferLaw T l).marginal a) (T.payoffLo l a) ≤
        mean ((transferLaw T l).marginal a) ((transferLaw T l).payoff T.payoff a) :=
      Finset.sum_le_sum (fun c _ ↦ mul_le_mul_of_nonneg_left
        (T.payoff_hold l a c).1 (((transferLaw T l).marginal_probability a).1 c))
    exact (T.payoff_hold l a d).2.trans ((T.n_inside l hl hL a d).trans hmlo)

omit [∀ a, Nonempty (D a)] in
theorem transfer_outside (k : Fin 4) : ¬ transferTests T (T.upper k) k := by
  fin_cases k
  · obtain ⟨good,hm,hp,_,hread,_⟩ := transfer_event T (T.upper 0)
    obtain ⟨q,hd⟩ := T.d_outside
    change ¬ (∀ q, _ ↔ T.semantic q)
    intro h
    by_cases hq : T.semantic q
    · simp only [hq,ite_true] at hd
      have hh := event_not_majority hm hp (T.bill_small (T.upper 0))
        (event := {ω | T.bar ≤ activity (T.E (T.upper 0)).observed (T.player q)
          (T.time q).val.toNNReal ω (T.port q)}) (fun ω hω ↦ by
          have he := (abs_le.mp (hread ω hω q)).2
          dsimp only [mem_ofPred_eq]
          linarith)
      exact hh ((h q).mpr hq)
    · simp only [hq,ite_false] at hd
      have hh := event_majority hp (T.bill_small (T.upper 0))
        (show good ⊆ {ω | T.bar ≤ activity (T.E (T.upper 0)).observed (T.player q)
          (T.time q).val.toNNReal ω (T.port q)} from fun ω hω ↦ by
          have he := (abs_le.mp (hread ω hω q)).1
          dsimp only [mem_ofPred_eq]
          linarith)
      exact hq ((h q).mp hh)
  · obtain ⟨good,hm,hp,_,hread,_⟩ := transfer_event T (T.upper 1)
    obtain ⟨q,hd⟩ := T.p_outside
    have hs : {ω | ∀ q, |likelihood (T.E (T.upper 1)).observed (T.player q) T.chi
        (T.time q).val.toNNReal ω (T.port q)-T.target q| ≤ T.tolerance} ⊆ goodᶜ := by
      intro ω hω hg
      have he := normalized_profile_error T q (hread ω hg q)
      have ht := abs_sub_le
        ((T.P (T.upper 1) (T.player q)).comparison (T.port q) (T.time q)/T.chi)
        (likelihood (T.E (T.upper 1)).observed (T.player q) T.chi
          (T.time q).val.toNNReal ω (T.port q)) (T.target q)
      rw [abs_sub_comm _ (likelihood _ _ _ _ _ _)] at ht
      linarith [hω q]
    have hb := measureReal_mono (μ := μ) hs
    have hc := probReal_add_probReal_compl (μ := μ) hm
    intro h
    change 1-T.failure ≤ μ.real {ω | ∀ q,
      |likelihood (T.E (T.upper 1)).observed (T.player q) T.chi
        (T.time q).val.toNNReal ω (T.port q)-T.target q| ≤ T.tolerance} at h
    linarith [T.p_outside_failure]
  · obtain ⟨good,hm,hp,_,_,hwin⟩ := transfer_event T (T.upper 2)
    obtain ⟨a,ha⟩ := T.u_outside
    change ¬ (∀ a, 1/2 < μ.real _)
    intro h
    have hh := event_not_majority hm hp (T.bill_small (T.upper 2))
      (event := {ω | FirstEligible (E := T.E (T.upper 2)) (a := a) (H := T.H) ω
        (T.index a) (T.intended a) (T.entry a) (T.deadline a)}) (fun ω hω hi ↦
          firstEligible_disjoint ha ω ⟨hwin ω hω a,hi⟩)
    exact hh (h a)
  · obtain ⟨a,d,hd⟩ := T.n_outside
    intro h
    change _ ∧ (transferLaw T (T.upper 3)).Nash T.payoff at h
    have hpure := ((bestReply_iff _ _).mp (h.2.2 a)) d
    have hmhi : mean ((transferLaw T (T.upper 3)).marginal a)
        ((transferLaw T (T.upper 3)).payoff T.payoff a) ≤
        mean ((transferLaw T (T.upper 3)).marginal a) (T.payoffHi (T.upper 3) a) :=
      Finset.sum_le_sum (fun c _ ↦ mul_le_mul_of_nonneg_left
        (T.payoff_hold (T.upper 3) a c).2
        (((transferLaw T (T.upper 3)).marginal_probability a).1 c))
    have hlo := (T.payoff_hold (T.upper 3) a d).1
    dsimp only [transferLaw] at hpure hmhi
    linarith

omit [∀ a, Nonempty (D a)] in
theorem transfer_brackets :
    (∀ k, (T.lower k : ℝ≥0∞) ≤ FirstExit.outward (fun l ↦ transferTests T l k) ∧
      FirstExit.outward (fun l ↦ transferTests T l k) ≤ T.upper k) ∧
    (∀ i j, T.upper i < T.lower j →
      FirstExit.outward (fun l ↦ transferTests T l i) <
        FirstExit.outward (fun l ↦ transferTests T l j)) ∧
    FirstExit.outward (fun l ↦ ∀ k, transferTests T l k) =
      ⨅ k, FirstExit.outward (fun l ↦ transferTests T l k) := by
  have hb (k : Fin 4) := FirstExit.bracket (fun l ↦ transferTests T l k)
    (T.lower k) (T.upper k) (transfer_inside T k) (T.upper_pos k) (transfer_outside T k)
  exact ⟨hb,fun i j h ↦ result_disjoint_brackets_19_63_7_L641 _ _
    (hb i).2 (hb j).1 h,FirstExit.all_eq_inf (fun k l ↦ transferTests T l k)⟩

end
end MindFormal.A654StandardsWhole
