import MindTag
import MindFormal.Tools.A640Standards.SemanticBattery
import MindFormal.Chapters.Ch17.A640Standards.NativeEvents

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

/-- SM1's counterexample gap is attained and strictly positive, with
unequal positive semantic weights and arbitrary consistent evidence sets.
The minimum is constructed internally; no semantic answer is learned or
assumed to be a native activity. -/
theorem positive_weight_gap {Q W : Type*} [Finite Q] [Fintype W]
    (weight : Q → W → ℝ) (positive : ∀ q w, 0 < weight q w)
    (evidence conclusion : Q → W → Prop)
    [∀ q, DecidablePred (evidence q)] [∀ q, DecidablePred (conclusion q)]
    (mass : ∀ q, 0 < ∑ w, if evidence q w then weight q w else 0)
    (nonempty : ∃ q, ¬ ∀ w, evidence q w → conclusion q w) :
    let p := fun q ↦ (∑ w, if evidence q w ∧ conclusion q w then weight q w else 0) /
      (∑ w, if evidence q w then weight q w else 0)
    (∀ q, p q=1 ↔ ∀ w, evidence q w → conclusion q w) ∧
    ∃ qNo, (¬ ∀ w, evidence qNo w → conclusion qNo w) ∧ 0 < 1-p qNo ∧
      ∀ q, (¬ ∀ w, evidence q w → conclusion q w) → 1-p qNo ≤ 1-p q := by
  dsimp only
  have hc := fun q ↦ positive_evidence_certain_iff (weight q) (positive q)
    (evidence q) (conclusion q) (mass q)
  exact ⟨hc,finite_counterexample_gap _ _
    (fun q ↦ (finite_conditional_bounds (weight q) (fun w ↦ (positive q w).le)
      (evidence q) (conclusion q) (mass q)).2) hc nonempty⟩

section Native
variable {Ω A J Q : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite Q]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (experiments : Q → CompleteExperiment
    (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (player : Q → A) (time : Q → ℝ≥0) (port : ∀ q, Fin (N (player q)))
  {χ : ℝ}

omit [Finite Q] in
theorem calibrated_native_awareness (hχ : 0 < χ) (p : Q → ℝ)
    (calibrated : ∀ q, ∀ᵐ ω ∂μ,
      likelihood (experiments q).observed (player q) χ (time q) ω (port q) = p q)
    (α : ℝ) (q : Q) :
    (1/2 < μ.real {ω | α ≤ activity (experiments q).observed (player q) (time q) ω (port q)}) ↔
      α/χ ≤ p q := by
  have he : {ω | α ≤ activity (experiments q).observed (player q) (time q) ω (port q)} =ᵐ[μ]
      {ω : Ω | α/χ ≤ p q} := by
    filter_upwards [calibrated q] with ω hω
    apply propext
    rw [← hω]
    exact (div_le_div_iff_of_pos_right hχ).symm
  rw [measureReal_def,measure_congr he]
  by_cases hp : α/χ ≤ p q <;> norm_num [hp]

/-- SM1.2 for the actual same-port same-time complete-history reads.
The largest nonconclusion and its positive gap are constructed from the
finite semantic battery. Awareness equality is included and majority
equality is excluded. The printed exact trialwise calibration is used;
mean calibration is not substituted for it. -/
@[clause "19.61" 3]
theorem result_19_61_3_L641 (hχ : 0 < χ) (p : Q → ℝ) (entails : Q → Prop)
    (bounded : ∀ q, p q ≤ 1) (certain : ∀ q, p q = 1 ↔ entails q)
    (qYes : Q) (yes : entails qYes) (nonempty : ∃ q, ¬ entails q)
    (calibrated : ∀ q, ∀ᵐ ω ∂μ,
      likelihood (experiments q).observed (player q) χ (time q) ω (port q) = p q)
    (α : ℝ) :
    ∃ qNo, ¬ entails qNo ∧ 0 < 1-p qNo ∧
      (∀ q, ¬ entails q → 1-p qNo ≤ 1-p q) ∧
      ((∀ q,
        ((1/2 < μ.real {ω | α ≤ activity (experiments q).observed (player q)
            (time q) ω (port q)}) ↔ entails q)) ↔
        p qNo < α/χ ∧ α/χ ≤ 1) := by
  obtain ⟨qNo,hno,hgap,hmin⟩ := finite_counterexample_gap p entails bounded certain nonempty
  refine ⟨qNo,hno,hgap,hmin,?_⟩
  have hl : ∀ q, ¬ entails q → p q ≤ p qNo := by
    intro q hq
    linarith [hmin q hq]
  exact (forall_congr' fun q ↦ iff_congr
    (calibrated_native_awareness experiments player time port hχ p calibrated α q) Iff.rfl).trans
      (threshold_interval p entails (fun q hq ↦ (certain q).mpr hq) qYes qNo yes hno hl (α/χ))

/-- The positive-evidence semantic model and the *same* complete native
event ports are connected here. The fixed bar is neither refitted nor
deduced from a mean read. Unequal positive semantic weights are allowed. -/
@[clause "19.61" 2]
theorem result_19_61_2_L641 {W : Type*} [Fintype W]
    (weight : Q → W → ℝ) (nonnegative : ∀ q w, 0 ≤ weight q w)
    (evidence conclusion : Q → W → Prop)
    [∀ q, DecidablePred (evidence q)] [∀ q, DecidablePred (conclusion q)]
    (mass : ∀ q, 0 < ∑ w, if evidence q w then weight q w else 0)
    (counter : ∀ q, (¬ ∀ w, evidence q w → conclusion q w) →
      0 < ∑ w, if evidence q w ∧ ¬ conclusion q w then weight q w else 0)
    (qYes : Q) (yes : ∀ w, evidence qYes w → conclusion qYes w)
    (nonempty : ∃ q, ¬ ∀ w, evidence q w → conclusion q w)
    (hχ : 0 < χ) (α : ℝ)
    (calibrated : ∀ q, ∀ᵐ ω ∂μ,
      likelihood (experiments q).observed (player q) χ (time q) ω (port q) =
        (∑ w, if evidence q w ∧ conclusion q w then weight q w else 0) /
          (∑ w, if evidence q w then weight q w else 0)) :
    let p := fun q ↦ (∑ w, if evidence q w ∧ conclusion q w then weight q w else 0) /
      (∑ w, if evidence q w then weight q w else 0)
    ∃ qNo, (¬ ∀ w, evidence qNo w → conclusion qNo w) ∧ 0 < 1-p qNo ∧
      (∀ q, (¬ ∀ w, evidence q w → conclusion q w) → 1-p qNo ≤ 1-p q) ∧
      ((∀ q, ((1/2 < μ.real {ω | α ≤ activity (experiments q).observed (player q)
          (time q) ω (port q)}) ↔ ∀ w, evidence q w → conclusion q w)) ↔
        p qNo < α/χ ∧ α/χ ≤ 1) := by
  exact result_19_61_3_L641 experiments player time port hχ _ _
    (fun q ↦ (finite_conditional_bounds (weight q) (nonnegative q)
      (evidence q) (conclusion q) (mass q)).2)
    (fun q ↦ tested_counterexample_certain_iff (weight q)
      (evidence q) (conclusion q) (mass q) (counter q))
    qYes yes nonempty calibrated α

omit [Finite Q] in
theorem majority_from_agreement {good : Set Ω} (hm : MeasurableSet good)
    {δ : ℝ} {P : Prop} {event : Set Ω}
    (hp : 1 - δ ≤ μ.real good) (agree : ∀ ω ∈ good, (ω ∈ event ↔ P))
    (hδ : δ < 1 / 2) : (1/2 < μ.real event) ↔ P := by
  by_cases hP : P
  · have hs : good ⊆ event := fun ω hω ↦ (agree ω hω).mpr hP
    have hl := hp.trans (measureReal_mono hs)
    exact iff_of_true (by linarith) hP
  · have hs : event ⊆ goodᶜ := fun ω he hg ↦ hP ((agree ω hg).mp he)
    have hl := measureReal_mono (μ := μ) hs
    have hc := probReal_add_probReal_compl (μ := μ) hm
    exact iff_of_false (by linarith) hP

/-- SM1.3 is sharp for closed uniform numerical-error intervals and
suffices for the native semantic majority on each stated query enclosure.
Events may depend on the query; independence is unnecessary. The fixed
bar is tested as given, and the diagnostic midpoint is not refitted. -/
@[clause "19.61" 4]
theorem result_19_61_4_L641 (hχ : 0 < χ) (p : Q → ℝ) (entails : Q → Prop)
    (bounded : ∀ q, p q ≤ 1) (certain : ∀ q, p q = 1 ↔ entails q)
    (qYes : Q) (yes : entails qYes) (nonempty : ∃ q, ¬ entails q)
    {ε δ α : ℝ} (hε : 0 ≤ ε) (hδ : δ < 1 / 2)
    (good : Q → Set Ω) (hm : ∀ q, MeasurableSet (good q))
    (hp : ∀ q, 1 - δ ≤ μ.real (good q))
    (enclosure : ∀ q ω, ω ∈ good q →
      |likelihood (experiments q).observed (player q) χ (time q) ω (port q) - p q| ≤ ε) :
    ∃ qNo, ¬ entails qNo ∧ 0 < 1-p qNo ∧
      (∀ q, ¬ entails q → 1-p qNo ≤ 1-p q) ∧
      ((∀ q x, |x-p q| ≤ ε → (α/χ ≤ x ↔ entails q)) ↔
        p qNo+ε < α/χ ∧ α/χ ≤ 1-ε) ∧
      ((p qNo+ε < α/χ ∧ α/χ ≤ 1-ε) → ∀ q,
        (1/2 < μ.real {ω | α ≤ activity (experiments q).observed (player q)
          (time q) ω (port q)}) ↔ entails q) ∧
      ((∃ θ : ℝ, p qNo+ε < θ ∧ θ ≤ 1-ε) ↔ 2*ε < 1-p qNo) ∧
      min ((1-(1-p qNo)/2)-p qNo) (1-(1-(1-p qNo)/2))=(1-p qNo)/2 := by
  obtain ⟨qNo,hno,hgap,hmin⟩ := finite_counterexample_gap p entails bounded certain nonempty
  have hl : ∀ q, ¬ entails q → p q ≤ p qNo := by
    intro q hq
    linarith [hmin q hq]
  have sharp := robust_threshold_interval p entails (fun q hq ↦ (certain q).mpr hq)
    qYes qNo yes hno hl (θ := α/χ) hε
  refine ⟨qNo,hno,hgap,hmin,sharp,?_,?_,?_⟩
  · intro hi q
    have ha := sharp.mpr hi
    apply majority_from_agreement (hm q) (hp q) _ hδ
    intro ω hω
    have hh := ha q _ (enclosure q ω hω)
    change (α ≤ activity (experiments q).observed (player q) (time q) ω (port q)) ↔ entails q
    exact (div_le_div_iff_of_pos_right hχ).symm.trans hh
  · convert robust_interval_nonempty (1-p qNo) ε using 1; ring_nf
  · have h1 : (1-(1-p qNo)/2)-p qNo=(1-p qNo)/2 := by ring
    have h2 : 1-(1-(1-p qNo)/2)=(1-p qNo)/2 := by ring
    rw [h1,h2,min_self]

end Native

/-- SM1.5 counts every distinct physical representation, including named
unions and duplicates. Its probabilities need not sum to one. Residual
load is strictly positive, and the positive parts are retained. -/
theorem held_positive_bill {C : Type*} [Fintype C]
    (p z : C → ℝ) {g P h χ L : ℝ} (hp : ∀ i, 0 < p i)
    (hP : 0 < P) (hh : 0 < h) (hχ : 0 < χ) (hL : 0 < L)
    (total : P = L + ∑ i, z i) :
    (∀ i, HeldPool.activity g P h (z i)/χ=p i) ↔
      (Fintype.card C : ℝ)*g+(χ/h)*(∑ i, p i) < 1 ∧
      P=L/(1-(Fintype.card C : ℝ)*g-(χ/h)*(∑ i, p i)) ∧
      ∀ i, z i=P*(g+χ*p i/h) := by
  have hi (i : C) : HeldPool.activity g P h (z i)/χ=p i ↔ z i=P*(g+χ*p i/h) := by
    rw [div_eq_iff hχ.ne',mul_comm (p i) χ]
    exact HeldPool.activity_eq_iff hP hh (mul_pos hχ (hp i))
  constructor
  · intro hc
    have hz := fun i ↦ (hi i).mp (hc i)
    have hs : (∑ i, z i)=P*((Fintype.card C : ℝ)*g+(χ/h)*(∑ i, p i)) := by
      simp_rw [hz]
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    have he : P*(1-(Fintype.card C : ℝ)*g-(χ/h)*(∑ i, p i))=L := by
      rw [hs] at total
      nlinarith
    have hd : 0 < 1-(Fintype.card C : ℝ)*g-(χ/h)*(∑ i, p i) := by
      by_contra hd
      have hn := mul_nonpos_of_nonneg_of_nonpos hP.le (le_of_not_gt hd)
      linarith
    exact ⟨by linarith,(eq_div_iff hd.ne').mpr he,hz⟩
  · rintro ⟨_,_,hz⟩ i
    exact (hi i).mpr (hz i)

/-- All zero-probability ports remain physical loads and must be clipped.
Other untested representations also remain in the residual. Positive
probability contents are indexed physically, so a union or a duplicate
spends its own share. No normalization of their probabilities is imposed. -/
@[clause "19.61" 6]
theorem result_19_61_6_L641 {C Z O : Type*}
    [Fintype C] [Fintype Z] [Fintype O]
    (p z : C → ℝ) (zero : Z → ℝ) (other : O → ℝ)
    {g P h χ σ : ℝ} (hp : ∀ i, 0 < p i) (hP : 0 < P)
    (hh : 0 < h) (hχ : 0 < χ) (hσ : 0 < σ)
    (hz : ∀ i, 0 ≤ zero i) (ho : ∀ i, 0 ≤ other i)
    (total : P = σ + (∑ i, zero i) + (∑ i, other i) + (∑ i, z i)) :
    let L := σ+(∑ i, zero i)+(∑ i, other i)
    ((∀ i, HeldPool.activity g P h (z i)/χ=p i) ∧
      ∀ i, HeldPool.activity g P h (zero i)/χ=0) ↔
      (Fintype.card C : ℝ)*g+(χ/h)*(∑ i, p i) < 1 ∧
      P=L/(1-(Fintype.card C : ℝ)*g-(χ/h)*(∑ i, p i)) ∧
      (∀ i, z i=P*(g+χ*p i/h)) ∧ ∀ i, zero i ≤ g*P := by
  dsimp only
  have hL : 0 < σ+(∑ i, zero i)+(∑ i, other i) :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg (fun i _ ↦ hz i)))
      (Finset.sum_nonneg (fun i _ ↦ ho i))
  rw [held_positive_bill p z hp hP hh hχ hL total]
  have he : (∀ i, HeldPool.activity g P h (zero i)/χ=0) ↔
      ∀ i, zero i ≤ g*P := by
    apply forall_congr'
    intro i
    rw [div_eq_zero_iff]
    simp only [hχ.ne',or_false]
    exact HeldPool.activity_zero_iff hP hh
  rw [he]
  tauto

/-- The entailed-port special case counts every physical true content. -/
theorem entailed_port_bill {C : Type*} [Fintype C]
    (z : C → ℝ) {g P h χ L : ℝ}
    (hP : 0 < P) (hh : 0 < h) (hχ : 0 < χ) (hL : 0 < L)
    (total : P = L + ∑ i, z i)
    (reads : ∀ i, HeldPool.activity g P h (z i) / χ = 1) :
    (Fintype.card C : ℝ)*(g+χ/h)<1 := by
  have ht := ((held_positive_bill (fun _ ↦ 1) z (fun _ ↦ by norm_num)
    hP hh hχ hL total).mp reads).1
  simpa [add_mul,mul_comm] using ht

end
end MindFormal.A640Standards
