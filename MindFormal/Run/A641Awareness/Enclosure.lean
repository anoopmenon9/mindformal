import MindFormal.Run.A641Awareness.Activity
import MindFormal.Run.CountableScopeRepair.CompleteEstimates

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair ItoFiltration
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- Complete finite native activity enclosure with the stronger raw-row
price. The common event includes every supplied preparation, input branch,
native race and return. No success of a writer or clock is assumed here.
Bounds on the actual complete target, entering activity and original
loading are exactly the conditional enclosure premises of AS1.10. -/
theorem native_enclosure_raw {K : Type*} [Fintype K]
    (member : K → A) (content : (k : K) → Fin (N (member k)))
    (H : ℝ≥0) (ε σ : K → ℝ) (hε : ∀ k,0 < ε k)
    (lower upper : K → Ω → ℝ → ℝ) (startLo startHi : K → Ω → ℝ)
    (hlo : ∀ k,(E.normal.range (member k)).lower (.inr (.inl (content k)))=some 0)
    (hup : ∀ k,(E.normal.range (member k)).upper (.inr (.inl (content k)))=none)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {Q₀ : ℝ}
    (hprob : 1-Q₀ ≤ μ.real enclosure)
    (hstart : ∀ ω ∈ enclosure,∀ k,0 ≤ startLo k ω ∧
      startLo k ω ≤ mindActivity (E.observed.path (member k) 0 ω) (content k) ∧
      mindActivity (E.observed.path (member k) 0 ω) (content k) ≤ startHi k ω)
    (hTi : ∀ ω ∈ enclosure,∀ k,
      IntervalIntegrable (lower k ω) volume 0 H ∧ IntervalIntegrable (upper k ω) volume 0 H)
    (hT : ∀ ω ∈ enclosure,∀ k (t : ℝ≥0),t ≤ H →
      0 ≤ lower k ω t ∧ lower k ω t ≤ GivenCompleteHistory.target E.observed (member k) t ω (content k) ∧
      GivenCompleteHistory.target E.observed (member k) t ω (content k) ≤ upper k ω t)
    (hrow : ∀ ω ∈ enclosure,∀ k (t : ℝ≥0),t ∈ Ioc 0 H →
      (∑' j,‖(E.observed.member (member k)).amplitude
        (E.observed.path (member k) t ω,E.observed.input t ω (member k),
          E.observed.rawMode t ω (member k)) (.inr (.inl (content k))) j‖ₑ^2) ≤ ENNReal.ofReal (σ k^2)) :
    ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ enclosure ∧
      1-min 1 (Q₀+∑ k,rowPrice (ε k/2) (σ k^2*(H:ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good,∀ k (t : ℝ≥0),t ≤ H →
        expConv (E.observed.member (member k)).activity.ν (startLo k ω) (lower k ω) t-ε k ≤
          mindActivity (E.observed.path (member k) t ω) (content k) ∧
        mindActivity (E.observed.path (member k) t ω) (content k) ≤
          expConv (E.observed.member (member k)).activity.ν (startHi k ω) (upper k ω) t+ε k := by
  classical
  let c (k : K) : CoordinateIndex (Fin (N (member k))) (n (member k))
      (V (member k)) (Λ (member k)) := .inr (.inl (content k))
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ ⊤
  have hτ : IsStoppingTime ℱ τ := by
    intro t
    simp [τ]
  have hQ := ae_all_iff.mpr (fun k : K ↦ native_activity E (member k) H (content k) (hlo k) (hup k))
  obtain ⟨good,hgm,hge,hg,hmass⟩ := finite_certificate_event μ enclosure hm hprob
    (fun k ↦ {ω | (∃ t ≤ H,ε k/2 ≤ |CompleteProjection.stoppedInnovation E (member k)
      (coordinateWeight (c k)) τ t ω|) ∧ CompleteProjection.stoppedBracket E (member k)
        (coordinateWeight (c k)) H τ ω ≤ ENNReal.ofReal (σ k^2*(H:ℝ))})
    (fun k ↦ rowPrice (ε k/2) (σ k^2*(H:ℝ)))
    (fun k ↦ CompleteProjection.stopped_tail E (member k) (coordinateWeight (c k)) H τ hτ
      (mul_nonneg (sq_nonneg _) H.coe_nonneg) (half_pos (hε k))) hQ
  refine ⟨good,hgm,hge,hmass,?_⟩
  intro ω hω k t ht
  have hen := hge hω
  obtain ⟨x,w,f,hx,hw,hf,hd,hwzero⟩ := (hg ω hω).1 k
  let ν := (E.observed.member (member k)).activity.ν
  have hν : 0 < ν := (E.observed.member (member k)).activity.ν_pos
  obtain ⟨ml,hml,hdl⟩ := reference_dynamics H.coe_nonneg hν (hstart ω hen k).1
    (lower k ω) (hTi ω hen k).1 (by
      intro s hs
      simpa only [Real.coe_toNNReal _ hs.1] using
        (hT ω hen k s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).1)
  have hsthi : 0 ≤ startHi k ω := (hstart ω hen k).1.trans
    ((hstart ω hen k).2.1.trans (hstart ω hen k).2.2)
  obtain ⟨mu,hmu,hdu⟩ := reference_dynamics H.coe_nonneg hν hsthi
    (upper k ω) (hTi ω hen k).2 (by
      intro s hs
      have hh := hT ω hen k s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      simpa only [Real.coe_toNNReal _ hs.1] using hh.1.trans (hh.2.1.trans hh.2.2))
  have hnoise (s : ℝ≥0) (hs : s ≤ H) :
      |CompleteProjection.coordinateInnovation E (member k) (c k) s ω| < ε k/2 := by
    by_contra hn
    apply (hg ω hω).2 k
    refine ⟨⟨s,hs,?_⟩,?_⟩
    · simpa only [CompleteProjection.stoppedInnovation,coordinate_innovation,
        τ,stopTime_of_le le_top] using le_of_not_gt hn
    · exact bracket_before E (member k) H τ ω (c k) (σ k) (fun u hu _ ↦ hrow ω hen k u hu)
  have hbnd := ordered_scalar_enclosure H.coe_nonneg hν.le x ml mu w f
    (fun s ↦ ν*(lower k ω s-expConv ν (startLo k ω) (lower k ω) s))
    (fun s ↦ ν*(upper k ω s-expConv ν (startHi k ω) (upper k ω) s))
    (fun s ↦ GivenCompleteHistory.target E.observed (member k) s.toNNReal ω (content k))
    (lower k ω) (upper k ω) hd hdl hdu (by
      intro s
      have hs : (s:ℝ).toNNReal=(⟨s,s.property.1⟩:ℝ≥0) := by
        ext; exact Real.coe_toNNReal _ s.property.1
      simpa only [hs] using hf s)
    (fun s ↦ by rw [hml]) (fun s ↦ by rw [hmu]) (by
      rw [hml,hmu,expConv_zero,expConv_zero,hx]
      exact (hstart ω hen k).2) (half_pos (hε k)).le
    ⟨t,t.coe_nonneg,by exact_mod_cast ht⟩ (by
      intro s _
      have hh := hT ω hen k ⟨s,s.property.1⟩ s.property.2
      have hs : (s:ℝ).toNNReal=(⟨s,s.property.1⟩:ℝ≥0) := by
        ext; exact Real.coe_toNNReal _ s.property.1
      rw [hs]
      exact hh.2) (by
      intro s _
      rw [hwzero,sub_zero,hw]
      exact (hnoise ⟨s,s.property.1⟩ s.property.2).le)
  have hxT : x ⟨t,t.coe_nonneg,by exact_mod_cast ht⟩=
      mindActivity (E.observed.path (member k) t ω) (content k) := by rw [hx]; rfl
  simpa only [hxT,hml,hmu,ν,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] using hbnd

end
end MindFormal.A641Awareness
