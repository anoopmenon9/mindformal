import MindFormal.Run.A640Standards.Encounter
import MindFormal.Tools.A640SharedReports.StationaryError
import MindFormal.Tools.KernelResponse

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A640Standards.NativeRows
open scoped NNReal ENNReal
variable {Ω A J X:Type*} [mΩ:MeasurableSpace Ω] [MeasurableSpace X] [Fintype A]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  (E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (p:EncounterProtocol (Ω:=Ω) (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) (X:=X))

def recordFree:Set (OfferRecord A N n V Λ Unit):={r | p.free r=true}

omit [Fintype A] [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)] in
theorem recordFree_measurable:MeasurableSet (recordFree p):=
  p.free_measurable (measurableSet_singleton true)

def scoreRow (score:OfferRecord A N n V Λ Unit→ℝ) (x:X):ℝ:=
  ∫ r,if p.free r then score r else 0 ∂p.kernel E x

def freeRow (x:X):ℝ:=∫ r,if p.free r then (1:ℝ) else 0 ∂p.kernel E x

omit [Fintype A] [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)] in
theorem freeScore_measurable (score:OfferRecord A N n V Λ Unit→ℝ) (hs:Measurable score):
    Measurable (fun r ↦ if p.free r then score r else 0):=
  hs.ite (recordFree_measurable p) measurable_const

theorem scoreRow_measurable (score:OfferRecord A N n V Λ Unit→ℝ) (hs:Measurable score):
    Measurable (scoreRow E p score):=
  (freeScore_measurable p score hs).stronglyMeasurable.integral_kernel.measurable

theorem scoreRow_bound (score:OfferRecord A N n V Λ Unit→ℝ) {C:ℝ}
    (hC:0 ≤ C) (bound:∀ r,‖score r‖ ≤ C) (x:X):‖scoreRow E p score x‖ ≤ C:=by
  have hb:∀ r,‖if p.free r then score r else 0‖ ≤ C:=by
    intro r
    split_ifs
    · exact bound r
    · simpa using hC
  simpa only [scoreRow,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=p.kernel E x) (Filter.Eventually.of_forall hb)

theorem freeRow_measurable:Measurable (freeRow E p):=
  scoreRow_measurable E p (fun _ ↦ 1) measurable_const

theorem freeRow_bound (x:X):‖freeRow E p x‖ ≤ 1:=
  scoreRow_bound E p (fun _ ↦ 1) (by norm_num) (fun _ ↦ by norm_num) x

/-- The settled score integrates the complete record, including physical
paths, returned inputs, timed marks, omissions and any declared delivery
cost. The free flag is conditioned only after forming this complete law. -/
theorem settled_score_ratio (π:Measure X) [IsProbabilityMeasure π]
    (score:OfferRecord A N n V Λ Unit→ℝ) (hs:Measurable score)
    {C:ℝ} (hC:0 ≤ C) (bound:∀ r,‖score r‖ ≤ C) :
    (∫ r,score r ∂cond (p.kernel E ∘ₘ π) (recordFree p))=
      KernelPoisson.freeRatio π (scoreRow E p score) (freeRow E p) := by
  let L:=p.kernel E ∘ₘ π
  have hm:=recordFree_measurable p
  have hb:∀ r,‖if p.free r then score r else 0‖ ≤ C:=by
    intro r
    split_ifs
    · exact bound r
    · simpa using hC
  have hi:=MinorizedInvariant.bounded_integrable L (freeScore_measurable p score hs) hb
  have hscore:(∫ r,if p.free r then score r else 0 ∂L)=∫ x,scoreRow E p score x ∂π:=by
    dsimp only [L]
    rw [Measure.comp_eq_comp_const_apply]
    exact Kernel.integral_comp hi
  have hw:(∫ r,if p.free r then (1:ℝ) else 0 ∂L)=∫ x,freeRow E p x ∂π:=by
    dsimp only [L]
    rw [Measure.comp_eq_comp_const_apply]
    exact Kernel.integral_comp (MinorizedInvariant.bounded_integrable L
      (freeScore_measurable p (fun _ ↦ 1) measurable_const)
      (C:=1) (fun r ↦ by split_ifs <;> norm_num))
  have hsf:(fun r ↦ if p.free r then score r else 0)=(recordFree p).indicator score:=by
    funext r
    simp [recordFree,Set.indicator]
  have hwf:(fun r ↦ if p.free r then (1:ℝ) else 0)=(recordFree p).indicator (fun _ ↦ (1:ℝ)):=by
    funext r
    simp [recordFree,Set.indicator]
  rw [hsf,integral_indicator hm] at hscore
  rw [hwf,integral_indicator hm] at hw
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def,
    Measure.restrict_apply_univ] at hw
  change L.real (recordFree p)=∫ x,freeRow E p x ∂π at hw
  change (∫ r,score r ∂cond L (recordFree p))=_
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
    ← measureReal_def,hscore,smul_eq_mul,hw]
  unfold KernelPoisson.freeRatio
  ring

/-- Positive full-kernel block minorization constructs the invariant and
convergence of every bounded complete-record score after free sampling.
The actual repeated protocol must satisfy its separate sufficiency hold. -/
theorem settled_score_limit
    (ν:Measure X) [IsProbabilityMeasure ν] (ε:ℝ≥0∞)
    (hε:ε ≤ 1) (positiveε:ε≠0) (m:ℕ) (hm:0 < m)
    (minor:∀ x,ε • ν ≤ MinorizedInvariant.power (p.transition E) m x) :
    ∃ π:Measure X,IsProbabilityMeasure π ∧ p.transition E ∘ₘ π=π ∧
      (∀ (ζ:Measure X) [IsProbabilityMeasure ζ],p.transition E ∘ₘ ζ=ζ → ζ=π) ∧
      (0 < ∫ x,freeRow E p x ∂π →
        ∀ (ζ:Measure X) [IsProbabilityMeasure ζ]
          (score:OfferRecord A N n V Λ Unit→ℝ),Measurable score →
          ∀ C:ℝ,0 ≤ C → (∀ r,‖score r‖ ≤ C) →
          Filter.Tendsto
            (fun k:ℕ ↦ ∫ r,score r ∂cond
              (p.kernel E ∘ₘ MinorizedInvariant.iterate (p.transition E) ζ k) (recordFree p))
            Filter.atTop (nhds (∫ r,score r ∂cond (p.kernel E ∘ₘ π) (recordFree p)))) := by
  obtain ⟨π,hπ,hi,_⟩:=MinorizedInvariant.exists_invariant_blocks
    (p.transition E) ν ε hε m positiveε minor
  let : IsProbabilityMeasure π:=hπ
  refine ⟨π,hπ,hi,fun ζ _ hz ↦ MinorizedInvariant.invariant_unique_blocks
    (p.transition E) ν ε hε m positiveε minor ζ π hz hi,?_⟩
  intro hf ζ _ score hs C hC bound
  have hr:=MinorizedInvariant.rate_tendsto ε hε positiveε hm
  have reads (g:X→ℝ) (hg:Measurable g) {D:ℝ} (hD:0 ≤ D) (bg:∀ x,‖g x‖ ≤ D):
      Filter.Tendsto
        (fun k:ℕ ↦ ∫ x,g x ∂MinorizedInvariant.iterate (p.transition E) ζ k)
        Filter.atTop (nhds (∫ x,g x ∂π)):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz:=squeeze_zero
      (fun k ↦ norm_nonneg ((∫ x,g x ∂MinorizedInvariant.iterate (p.transition E) ζ k)-
        (∫ x,g x ∂π)))
      (fun k ↦ MinorizedInvariant.iterate_integral_bound_blocks
        (p.transition E) ν ε hε m minor π hi ζ k hg bg)
      (by simpa using hr.const_mul (2*D))
    simpa only [Real.dist_eq,Real.norm_eq_abs] using hz
  simp_rw [settled_score_ratio E p _ score hs hC bound]
  exact (reads _ (scoreRow_measurable E p score hs) hC (scoreRow_bound E p score hC bound)).div
    (reads _ (freeRow_measurable E p) (by norm_num) (freeRow_bound E p)) hf.ne'

/-- The direct complete-mark change, free reweighting and future encounter
term are all retained. A different group size is compared by its scored law
unless an explicit common retained state space has been supplied. -/
theorem settled_score_response
    (E':CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (p':EncounterProtocol (Ω:=Ω) (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) (X:=X))
    (score score':OfferRecord A N n V Λ Unit→ℝ) (hs:Measurable score) (hs':Measurable score')
    {C C':ℝ} (hC:0 ≤ C) (hC':0 ≤ C')
    (bound:∀ r,‖score r‖ ≤ C) (bound':∀ r,‖score' r‖ ≤ C')
    (ν:Measure X) [IsProbabilityMeasure ν] (ε:ℝ≥0∞)
    (hε:ε ≤ 1) (positiveε:ε≠0) (m:ℕ) (hm:0 < m)
    (minor:∀ x,ε • ν ≤ MinorizedInvariant.power (p.transition E) m x)
    (π π':Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (invariant:p.transition E ∘ₘ π=π) (invariant':p'.transition E' ∘ₘ π'=π')
    (positive:0 < ∫ x,freeRow E p x ∂π) (positive':0 < ∫ x,freeRow E' p' x ∂π') :
    let G:=scoreRow E p score
    let G':=scoreRow E' p' score'
    let w:=freeRow E p
    let w':=freeRow E' p'
    let q:=KernelPoisson.freeRatio π G w
    let h:=KernelPoisson.solution (p.transition E) (fun x ↦ G x-q*w x)
    (∫ r,score' r ∂cond (p'.kernel E' ∘ₘ π') (recordFree p'))-
      (∫ r,score r ∂cond (p.kernel E ∘ₘ π) (recordFree p))=
      (∫ x,(G' x-G x)-q*(w' x-w x)+
        ((∫ y,h y ∂p'.transition E' x)-(∫ y,h y ∂p.transition E x)) ∂π')/
        (∫ x,w' x ∂π') := by
  rw [settled_score_ratio E p π score hs hC bound,
    settled_score_ratio E' p' π' score' hs' hC' bound']
  exact KernelPoisson.freeRatio_difference (p.transition E) (p'.transition E')
    ν ε hε positiveε m hm minor π π' invariant invariant'
    (scoreRow_measurable E p score hs) (scoreRow_measurable E' p' score' hs')
    (freeRow_measurable E p) (freeRow_measurable E' p')
    (scoreRow_bound E p score hC bound) (scoreRow_bound E' p' score' hC' bound')
    (freeRow_bound E p) (freeRow_bound E' p') positive positive'

/-- Uniform full retained-kernel and complete-record errors are priced
before free conditioning. Both free masses and the full score oscillation
remain in the bound. A finite acquisition event is not a uniform row bound. -/
theorem settled_score_error
    (L:Kernel X X) [IsMarkovKernel L]
    (R:Kernel X (OfferRecord A N n V Λ Unit)) [IsMarkovKernel R]
    (P Q ν:Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    {χ δP δK d l r:ℝ} (hχ:0 < χ) (hχ1:χ ≤ 1)
    (minor:∀ x,ENNReal.ofReal χ • ν ≤ L x)
    (transitions:∀ x,Page.totalVariation (p.transition E x) (L x) ≤ δP)
    (marks:∀ x,Page.totalVariation (p.kernel E x) (R x) ≤ δK)
    (hP:p.transition E ∘ₘ P=P) (hQ:L ∘ₘ Q=Q)
    (hd:0 < d) (hp:d ≤ (p.kernel E ∘ₘ P).real (recordFree p))
    (hq:d ≤ (R ∘ₘ Q).real (recordFree p))
    (score:OfferRecord A N n V Λ Unit→ℝ) (hs:Measurable score)
    (hr:0 ≤ r) (bounds:∀ y,l ≤ score y ∧ score y ≤ l+r) :
    Page.totalVariation (p.kernel E ∘ₘ P) (R ∘ₘ Q) ≤ min 1 (δP/χ+δK) ∧
    Page.totalVariation (cond (p.kernel E ∘ₘ P) (recordFree p))
      (cond (R ∘ₘ Q) (recordFree p)) ≤ min 1 (2*min 1 (δP/χ+δK)/d) ∧
    |(∫ y,score y ∂cond (p.kernel E ∘ₘ P) (recordFree p))-
      (∫ y,score y ∂cond (R ∘ₘ Q) (recordFree p))| ≤
        r*min 1 (2*min 1 (δP/χ+δK)/d) := by
  have herr:=A640Standards.KernelError.mark_error (p.transition E) L (p.kernel E) R
    P Q ν hχ hχ1 minor transitions marks hP hQ
  have hc:=conditional_tv_lowerfree (p.kernel E ∘ₘ P) (R ∘ₘ Q)
    (recordFree p) (recordFree_measurable p) hd hp hq herr
  have hnP:(p.kernel E ∘ₘ P) (recordFree p)≠0:=by
    intro he
    rw [measureReal_def,he,ENNReal.toReal_zero] at hp
    linarith
  have hnQ:(R ∘ₘ Q) (recordFree p)≠0:=by
    intro he
    rw [measureReal_def,he,ENNReal.toReal_zero] at hq
    linarith
  have:=cond_isProbabilityMeasure hnP
  have:=cond_isProbabilityMeasure hnQ
  exact ⟨herr,hc,(A640Standards.KernelError.oscillation _ _ score hs hr bounds).trans
    (mul_le_mul_of_nonneg_left hc hr)⟩

end
end MindFormal.A640SharedReports
