import MindTag
import MindFormal.Run.A640SharedReports.Settlement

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

/-- The complete marked score identity part of 19.28.37. P: the actual complete encounter
kernel, retained state and marked task instrument. H: exactly the separate
invariance/convergence or uniform error conditions below. Steps: none.
C: the declared score is read from full physical paths, returned inputs,
marks, omissions and costs; all free sampling and future encounters remain.
Different state spaces are compared by scored laws, not this response
formula. Tightness gives existence only; no convergence or stationary sign
is inferred from finite teaching or assigned action frequencies. -/
@[clause "19.28" 37]
theorem result_19_28_37_settled_score_ratio_L642 (π:Measure X) [IsProbabilityMeasure π]
    (score:OfferRecord A N n V Λ Unit→ℝ) (hs:Measurable score)
    {C:ℝ} (hC:0 ≤ C) (bound:∀ r,‖score r‖ ≤ C) :
    (∫ r,score r ∂cond (p.kernel E ∘ₘ π) (recordFree p))=
      KernelPoisson.freeRatio π (scoreRow E p score) (freeRow E p) :=
  settled_score_ratio E p π score hs hC bound

/-- The full encounter convergence part of 19.28.37. P: the actual complete encounter
kernel, retained state and marked task instrument. H: exactly the separate
invariance/convergence or uniform error conditions below. Steps: none.
C: the declared score is read from full physical paths, returned inputs,
marks, omissions and costs; all free sampling and future encounters remain.
Different state spaces are compared by scored laws, not this response
formula. Tightness gives existence only; no convergence or stationary sign
is inferred from finite teaching or assigned action frequencies. -/
@[clause "19.28" 37]
theorem result_19_28_37_settled_score_limit_L642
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
            Filter.atTop (nhds (∫ r,score r ∂cond (p.kernel E ∘ₘ π) (recordFree p)))) :=
  settled_score_limit E p ν ε hε positiveε m hm minor

/-- The complete signed response part of 19.28.37. P: the actual complete encounter
kernel, retained state and marked task instrument. H: exactly the separate
invariance/convergence or uniform error conditions below. Steps: none.
C: the declared score is read from full physical paths, returned inputs,
marks, omissions and costs; all free sampling and future encounters remain.
Different state spaces are compared by scored laws, not this response
formula. Tightness gives existence only; no convergence or stationary sign
is inferred from finite teaching or assigned action frequencies. -/
@[clause "19.28" 37]
theorem result_19_28_37_settled_score_response_L642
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
        (∫ x,w' x ∂π') :=
  settled_score_response E p E' p' score score' hs hs' hC hC' bound bound' ν ε hε positiveε m hm minor π π' invariant invariant' positive positive'

/-- The uniform full-kernel and payoff error part of 19.28.37. P: the actual complete encounter
kernel, retained state and marked task instrument. H: exactly the separate
invariance/convergence or uniform error conditions below. Steps: none.
C: the declared score is read from full physical paths, returned inputs,
marks, omissions and costs; all free sampling and future encounters remain.
Different state spaces are compared by scored laws, not this response
formula. Tightness gives existence only; no convergence or stationary sign
is inferred from finite teaching or assigned action frequencies. -/
@[clause "19.28" 37]
theorem result_19_28_37_settled_score_error_L642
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
        r*min 1 (2*min 1 (δP/χ+δK)/d) :=
  settled_score_error E p L R P Q ν hχ hχ1 minor transitions marks hP hQ hd hp hq score hs hr bounds

/-- The strict whole-mind payoff comparison part of 19.28.37. H: both
complete scored-distribution error prices, computed above for each protocol.
C: a strict reference gap transfers only after paying both charges. -/
@[clause "19.28" 37]
theorem result_19_28_37_gap_L642 {actual₁ actual₂ reference₁ reference₂ charge₁ charge₂:ℝ}
    (h₁:|actual₁-reference₁| ≤ charge₁) (h₂:|actual₂-reference₂| ≤ charge₂)
    (gap:charge₁+charge₂ < reference₂-reference₁) : actual₁ < actual₂ :=
  strict_stationary_transfer h₁ h₂ gap

end
end MindFormal.A640SharedReports
