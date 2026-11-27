import MindFormal.Example.LeadConfidence.HeldReport
import MindFormal.Tools.ScalarExit.LogDerivatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open ItoFiltration
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The existing first native answer's lead-rating mean minus its actual
correct-first probability. This is a statistic, not another record interface. -/
def heldGap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → PhysicalGlobalData N n T Λ) (fav riv : Fin N) (F : ℝ → ℝ) : ℝ :=
  (∫ ω,((G ω).event false 0).elim (F 0) (fun p ↦
    F (|mindActivity ((G ω).state p.1) fav-mindActivity ((G ω).state p.1) riv|)) ∂μ)-
      μ.real {ω | ((G ω).event false 0).map Prod.snd=some fav}

/-- The strict noise comparison for the computed scalar law. -/
theorem noise_gap_strict {ν d L v₁ v₂ : ℝ} (hν : 0<ν) (hd : 0<d) (hL : 0<L)
    (h₁ : 0<v₁) (h₂ : v₁<v₂) (q : ℝ) :
    q-ScalarExit.accuracy (ν/(4*v₁^2)) d L < q-ScalarExit.accuracy (ν/(4*v₂^2)) d L := by
  have hder (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) := ScalarExit.gap_derivative_noise hν hv hd hL q
  have hm := strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
    (fun v hv ↦ (differentiableAt_of_deriv_ne_zero (ne_of_gt (hder v hv))).continuousAt.continuousWithinAt)
    (fun v hv ↦ hder v (interior_subset hv))
  exact hm h₁ (h₁.trans h₂) h₂

/-- Native matched-family and noise comparisons. The finite native outcome
and its gap are first derived for each held comparison; the strict orders
are then consequences of the computed scalar law. -/
theorem held_native_directions {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (hB0 : ∀ ω, B j 0 ω=0)
    (G : Bool → Ω → PhysicalGlobalData N n T Λ) (fav riv : Fin N)
    {ν a S L : ℝ} (υ d : Bool → ℝ) (hν : 0<ν) (hυ : ∀ b, 0<υ b)
    (hL : L=2*a-S) (hLp : 0<L) (hLS : L<S)
    (rate : ∀ b ω, (G b ω).data.activity.ν=ν)
    (read : ∀ b ω t, 0≤t → ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ (G b ω).reads.guards false ((G b ω).realPath t) i ↔ a ≤ mindActivity ((G b ω).state t) i)
    (start : ∀ b ω, mindActivity ((G b ω).state 0) fav=S/2 ∧ mindActivity ((G b ω).state 0) riv=S/2)
    (held : ∀ b ω (t : ℝ≥0), (t:WithTop ℝ≥0)≤(G b ω).hitTime false 0 →
      (G b ω).target fav t=(S+d b)/2 ∧ (G b ω).target riv t=(S-d b)/2 ∧
      (G b ω).driver t (.inr (.inl fav))=υ b*B j t ω ∧
      (G b ω).driver t (.inr (.inl riv))= -υ b*B j t ω ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → (G b ω).reads.guards false ((G b ω).realPath t) i<0)
    (F : ℝ → ℝ) :
    (∀ b, heldGap μ (G b) fav riv F=F L-ScalarExit.accuracy (ν/(4*(υ b)^2)) (d b) L) ∧
      (υ false=υ true → d false<d true → heldGap μ (G true) fav riv F<heldGap μ (G false) fav riv F) ∧
      (d false=d true → 0<d false → υ false<υ true →
        heldGap μ (G false) fav riv F<heldGap μ (G true) fav riv F) := by
  have gap (b : Bool) : heldGap μ (G b) fav riv F=F L-ScalarExit.accuracy (ν/(4*(υ b)^2)) (d b) L :=
    held_native_gap hB j hBc hB0 (G b) fav riv hν (hυ b).ne' hL hLp hLS
      (rate b) (read b) (start b) (held b) F
  refine ⟨gap,?_,?_⟩
  · intro noise hd
    rw [gap,gap,noise]
    exact (ScalarExit.matched_advantage_gap (by have hv := hυ true; positivity) hLp hd (F L)).2
  · intro hd hdp hn
    rw [gap,gap,← hd]
    exact noise_gap_strict hν hdp hLp (hυ false) hn (F L)

end
end MindFormal.LeadConfidence
