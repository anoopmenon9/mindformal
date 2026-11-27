import MindFormal.Example.LeadConfidence.HeldDirections
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open ItoFiltration
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
/-- OC1.9's nonempty positive-advantage interval is transferred to the
actual native comparison gap, retaining the same scale and preparation. -/
theorem small_native_advantage {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (hB0 : ∀ ω, B j 0 ω=0)
    {ν υ a S L : ℝ} (hν : 0<ν) (hυ : 0<υ)
    (hL : L=2*a-S) (hLp : 0<L) (hLS : L<S) (F : ℝ → ℝ) (hF : 1/2<F L) :
    ∃ δ>0, δ ≤ S ∧ ∀ d ∈ Ioo (0:ℝ) δ,
      ∀ (G : Ω → PhysicalGlobalData N n T Λ) (fav riv : Fin N)
    (_rate : ∀ ω, (G ω).data.activity.ν=ν)
    (_read : ∀ ω t, 0≤t → ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ (G ω).reads.guards false ((G ω).realPath t) i ↔ a ≤ mindActivity ((G ω).state t) i)
    (_start : ∀ ω, mindActivity ((G ω).state 0) fav=S/2 ∧ mindActivity ((G ω).state 0) riv=S/2)
    (_held : ∀ ω (t : ℝ≥0), (t:WithTop ℝ≥0)≤(G ω).hitTime false 0 →
      (G ω).target fav t=(S+d)/2 ∧ (G ω).target riv t=(S-d)/2 ∧
      (G ω).driver t (.inr (.inl fav))=υ*B j t ω ∧
      (G ω).driver t (.inr (.inl riv))= -υ*B j t ω ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → (G ω).reads.guards false ((G ω).realPath t) i<0), 0<heldGap μ G fav riv F := by
  obtain ⟨δ,hδ,hs⟩ := ScalarExit.small_advantage_gap (K := ν/(4*υ^2)) hLp hF
  refine ⟨min δ S,lt_min hδ (hLp.trans hLS),min_le_right _ _,?_⟩
  intro d hd G fav riv rate read start held
  have hg := held_native_gap hB j hBc hB0 G fav riv hν hυ.ne' hL hLp hLS rate read start held F
  change 0<heldGap μ G fav riv F
  change heldGap μ G fav riv F=_ at hg
  rw [hg]
  exact hs d ⟨hd.1,hd.2.trans_le (min_le_left _ _)⟩

end
end MindFormal.LeadConfidence
