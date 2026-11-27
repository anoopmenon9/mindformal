import MindFormal.Example.LeadConfidence.HeldProbability
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open ItoFiltration
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
/-- OC1.8's exact native lead-rating gap in the separately held comparison.
Finite exit, the actual first answer, the constant lead and its mean are proved. -/
theorem held_native_gap {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (hB0 : ∀ ω, B j 0 ω=0)
    (G : Ω → PhysicalGlobalData N n T Λ) (fav riv : Fin N)
    {ν υ a S d L : ℝ} (hν : 0<ν) (hυ : υ≠0)
    (hL : L=2*a-S) (hLp : 0<L) (hLS : L<S)
    (rate : ∀ ω, (G ω).data.activity.ν=ν)
    (read : ∀ ω t, 0≤t → ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ (G ω).reads.guards false ((G ω).realPath t) i ↔ a ≤ mindActivity ((G ω).state t) i)
    (start : ∀ ω, mindActivity ((G ω).state 0) fav=S/2 ∧ mindActivity ((G ω).state 0) riv=S/2)
    (held : ∀ ω (t : ℝ≥0), (t:WithTop ℝ≥0)≤(G ω).hitTime false 0 →
      (G ω).target fav t=(S+d)/2 ∧ (G ω).target riv t=(S-d)/2 ∧
      (G ω).driver t (.inr (.inl fav))=υ*B j t ω ∧
      (G ω).driver t (.inr (.inl riv))= -υ*B j t ω ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → (G ω).reads.guards false ((G ω).realPath t) i<0) (F : ℝ → ℝ) :
    let Q := fun ω ↦ ((G ω).event false 0).elim (F 0) (fun p ↦
      F (|mindActivity ((G ω).state p.1) fav-mindActivity ((G ω).state p.1) riv|))
    (∫ ω,Q ω ∂μ)-μ.real {ω | ((G ω).event false 0).map Prod.snd=some fav}=
      F L-ScalarExit.accuracy (ν/(4*υ^2)) d L := by
  obtain ⟨hp,he⟩ := held_native_probability hB j hBc hB0 G fav riv hν hυ hL hLp hLS rate read start held
  have hQ : (fun ω ↦ ((G ω).event false 0).elim (F 0) (fun p ↦
      F (|mindActivity ((G ω).state p.1) fav-mindActivity ((G ω).state p.1) riv|))) =ᵐ[μ] fun _ ↦ F L := by
    filter_upwards [he] with ω hω
    obtain ⟨t,w,ht,_,_,hl⟩ := hω
    simp only [ht,Option.elim_some,hl]
  dsimp only
  rw [integral_congr_ae hQ,hp,integral_const]
  simp

end
end MindFormal.LeadConfidence
