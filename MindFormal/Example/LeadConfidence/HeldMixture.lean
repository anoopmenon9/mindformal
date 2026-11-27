import MindFormal.Example.LeadConfidence.HeldProbability
import MindFormal.Example.LeadConfidence.Mixture
import MindFormal.Tools.ScalarExit.KeyMixture
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open ItoFiltration
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
/-- OC1.12 on the actual native first-answer events. The external key
selection reweights two copies of the same unsigned-question population;
finite exit supplies the complementary rival probability. -/
theorem held_native_mixture {Ω J : Type*} [mΩ : MeasurableSpace Ω]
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
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → (G ω).reads.guards false ((G ω).realPath t) i<0) (F : ℝ → ℝ) (hne : fav≠riv)
    (hmeas : Measurable (fun ω ↦ ((G ω).event false 0).map Prod.snd)) :
    let A := {ω | ((G ω).event false 0).map Prod.snd=some fav}
    let B := {ω | ((G ω).event false 0).map Prod.snd=some riv}
    let νkey := fun w ↦ ENNReal.ofReal w • Measure.map (fun ω : Ω ↦ (true,ω)) μ+
      ENNReal.ofReal (1-w) • Measure.map (fun ω : Ω ↦ (false,ω)) μ
    (∀ w ∈ Icc (0:ℝ) 1, IsProbabilityMeasure (νkey w) ∧
      F L-(νkey w).real (({true} ×ˢ A) ∪ ({false} ×ˢ B))=
        F L-(1-ScalarExit.accuracy (ν/(4*υ^2)) d L+
          w*(2*ScalarExit.accuracy (ν/(4*υ^2)) d L-1))) ∧
    (0<d → ∀ w₁ ∈ Icc (0:ℝ) 1, ∀ w₂ ∈ Icc (0:ℝ) 1, w₁<w₂ →
      F L-(νkey w₂).real (({true} ×ˢ A) ∪ ({false} ×ˢ B))<
        F L-(νkey w₁).real (({true} ×ˢ A) ∪ ({false} ×ˢ B))) ∧
    ∀ᵐ ω ∂μ, ∃ t w, (G ω).event false 0=some (t,w) ∧
      w ∈ ({fav,riv}:Set (Fin N)) ∧
      |mindActivity ((G ω).state t) fav-mindActivity ((G ω).state t) riv|=L := by
  obtain ⟨hp,hfin⟩ := held_native_probability hB j hBc hB0 G fav riv hν hυ hL hLp hLS rate read start held
  let A := {ω | ((G ω).event false 0).map Prod.snd=some fav}
  let B := {ω | ((G ω).event false 0).map Prod.snd=some riv}
  change μ.real A=ScalarExit.accuracy (ν/(4*υ^2)) d L at hp
  have hAm : MeasurableSet A := measurableSet_eq_fun hmeas measurable_const
  have hBm : MeasurableSet B := measurableSet_eq_fun hmeas measurable_const
  have hfull : A ∪ B =ᵐ[μ] univ := by
    filter_upwards [hfin] with ω hω
    obtain ⟨t,w,he,hw,_,_⟩ := hω
    apply propext
    simp only [mem_univ,iff_true]
    rcases (show w=fav ∨ w=riv by simpa using hw) with rfl | rfl
    · exact Or.inl (by simp [A,he])
    · exact Or.inr (by simp [B,he])
  have hdisj : Disjoint A B := disjoint_left.mpr (by
    intro ω ha hb
    exact hne (Option.some.inj (ha.symm.trans hb)))
  have hsum := measureReal_union (μ := μ) hdisj hBm
  rw [measureReal_congr hfull] at hsum
  simp only [probReal_univ] at hsum
  have hpB : μ.real B=1-ScalarExit.accuracy (ν/(4*υ^2)) d L := by linarith
  dsimp only
  have formula (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :=
    ScalarExit.key_mixture_probability μ A B hAm hBm hw
  have value (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) := (formula w hw).2
  simp only [hp,hpB] at value
  refine ⟨?_,?_,?_⟩
  · intro w hw
    refine ⟨(formula w hw).1,?_⟩
    rw [value w hw]
    ring
  · intro hd w₁ hw₁ w₂ hw₂ hww
    rw [value w₁ hw₁,value w₂ hw₂]
    have h := (misleading_selection (by positivity : 0<ν/(4*υ^2)) hd hLp hww (F L)).1
    nlinarith
  · filter_upwards [hfin] with ω hω
    obtain ⟨t,w,he,hpair,_,hl⟩ := hω
    exact ⟨t,w,he,hpair,hl⟩

end
end MindFormal.LeadConfidence
