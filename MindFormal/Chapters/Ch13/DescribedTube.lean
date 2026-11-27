import MindFormal.Chapters.Ch13.DescribedPhase
import MindFormal.Run.PhaseInputs
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- One complete continuation, priced on the original own driver. The
entering set may be a previously derived native prefix; it need not be
measurable or known at the cut. The estimate is only used on that set, while
the removed noise event has the uniform scalar bill. The reference,
coefficient, geometry and every-history controls are primitive application
data; no path enclosure, native event or conditional chance is assumed. -/
theorem phase_event (E : StateExperiment Ω N n T Λ J)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (p : Ω → ℝ≥0) (H range : ℝ≥0) (hrange : 0 < range)
    (enter : Set Ω) (hp : ∀ ω ∈ enter, τ ω=p ω)
    (hH : ∀ ω ∈ enter, p ω+H ≤ E.horizon)
    (R : Ω → FrozenReference E.mind.drift H)
    (d0 b L residual inputBill room : ℝ)
    (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L)
    (hresidual : 0 ≤ residual) (hinputBill : 0 ≤ inputBill)
    (hstart : ∀ ω ∈ enter, ‖(E.supportHistory ω).state (p ω)-(R ω).start.val‖ ≤ d0)
    (m : Ω → ℝ → ℝ)
    (hm : ∀ ω ∈ enter, IntervalIntegrable (m ω) volume 0 H)
    (hbudget : ∀ ω ∈ enter, ∀ t : HorizonTime H,
      (∫ s in (0 : ℝ)..(t : ℝ),m ω s) ≤ residual+inputBill)
    (hlocal : ∀ ω ∈ enter, ∀ hist, ChronologicalHistory hist →
      ∀ t : HorizonTime H, ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R ω).path t‖ ≤ room → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) →
      ‖assembledDrift E.mind.drift
        (strictPastInput E.world.world ((p ω : ℝ)+t) hist ω) q x.val-
        frozenForcing E.mind.drift H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖x.val-(R ω).path t‖+m ω t)
    (hgeometry : ∀ ω ∈ enter, ∀ t : HorizonTime H,
      room+‖(R ω).path t-(R ω).start.val‖+d0 < range)
    (G : innovationIndex N n T → ℝ)
    (hV : ∀ i, 0 < G i)
    (hloading : ∀ ω ∈ enter,
      ∀ s0 : PhysicalState N n T Λ, ‖s0.val-(R ω).start.val‖ ≤ d0 →
      ∀ x : ℝ≥0 → PhysicalState N n T Λ,
      ∀ hist : ℝ≥0 → FiniteActionHistory (Fin N), (∀ s, ChronologicalHistory (hist s)) →
      ∀ q : ℝ≥0 → Fin N → ℝ, (∀ s i, q s i ∈ ({0,1} : Set ℝ)) → ∀ i,
      (∫⁻ s in Ioc 0 E.horizon,
        if (p ω : WithTop ℝ≥0) < s ∧ (s : WithTop ℝ≥0) ≤ (p ω : WithTop ℝ≥0)+H ∧
          ‖(x s).val-s0.val‖ ≤ range
        then ∑ j, ‖E.mind.amplitude
          ((x s).val,strictPastInput E.world.world s (hist s) ω,q s) (innovationRow i) j‖ₑ^2
        else 0 ∂timeMeasure) ≤ ENNReal.ofReal (G i))
    (hroom : 2*(d0+b+(residual+inputBill))*Real.exp (2*L*H) < room) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ i,2*Real.exp (-b^2/(2*(G i)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (ω ∈ enter → ∀ t : HorizonTime H,
          ‖(E.supportHistory ω).state ((p ω : ℝ)+t)-(R ω).path t‖ ≤
            2*(d0+b+(residual+inputBill))*Real.exp (2*L*H) ∧
          ‖(E.supportHistory ω).state ((p ω : ℝ)+t)-(R ω).path t‖ < room) := by
  have := E.ground.probability
  let S := fun ω ↦ {s0 : PhysicalState N n T Λ | ‖s0.val-(R ω).start.val‖ ≤ d0}
  obtain ⟨good,hgm,_,hprob,hg⟩ := future_rows E innovationRow id continuous_id hτ p H range
    univ MeasurableSet.univ enter (subset_univ _) hp S hstart (fun _ ↦ b) G
    (fun _ ↦ hb) hV (by
      intro ω hω s0 hs0 x hist hh q hq i
      simpa only [hp ω hω,id_eq] using hloading ω hω s0 hs0 x hist hh q hq i)
  have hprob' : 1-(∑ i,2*Real.exp (-b^2/(2*(G i)))) ≤ E.ground.μ.real good := by
    simpa only [probReal_univ,mul_one] using hprob
  refine ⟨good,hgm,?_,fun ω hω ↦ ⟨(hg ω hω).1,fun he ↦ ?_⟩⟩
  · by_cases hh : (∑ i,2*Real.exp (-b^2/(2*(G i)))) ≤ 1
    · simpa only [min_eq_right hh] using hprob'
    · rw [min_eq_left (le_of_not_ge hh),sub_self]
      exact measureReal_nonneg
  let P := E.supportHistory ω
  have hPgood := (hg ω hω).1
  apply phase_error P (p ω) H (R ω) d0 b L (residual+inputBill) room hd0 hb.le hL
    (add_nonneg hresidual hinputBill) (hstart ω he) (m ω) (hm ω he) (hbudget ω he) _ _ hroom
  · intro u hu v hv
    apply full_driver_bound P (p ω) ((p ω : ℝ)+v).toNNReal hb.le
    intro i
    let un : ℝ≥0 := ⟨u,u.property.1⟩
    have hqu : p ω+un ≤ p ω+H :=
      add_le_add le_rfl (show un ≤ H by exact_mod_cast u.property.2)
    have hpost := (hg ω hω).2 he
    have hn := future_increments E id continuous_id (hp ω he) hqu
      (hqu.trans (hH ω he)) hrange hPgood (innovationRow i) b ?_
      (fun t ht ↦ hpost t ht i)
    · let vn : ℝ≥0 := ⟨v,v.property.1⟩
      have htn : ((p ω : ℝ)+v).toNNReal=p ω+vn := by
        rw [Real.toNNReal_add (p ω).coe_nonneg v.property.1,
          Real.toNNReal_coe]
        congr 1
        exact NNReal.eq (Real.coe_toNNReal _ v.property.1)
      rw [htn]
      exact (hn (p ω+vn) ⟨le_add_of_nonneg_right (zero_le : 0 ≤ vn),
        add_le_add le_rfl (show vn ≤ un by exact_mod_cast hv)⟩).le
    · intro s hs
      let z : HorizonTime H := ⟨(s : ℝ)-(p ω : ℝ),by
        constructor
        · exact sub_nonneg.mpr (by exact_mod_cast hs.1)
        · have hs' : (s : ℝ) ≤ (p ω : ℝ)+(u : ℝ) := by exact_mod_cast hs.2
          linarith [u.property.2]⟩
      have hzu : z ≤ u := by
        change (s : ℝ)-(p ω : ℝ) ≤ (u : ℝ)
        have hs' : (s : ℝ) ≤ (p ω : ℝ)+(u : ℝ) := by exact_mod_cast hs.2
        linarith
      have hez : (p ω : ℝ)+(z : ℝ)=(s : ℝ) := by dsimp only [z]; ring
      have hz : ‖P.state s-(R ω).path z‖ ≤ room := by
        rw [← hez]
        exact hu z hzu
      have hb0 : ‖(R ω).start.val-P.state (p ω)‖ ≤ d0 := by
        rw [norm_sub_rev]
        exact hstart ω he
      have hdist : ‖P.state s-P.state (p ω)‖ < range := by
        calc
          _ ≤ ‖P.state s-(R ω).path z‖+‖(R ω).path z-P.state (p ω)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ room+(‖(R ω).path z-(R ω).start.val‖+d0) :=
            add_le_add hz ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
              (add_le_add le_rfl hb0))
          _ < range := by linarith [hgeometry ω he z]
      simpa only [id_eq,PhysicalGlobalData.state,PhysicalGlobalData.realPath,
        ContinuousMap.coe_mk,Real.toNNReal_coe] using hdist
  · intro t ht
    apply E.input_mem_of_history_bound (U := {u |
      ‖assembledDrift E.mind.drift u (P.pulse ((p ω : ℝ)+t)) (P.state ((p ω : ℝ)+t))-
        frozenForcing E.mind.drift H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖P.state ((p ω : ℝ)+t)-(R ω).path t‖+m ω t}) hPgood
      (add_nonneg (p ω).coe_nonneg t.property.1)
    intro hist hh
    exact hlocal ω he hist hh t (P.realPath ((p ω : ℝ)+t)) ht
      (P.pulse ((p ω : ℝ)+t)) (P.pulse_mem _)

end
end MindFormal.DescribedChoice
