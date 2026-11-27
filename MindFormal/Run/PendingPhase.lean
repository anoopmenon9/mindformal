import MindFormal.Run.PendingOwnRange
import MindFormal.Run.PendingGlobal
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- A full-state comparison, priced on the original own innovations and
tested only until the pending stop. The entering set may be the successful
prefix of an earlier phase. Neither its probability nor native success is
assumed here. -/
theorem pendingPhase_event
    {τ κ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (hκ : IsStoppingTime E.ground.filtration κ) (p : Ω → ℝ≥0)
    (H range : ℝ≥0) (hH : 0 < H) (hrange : 0 < range)
    (B : Set Ω) (hp : ∀ ω ∈ B, τ ω=p ω)
    {dr : MindDriftData (Fin N) n T Λ} (R : Ω → LearningReference dr H)
    {d0 b L Δ room : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ∀ ω ∈ B, ‖(E.supportHistory ω).state (p ω)-(R ω).start.val‖ ≤ d0)
    (m : Ω → ℝ → ℝ) (hm : ∀ ω ∈ B, IntervalIntegrable (m ω) volume 0 H)
    (hbudget : ∀ ω ∈ B, ∀ t : HorizonTime (H : ℝ),
      ((p ω : ℝ)+t : ℝ).toNNReal ≤ κ ω → (∫ s in (0 : ℝ)..(t : ℝ),m ω s) ≤ Δ)
    (G : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hcap : ∀ ω ∈ B, ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
      τ ω < s → (s : WithTop ℝ≥0) ≤ τ ω+H → (s : WithTop ℝ≥0) ≤ κ ω →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-((E.supportHistory ω).path (p ω)).val‖ ≤ range → ∀ i,
      ∑ j, (E.mind.amplitude
        (x.val,(E.supportHistory ω).input s,(E.supportHistory ω).pulse s) i j)^2 ≤ (G i)^2)
    (hlocal : ∀ ω ∈ B, ∀ t : HorizonTime (H : ℝ),
      ((p ω : ℝ)+t : ℝ).toNNReal ≤ κ ω → ∀ z : MindState (Fin N) n T Λ,
      PhysicalMindState z → ‖z-(R ω).path t‖ ≤ room →
      ‖assembledDrift (E.supportHistory ω).data
        ((E.supportHistory ω).input ((p ω : ℝ)+t))
        ((E.supportHistory ω).pulse ((p ω : ℝ)+t)) z-
          learningForcing dr H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖z-(R ω).path t‖+m ω t)
    (hgeometry : ∀ ω ∈ B, ∀ t : HorizonTime (H : ℝ),
      ((p ω : ℝ)+t : ℝ).toNNReal ≤ κ ω →
        room+‖(R ω).path t-(R ω).start.val‖+d0 < range)
    (hroom : 2*(d0+b+Δ)*Real.exp (2*L*H) < room) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-(∑ i,conditionalRowPrice b (G i) H) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (ω ∈ B → p ω+H ≤ E.horizon → ∀ t : HorizonTime (H : ℝ),
          ((p ω : ℝ)+t : ℝ).toNNReal ≤ κ ω →
          ‖(E.supportHistory ω).state ((p ω : ℝ)+t)-(R ω).path t‖ ≤
            2*(d0+b+Δ)*Real.exp (2*L*H) ∧
          ‖(E.supportHistory ω).state ((p ω : ℝ)+t)-(R ω).path t‖ < room) := by
  have := E.ground.probability
  obtain ⟨good,hgm,_,hgp,hgood⟩ := E.pendingOwnRange_event id hτ hκ p H range
    hH hrange (A := univ) MeasurableSet.univ B hp (fun _ ↦ b) G (fun _ ↦ hb) hcap
  refine ⟨good,hgm,by simpa using hgp,fun ω hω ↦ ⟨(hgood ω hω).1,?_⟩⟩
  intro hB hend cap hcapκ
  have htime {t : HorizonTime (H : ℝ)} (ht : t ≤ cap) :
      (((p ω : ℝ)+t).toNNReal : WithTop ℝ≥0) ≤ κ ω := by
    exact (WithTop.coe_le_coe.mpr (Real.toNNReal_mono
      (show (p ω : ℝ)+t ≤ (p ω : ℝ)+cap by
        have hh : (t : ℝ) ≤ cap := ht
        linarith))).trans hcapκ
  have hc := (E.supportHistory ω).compare_window_before (p ω) H (R ω) cap
    hd0 hb.le hL hΔ (hstart ω hB) (m ω) (hm ω hB)
    (fun t ht ↦ hbudget ω hB t (htime ht)) ?_ (fun t ht ↦ hlocal ω hB t (htime ht)) hroom
  · exact hc cap le_rfl
  · intro t ht hin v hv
    have htκ := htime ht
    have hvt : ((p ω : ℝ)+v).toNNReal ≤ ((p ω : ℝ)+t).toNNReal :=
      Real.toNNReal_mono (by have hh : (v : ℝ) ≤ t := hv; linarith)
    have hvκ : (((p ω : ℝ)+v).toNNReal : WithTop ℝ≥0) ≤ κ ω :=
      (WithTop.coe_le_coe.mpr hvt).trans htκ
    have hpv : p ω ≤ ((p ω : ℝ)+v).toNNReal := by
      apply (NNReal.coe_le_coe).mp
      rw [Real.coe_toNNReal _ (add_nonneg (p ω).coe_nonneg v.property.1)]
      linarith [v.property.1]
    have hvH : ((p ω : ℝ)+v).toNNReal ≤ p ω+H := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      simpa using add_le_add_left v.property.2 (p ω : ℝ)
    have hinside : ∀ s ∈ Icc (p ω) ((p ω : ℝ)+v).toNNReal,
        ‖((E.supportHistory ω).path s).val-((E.supportHistory ω).path (p ω)).val‖ < range := by
      intro s hs
      have hsv : (s : ℝ) ≤ (p ω : ℝ)+v := by
        have hh : (s : ℝ) ≤ (((p ω : ℝ)+v).toNNReal : ℝ) := by exact_mod_cast hs.2
        rw [Real.coe_toNNReal _ (add_nonneg (p ω).coe_nonneg v.property.1)] at hh
        exact hh
      let a : HorizonTime (H : ℝ) :=
        ⟨(s : ℝ)-p ω,
          sub_nonneg.mpr (show (p ω : ℝ) ≤ s by exact_mod_cast hs.1),
          by linarith [v.property.2]⟩
      have hav : a ≤ v := by change (s : ℝ)-(p ω : ℝ) ≤ (v : ℝ); linarith
      have has : (p ω : ℝ)+a=s := by dsimp [a]; ring
      have haκ := htime (hav.trans (hv.trans ht))
      have he := hin a (hav.trans hv)
      have hg := hgeometry ω hB a haκ
      have he0 := hstart ω hB
      have hn : ‖((E.supportHistory ω).state s-(R ω).path a)+
          ((R ω).path a-(R ω).start.val)+
          ((R ω).start.val-(E.supportHistory ω).state (p ω))‖ ≤
          ‖(E.supportHistory ω).state s-(R ω).path a‖+
          ‖(R ω).path a-(R ω).start.val‖+
          ‖(R ω).start.val-(E.supportHistory ω).state (p ω)‖ := norm_add₃_le
      rw [has] at he
      rw [norm_sub_rev (R ω).start.val] at hn
      have heq : ((E.supportHistory ω).state s-(R ω).path a)+
          ((R ω).path a-(R ω).start.val)+
          ((R ω).start.val-(E.supportHistory ω).state (p ω)) =
          (E.supportHistory ω).state s-(E.supportHistory ω).state (p ω) := by abel
      rw [heq] at hn
      have hh : ‖(E.supportHistory ω).state s-(E.supportHistory ω).state (p ω)‖ < range :=
        hn.trans_lt (by linarith)
      simpa only [PhysicalGlobalData.state,PhysicalGlobalData.realPath,
        ContinuousMap.coe_mk,Real.toNNReal_coe] using hh
    have rows := (hgood ω hω).2 hB ((p ω : ℝ)+v).toNNReal
      (hvH.trans hend) hpv hvH hvκ hinside
    apply (pi_norm_le_iff_of_nonneg hb.le).mpr
    intro i
    have hi := (rows i).le
    simpa only [Pi.sub_apply,Real.norm_eq_abs,Real.toNNReal_coe,id_eq] using hi

end
end MindFormal.StateExperiment
