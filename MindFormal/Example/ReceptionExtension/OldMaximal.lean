import MindFormal.Example.ReceptionExtension.OldLaw

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem own_read_good (E : StateExperiment Ω 2 2 Unit Unit Coord) (ω : Ω)
    (hg : E.own.data.toPhysicalNoiseData.Good ω) :
    (E.supportHistory ω).read=fun t hist ↦ E.world.world t hist ω := by
  funext t hist
  change (if E.own.data.toPhysicalNoiseData.Good ω then _ else _)=_
  rw [ite_eq_left hg]
  rfl

/-- In addition to both native histories, all four continuously
observed arrays in RV1.4 agree: received input, activity, traces and focus. -/
theorem old_maximal_fields (ell γ ε h : ℝ) (hell : 0<ell)
    (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2) :
    let E := experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    let F := UnitTransport.experiment E ell hell
    ∀ᵐ ω ∂G.μ,
      (∀ t : ℝ≥0, t≤H →
        (F.supportHistory ω).input t=(E0.supportHistory ω).input t ∧
        (F.supportHistory ω).pulse t=(E0.supportHistory ω).pulse t ∧
        (∀ i, mindActivity ((F.supportHistory ω).path t).val i=
          mindActivity ((E0.supportHistory ω).path t).val i) ∧
        (∀ i l, mindTrace ((F.supportHistory ω).path t).val i l=
          mindTrace ((E0.supportHistory ω).path t).val i l)) ∧
      ∀ c k, F.supportRecord H c k ω=E0.supportRecord H c k ω := by
  dsimp only
  let E := experiment γ ε h hγ hε hh G hG W X hX H
  let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
  filter_upwards [old_family_records ell γ ε h hell hγ hε hh G hG W X hX H old,
    old_state γ ε h hγ hε hh G hG W X hX H old,
    old_finite γ ε h hγ hε hh G hG W X hX H old,
    UnitTransport.own_state E ell hell,UnitTransport.own_input_focus E ell hell,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae E0.own.data.toPhysicalNoiseData]
      with ω hr hs hf hu hi hg hg0
  refine ⟨?_,hr.2⟩
  intro t ht
  have hin : (E.supportHistory ω).input t=(E0.supportHistory ω).input t := by
    rw [physicalGlobal_input_eq _ H t ⟨t.coe_nonneg,ht⟩,
      physicalGlobal_input_eq _ H t ⟨t.coe_nonneg,ht⟩]
    change (E.supportHistory ω).read (max (t:ℝ) 0)
      (actionPast (max (t:ℝ) 0) (((E.supportHistory ω).toFinite H).coupledHistory false).val)=
      (E0.supportHistory ω).read (max (t:ℝ) 0)
      (actionPast (max (t:ℝ) 0) (((E0.supportHistory ω).toFinite H).coupledHistory false).val)
    rw [own_read_good E ω hg,own_read_good E0 ω hg0]
    have he := congrArg (fun hist : ClockHistories 2 ↦ (hist false).val) hf.1
    rw [he]
    rfl
  have hq : (E.supportHistory ω).pulse t=(E0.supportHistory ω).pulse t := by
    funext i
    rw [physicalGlobal_pulse_eq _ H t ⟨t.coe_nonneg,ht⟩,
      physicalGlobal_pulse_eq _ H t ⟨t.coe_nonneg,ht⟩]
    have he := congrArg (fun hist : ClockHistories 2 ↦ (hist true).val) hf.1
    rw [he]
    rfl
  refine ⟨(hi t ht).1.trans hin,(hi t ht).2.trans hq,hr.1 t ht,?_⟩
  intro i l
  rw [hu t ht]
  simp only [mindTrace,UnitTransport.state,UnitTransport.factor,Sum.elim_inr,one_mul]
  exact congrArg (fun s : PhysicalState 2 2 Unit Unit ↦
    s.val (.inr (.inr (.inr (i,l))))) (hs t ht)

set_option maxHeartbeats 1200000 in
-- Conversion of four complete own-path fields repeats the concrete experiment reduction.
/-- The source's maximal record is left inline over existing fields;
no second record or instrument interface is introduced. Every measurable
coarsening, noisy kernel realization and adaptive old protocol inherits
this exact joint law equality under the common ground. -/
theorem old_maximal_law {Z : Type*} [MeasurableSpace Z]
    (ell γ ε h : ℝ) (hell : 0<ell) (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (instrument : ((HorizonTime (H:ℝ) → Fin 2 → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (HorizonTime (H:ℝ) → Fin 2 → Unit → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (Bool → ℕ → ActionSlot (Fin 2))) → Z) :
    let E := experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    let F := UnitTransport.experiment E ell hell
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (F.supportHistory ω).input t,
       fun t ↦ mindActivity ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (F.supportHistory ω).pulse t,
       fun c k ↦ F.supportRecord H c k ω))=
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (E0.supportHistory ω).input t,
       fun t ↦ mindActivity ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (E0.supportHistory ω).pulse t,
       fun c k ↦ E0.supportRecord H c k ω)) := by
  apply Measure.map_congr
  filter_upwards [old_maximal_fields ell γ ε h hell hγ hε hh G hG W X hX H old]
    with ω hω
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext t
    exact (hω.1 ⟨t,t.property.1⟩ t.property.2).1
  · funext t i
    exact (hω.1 ⟨t,t.property.1⟩ t.property.2).2.2.1 i
  · funext t i l
    exact (hω.1 ⟨t,t.property.1⟩ t.property.2).2.2.2 i l
  · funext t
    exact (hω.1 ⟨t,t.property.1⟩ t.property.2).2.1
  · funext c k
    exact hω.2 c k

end
end MindFormal.ReceptionExtension
