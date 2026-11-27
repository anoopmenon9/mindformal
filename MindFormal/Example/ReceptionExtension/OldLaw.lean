import MindFormal.Example.ReceptionExtension.OldRun

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The transported extension preserves every activity sample and both
complete native timed records, for every old-range experiment and preparation.
The equality is derived for the independently constructed original own runs. -/
theorem old_family_records (ell γ ε h : ℝ) (hell : 0<ell)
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
      (∀ t : ℝ≥0, t≤H → ∀ i,
        mindActivity ((F.supportHistory ω).path t).val i=
          mindActivity ((E0.supportHistory ω).path t).val i) ∧
      ∀ c k, F.supportRecord H c k ω=E0.supportRecord H c k ω := by
  dsimp only
  let E := experiment γ ε h hγ hε hh G hG W X hX H
  filter_upwards [old_state γ ε h hγ hε hh G hG W X hX H old,
    old_records γ ε h hγ hε hh G hG W X hX H old,
    UnitTransport.own_state E ell hell,UnitTransport.own_records E ell hell]
      with ω hs hr hu hrec
  constructor
  · intro t ht i
    rw [hu t ht]
    simp only [UnitTransport.state,UnitTransport.factor,mindActivity,
      Sum.elim_inr,Sum.elim_inl,one_mul]
    exact congrArg (fun s : PhysicalState 2 2 Unit Unit ↦ s.val (.inr (.inl i))) (hs t ht)
  · intro c k
    exact (hrec H le_rfl c k).trans (hr c k)

/-- Any instrument of the entire activity path and both complete native
records has exactly the same law. The observation map is arbitrary; in
particular the equality includes the maximal record itself. -/
theorem old_instrument_law {Z : Type*} [MeasurableSpace Z]
    (ell γ ε h : ℝ) (hell : 0<ell) (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (instrument : ((HorizonTime (H:ℝ) → Fin 2 → ℝ) ×
      (Bool → ℕ → ActionSlot (Fin 2))) → Z) :
    let E := experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    let F := UnitTransport.experiment E ell hell
    G.μ.map (fun ω ↦ instrument
      (fun t i ↦ mindActivity ((F.supportHistory ω).path ⟨t,t.property.1⟩).val i,
        fun c k ↦ F.supportRecord H c k ω))=
    G.μ.map (fun ω ↦ instrument
      (fun t i ↦ mindActivity ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val i,
        fun c k ↦ E0.supportRecord H c k ω)) := by
  apply Measure.map_congr
  filter_upwards [old_family_records ell γ ε h hell hγ hε hh G hG W X hX H old]
    with ω hω
  congr 1
  apply Prod.ext
  · funext t i
    exact hω.1 ⟨t,t.property.1⟩ t.property.2 i
  · funext c k
    exact hω.2 c k

/-- The displayed family really changes both hidden banks and the
untested input response; these are concrete source states and parameters. -/
theorem distinct_hidden_and_reception (ε h : ℝ) :
    mindRelation (UnitTransport.state 2 start.val) 0 0=4 ∧
    mindRelation start.val 0 0=2 ∧
    mindValue (UnitTransport.state 2 start.val) 0 0 ()=1/2 ∧
    mindValue start.val 0 0 ()=1 ∧
    (family 2 20 ε h (by norm_num)).drive 3 0 0=46 ∧
    (mind 0 ε h).drive 3 0 0=3 := by
  norm_num [mindRelation,mindValue,UnitTransport.state,UnitTransport.factor,start,data,
    family,UnitTransport.rescale,mind,drive,mass,ChoicePreparations.Cycle.mass,Saturation.ratio]

end
end MindFormal.ReceptionExtension
