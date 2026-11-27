import MindFormal.Example.ChoicePreparations.PoolNative

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Pool
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators Topology
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PI6's common-preparation comparison. Both arms retain E's exact
mind, own loading, initial distribution and Brownian ground; only the
sensed-input world changes. The source's complete finite certificate is
allowed to use different enclosures and residual budgets in the two arms.
Every argument below is primitive data or an independently checked
reference/coefficient margin; actual state, scores and winners are derived. -/
theorem common_preparation_gap (E : StateExperiment Ω N n T Λ J)
    (world : Bool → ConstructedWorld E.mind E.ground) (H : ℝ≥0) (hH : H≤E.horizon)
    (s0 : PhysicalState N n T Λ)
    (y : Bool → C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ))
    (force : Bool → ℝ → MindState (Fin N) n T Λ)
    (hf : ∀ m, IntervalIntegrable (force m) volume 0 H)
    (hy : ∀ m, reflectedForcing H.coe_nonneg mindFloor (force m) (hf m) s0.val 0=y m)
    (hy0 : ∀ m, y m ⟨0,le_rfl,H.coe_nonneg⟩=s0.val)
    (stream : Bool → Set Ω) (Gd : Bool → CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Bool → Ω → ℝ → ℝ)
    (failure d0 b L A R clearance : Bool → ℝ)
    (hm : ∀ m, MeasurableSet (stream m))
    (hmass : ∀ m, 1-failure m≤E.ground.μ.real (stream m))
    (hd0 : ∀ m, 0≤d0 m) (hb : ∀ m, 0<b m) (hL : ∀ m, 0≤L m)
    (hA : ∀ m, 0≤A m) (hR : ∀ m, 0≤R m)
    (hstart : ∀ m, ∀ ω ∈ stream m, ‖(E.start.state ω).val-s0.val‖≤d0 m)
    (hmis : ∀ m, ∀ ω ∈ stream m, IntervalIntegrable (mismatch m ω) volume 0 H)
    (hbudget : ∀ m, ∀ ω ∈ stream m, ∀ t : HorizonTime (H:ℝ),
      (∫ s in (0:ℝ)..t,mismatch m ω s)≤A m+R m)
    (hdrift : ∀ m, ∀ ω ∈ stream m, ∀ t : HorizonTime (H:ℝ), ∀ s,
      PhysicalMindState s → ‖s-y m t‖≤clearance m →
      ‖assembledDrift E.mind.drift ((menuExperiment E (world m)).supportHistory ω |>.input t)
        ((menuExperiment E (world m)).supportHistory ω |>.pulse t) s-force m t‖≤
          L m*‖s-y m t‖+mismatch m ω t)
    (hloading : ∀ m, ∀ ω ∈ stream m, ∀ t : HorizonTime (H:ℝ), ∀ s,
      PhysicalMindState s → ‖s-y m t‖≤clearance m → ∀ c,
      (∃ i l, c=.inr (.inr (.inr (i,l)))) ∨
        ∑ j,(E.mind.amplitude (s,((menuExperiment E (world m)).supportHistory ω).input t,
          ((menuExperiment E (world m)).supportHistory ω).pulse t) c j)^2≤(Gd m c)^2)
    (hroom : ∀ m, stateError H (d0 m) (b m) (L m) (A m) (R m)<clearance m)
    (ν : ℝ) (LO refError : Bool → ℝ) (targets : Bool → Fin N → ℝ)
    (needs : Fin N → ℝ) (hν : 0<ν) (hLO : ∀ m, 0≤LO m) (hrefError : ∀ m, 0≤refError m)
    (hread : ∀ m, ∀ t : HorizonTime (H:ℝ), ∀ s : PhysicalState N n T Λ,
      ‖s.val-y m t‖≤clearance m → ∀ i, E.mind.reads.outputs i=true →
      |E.mind.reads.scores false s i-
        (referenceActivity ν (targets m i) 0 t+E.mind.reads.actionBar-needs i)|≤
          LO m*‖s.val-y m t‖+refError m)
    (w : Bool → Fin N) (hw : ∀ m, E.mind.reads.outputs (w m)=true) (hwne : w false≠w true)
    (hne : ∀ m i, E.mind.reads.outputs i=true →
      LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m<needs i)
    (deadline : ∀ m, needs (w m)+(LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m)≤
      referenceActivity ν (targets m (w m)) 0 H)
    (pairs : ∀ m j, j≠w m → E.mind.reads.outputs j=true → 0<targets m j →
      (needs (w m)+(LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m))*targets m j<
        (needs j-(LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m))*targets m (w m)) :
    (∀ m, 1-failureBill H (b m) (Gd m) (failure m)≤E.ground.μ.real
      {ω | ((menuExperiment E (world m)).supportRecord H false 0 ω).2=Sum.inl (w m)}) ∧
    1-failureBill H (b false) (Gd false) (failure false)-
      failureBill H (b true) (Gd true) (failure true)≤
      E.ground.μ.real
        {ω | ((menuExperiment E (world false)).supportRecord H false 0 ω).2=Sum.inl (w false)}-
      E.ground.μ.real
        {ω | ((menuExperiment E (world true)).supportRecord H false 0 ω).2=Sum.inl (w false)} := by
  let := E.ground.probability
  have hp (m : Bool) := native_probability (menuExperiment E (world m)) H hH s0 (y m)
    (force m) (hf m) (hy m) (hy0 m) (stream m) (Gd m) (mismatch m)
    (failure m) (d0 m) (b m) (L m) (A m) (R m) (clearance m)
    (hm m) (hmass m) (hd0 m) (hb m) (hL m) (hA m) (hR m) (hstart m) (hmis m) (hbudget m)
    (hdrift m) (hloading m) (hroom m) ν (LO m) (refError m) (targets m) needs hν
    (hLO m) (hrefError m) (hread m) (w m) (hw m) (hne m) (deadline m) (pairs m)
  refine ⟨hp,?_⟩
  let B := {ω | ((menuExperiment E (world true)).supportRecord H false 0 ω).2=Sum.inl (w true)}
  have hBm : MeasurableSet B := measurableSet_eq_fun
    ((menuExperiment E (world true)).support_record_measurable H false 0).snd measurable_const
  have hsub :
      {ω | ((menuExperiment E (world true)).supportRecord H false 0 ω).2=Sum.inl (w false)}⊆Bᶜ := by
    intro ω hM hH
    exact hwne (Sum.inl.inj (hM.symm.trans hH))
  have hc := probReal_add_probReal_compl (μ := E.ground.μ) hBm
  have hle := measureReal_mono (μ := E.ground.μ) hsub
  have h0 := hp false
  have h1 := hp true
  change 1-failureBill H (b false) (Gd false) (failure false)≤E.ground.μ.real
    {ω | ((menuExperiment E (world false)).supportRecord H false 0 ω).2=Sum.inl (w false)} at h0
  change 1-failureBill H (b true) (Gd true) (failure true)≤E.ground.μ.real B at h1
  linarith

end
end MindFormal.ChoicePreparations.Pool
