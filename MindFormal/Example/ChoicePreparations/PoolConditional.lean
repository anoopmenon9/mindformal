import MindFormal.Example.ChoicePreparations.PoolComparison
import MindFormal.Example.ChoicePreparations.PoolCrossing

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Pool
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators Topology
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PI6.1 with common retained support and requirement pairs, full pools,
clipping, every other candidate, and the original own loading. -/
theorem conditional_pool_crossing (E : StateExperiment Ω N n T Λ J)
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
    (ν : ℝ) (LO refError : Bool → ℝ) (load : Bool → Fin N → ℝ)
    (hload : ∀ m i, 0≤load m i)
    (needs : Fin N → ℝ) (hν : 0<ν) (hLO : ∀ m, 0≤LO m) (hrefError : ∀ m, 0≤refError m)
    (hread : ∀ m, ∀ t : HorizonTime (H:ℝ), ∀ s : PhysicalState N n T Λ,
      ‖s.val-y m t‖≤clearance m → ∀ i, E.mind.reads.outputs i=true →
      |E.mind.reads.scores false s i-
        (referenceActivity ν (normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) i) 0 t+
          E.mind.reads.actionBar-needs i)|≤
          LO m*‖s.val-y m t‖+refError m)
    (w : Bool → Fin N) (hw : ∀ m, E.mind.reads.outputs (w m)=true) (hwne : w false≠w true)
    (hne : ∀ m i, E.mind.reads.outputs i=true →
      LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m<needs i)
    (deadline : ∀ m, needs (w m)+(LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m)≤
      referenceActivity ν (normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) (w m)) 0 H)
    (zM zH : ℝ) (shared : ∀ m, load m (w false)=zM ∧ load m (w true)=zH)
    (left : 0<normalizedTarget E.mind.activity.σ E.mind.activity.g (load false) (w true) →
      (LO false*stateError H (d0 false) (b false) (L false) (A false) (R false)+refError false)*
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (load false) (w false)+
         normalizedTarget E.mind.activity.σ E.mind.activity.g (load false) (w true))<
      difference (needs (w false)) (needs (w true)) zM zH E.mind.activity.g
        (pool E.mind.activity.σ (load false))/pool E.mind.activity.σ (load false))
    (right : 0<normalizedTarget E.mind.activity.σ E.mind.activity.g (load true) (w false) →
      (LO true*stateError H (d0 true) (b true) (L true) (A true) (R true)+refError true)*
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (load true) (w false)+
         normalizedTarget E.mind.activity.σ E.mind.activity.g (load true) (w true))<
      -(difference (needs (w false)) (needs (w true)) zM zH E.mind.activity.g
        (pool E.mind.activity.σ (load true))/pool E.mind.activity.σ (load true)))
    (other : ∀ m j, j≠w false → j≠w true → E.mind.reads.outputs j=true →
      0<normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) j →
      (needs (w m)+(LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m))*
        normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) j<
      (needs j-(LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m))*
        normalizedTarget E.mind.activity.σ E.mind.activity.g (load m) (w m)) :
    (∀ m, 1-failureBill H (b m) (Gd m) (failure m)≤E.ground.μ.real
      {ω | ((menuExperiment E (world m)).supportRecord H false 0 ω).2=Sum.inl (w m)}) ∧
    1-failureBill H (b false) (Gd false) (failure false)-
      failureBill H (b true) (Gd true) (failure true)≤
      E.ground.μ.real
        {ω | ((menuExperiment E (world false)).supportRecord H false 0 ω).2=Sum.inl (w false)}-
      E.ground.μ.real
        {ω | ((menuExperiment E (world true)).supportRecord H false 0 ω).2=Sum.inl (w false)} := by
  let targets m := normalizedTarget E.mind.activity.σ E.mind.activity.g (load m)
  let e m := LO m*stateError H (d0 m) (b m) (L m) (A m) (R m)+refError m
  have he (m) : 0≤e m := by
    have := hd0 m; have := hb m; have := hL m; have := hA m; have := hR m
    have := hLO m; have := hrefError m
    dsimp [e,stateError]; positivity
  have hP (m) : 0<pool E.mind.activity.σ (load m) :=
    lt_of_lt_of_le E.mind.activity.σ_pos (le_add_of_nonneg_right (Finset.sum_nonneg (by
      intro i _; exact hload m i)))
  have hwinner (m) : 0<targets m (w m) := by
    have hn : 0<needs (w m)+e m := by have := hne m (w m) (hw m); linarith [he m]
    have ht : needs (w m)+e m<targets m (w m) := by
      by_contra h
      exact (not_lt_of_ge (deadline m))
        (unreachable_reference hν hn (le_of_not_gt h) H.coe_nonneg)
    exact hn.trans ht
  have hpairs := full_pairs E.mind.activity.σ E.mind.activity.g load needs (w false)
    (w true) e hP (fun m ↦ by cases m <;> simpa using hwinner _)
    (by simpa only [(shared false).1,(shared false).2] using left)
    (by simpa only [(shared true).1,(shared true).2] using right)
    E.mind.reads.outputs (by intro m; cases m <;> simpa using other _)
  exact common_preparation_gap E world H hH s0 y force hf hy hy0 stream Gd mismatch
    failure d0 b L A R clearance hm hmass hd0 hb hL hA hR hstart hmis hbudget hdrift
    hloading hroom ν LO refError targets needs hν hLO hrefError hread w hw hwne hne
    deadline (by
      intro m
      cases m
      · simpa [e,targets] using hpairs false
      · simpa [e,targets] using hpairs true)

end
end MindFormal.ChoicePreparations.Pool
