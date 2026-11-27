import MindFormal.Chapters.Ch08.FiniteWitnessReference
import MindFormal.Chapters.Ch08.TemplateErrors
import MindFormal.Chapters.Ch15.EventError
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
-- The finite union and every coordinate/event transfer share the original own-noise events.
set_option maxHeartbeats 2000000 in
-- Elaborate the full finite family and its complete raw application bounds.
/-- VH5.8 for any finite family, through its complete H11 alternative. All
mixed responses and zero/empty acquisitions are included without an identity
response hold. Preparation laws are identified separately and multiply the
conditional read success. Infinite reference limits are never native claims. -/
theorem finite_value_witness_family
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J] {Case : Type*} [Fintype Case]
    (E : (a : Case) → StateExperiment Ω N n T Λ J)
    (H : (a : Case) → ℝ≥0)
    (hH : (a : Case) → (H a) ≤ (E a).horizon)
    (refData : (a : Case) → MindDriftData (Fin N) n T Λ)
    (R : (a : Case) → Ω → LearningReference (refData a) (H a))
    (stream : (a : Case) → Set Ω)
    (allowance loading : (a : Case) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : (a : Case) → Ω → ℝ → ℝ)
    (d0 L delta clearance : (a : Case) → ℝ)
    (h_allowance : (a : Case) → ∀ c, 0 < (allowance a) c)
    (h_stream : (a : Case) → MeasurableSet (stream a))
    (failure : (a : Case) → ℝ)
    (h_mass : (a : Case) → 1-(failure a) ≤ (E a).ground.μ.real (stream a))
    (h_start : (a : Case) → ∀ ω ∈ (stream a), ‖((E a).start.state ω).val-((R a) ω).start.val‖ ≤ (d0 a))
    (h_d0 : (a : Case) → 0 ≤ (d0 a))
    (h_L : (a : Case) → 0 ≤ (L a))
    (h_delta : (a : Case) → 0 ≤ (delta a))
    (h_mismatch : (a : Case) → ∀ ω ∈ (stream a), IntervalIntegrable ((mismatch a) ω) volume 0 (H a))
    (h_budget : (a : Case) → ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), (mismatch a) ω z) ≤ (delta a))
    (h_drift : (a : Case) → ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R a) ω).path t‖ ≤ (clearance a) →
      ‖assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
          (((E a).supportHistory ω).pulse t) s -
        learningForcing (refData a) (H a).coe_nonneg ((R a) ω).input ((R a) ω).mode ((R a) ω).path t‖ ≤
        (L a)*‖s-((R a) ω).path t‖+(mismatch a) ω t)
    (h_loading : (a : Case) → ∀ ω ∈ (stream a), ∀ t : HorizonTime ((H a) : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R a) ω).path t‖ ≤ (clearance a) → ∀ c,
      ∑ j, ((E a).mind.amplitude (s,((E a).supportHistory ω).input t,
        ((E a).supportHistory ω).pulse t) c j)^2 ≤ (loading a) c^2)
    (h_clearance : (a : Case) → 2*((d0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a)) < (clearance a))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hlaw : ∀ a, (E a).ground.μ=μ) :
    let D := (fun a ↦ 2*(d0 a+‖allowance a‖+delta a)*Real.exp (2*L a*H a))
    let bill := (fun a ↦ min 1 (failure a+∑ c ∈ Finset.univ.filter (fun c ↦ loading a c ≠ 0), 2*Real.exp (-(allowance a c^2/(2*loading a c^2*H a)))))
    ∃ good : Set Ω, MeasurableSet good ∧ (∀ a, good ⊆ stream a) ∧
      1-min 1 (∑ a, bill a) ≤ μ.real good ∧
      (∀ ω ∈ good,
        (∀ a, (∀ t : HorizonTime ((H a) : ℝ),
        ‖((E a).supportHistory ω).state t-((R a) ω).path t‖ ≤ (D a) ∧
        (∀ c, |((E a).supportHistory ω).state t c-((R a) ω).path t c| ≤ (D a)) ∧
        (∀ c d, |(((E a).supportHistory ω).state t c-((E a).supportHistory ω).state t d)-
          (((R a) ω).path t c-((R a) ω).path t d)| ≤ 2*(D a)) ∧
        (∀ (F : MindState (Fin N) n T Λ → ℝ) (A : ℝ), 0 ≤ A →
          (∀ s, PhysicalMindState s → ‖s-((R a) ω).path t‖ ≤ (clearance a) →
            |F s-F (((R a) ω).path t)| ≤ A*‖s-((R a) ω).path t‖) →
          |F (((E a).supportHistory ω).state t)-F (((R a) ω).path t)| ≤ A*(D a)) ∧
        (∀ i, mindActivity (((R a) ω).path t) i+(D a) < (E a).mind.reads.awarenessBar →
          ((E a).supportHistory ω).x t i < (E a).mind.reads.awarenessBar) ∧
        (∀ i, (E a).mind.reads.awarenessBar+(D a) ≤ mindActivity (((R a) ω).path t) i →
          (E a).mind.reads.awarenessBar ≤ ((E a).supportHistory ω).x t i) ∧
        ‖assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
          (((E a).supportHistory ω).pulse t) (((E a).supportHistory ω).state t)-
          learningForcing (refData a) (H a).coe_nonneg ((R a) ω).input ((R a) ω).mode ((R a) ω).path t‖ ≤
          (L a)*(D a)+(mismatch a) ω t) ∧
      (∀ t : ℝ≥0, t ≤ (H a) → ∀ c, |((E a).supportHistory ω).driver t c| < (allowance a) c) ∧
      (∀ (c : Bool) (K : ℕ) (guardMod scoreMod : Fin N → ℝ),
        (∀ j, 0 ≤ guardMod j) → (∀ j, 0 ≤ scoreMod j) →
        (∀ t ∈ Icc (0 : ℝ) (H a), ∀ x : PhysicalState N n T Λ,
          ‖x.val-(((R a) ω).realPath t).val‖ ≤ (clearance a) → ∀ j,
          |((E a).supportHistory ω).reads.guards c x j-
            ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j| ≤
            guardMod j*‖x.val-(((R a) ω).realPath t).val‖) →
        (∀ t ∈ Icc (0 : ℝ) (H a), ∀ x : PhysicalState N n T Λ,
          ‖x.val-(((R a) ω).realPath t).val‖ ≤ (clearance a) → ∀ j,
          |((E a).supportHistory ω).reads.scores c x j-
            ((E a).supportHistory ω).reads.scores c (((R a) ω).realPath t) j| ≤
            scoreMod j*‖x.val-(((R a) ω).realPath t).val‖) →
        ∀ (lo hi : ℕ → ℝ) (winner : ℕ → Fin N),
        (∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ (H a)) →
        (∀ k ≤ K, Transactions.windowRelease hi (((E a).supportHistory ω).pause c) k ≤ hi k) →
        (∀ k ≤ K, ∀ t ∈ Ico (Transactions.windowRelease lo (((E a).supportHistory ω).pause c) k) (lo k), ∀ j,
          ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j+guardMod j*(D a) < 0) →
        (∀ k ≤ K, guardMod (winner k)*(D a) ≤
          ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath (hi k)) (winner k)) →
        (∀ k ≤ K, ∀ t ∈ Icc (lo k) (hi k), ∀ j, j ≠ winner k →
          guardMod (winner k)*(D a) ≤ ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) (winner k) ∧
          ((E a).supportHistory ω).reads.scores c (((R a) ω).realPath t) j+scoreMod j*(D a) <
            ((E a).supportHistory ω).reads.scores c (((R a) ω).realPath t) (winner k)-scoreMod (winner k)*(D a)) →
        ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), (E a).supportRecord (H a) c k ω=(t,Sum.inl (winner k))) ∧
      (∀ (c : Bool) (k : ℕ) (guardMod : Fin N → ℝ),
        0 ≤ (((E a).supportHistory ω).native (H a) c).release k →
        (∀ j, 0 ≤ guardMod j) →
        (∀ t ∈ Icc (0 : ℝ) (H a), ∀ x : PhysicalState N n T Λ,
          ‖x.val-(((R a) ω).realPath t).val‖ ≤ (clearance a) → ∀ j,
          |((E a).supportHistory ω).reads.guards c x j-
            ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j| ≤
            guardMod j*‖x.val-(((R a) ω).realPath t).val‖) →
        (∀ t ∈ Icc ((((E a).supportHistory ω).native (H a) c).release k) (H a), ∀ j,
          ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j+guardMod j*(D a) < 0) →
        ((((E a).supportHistory ω).native (H a) c).search k).event=none) ∧
      (∀ (i : Fin N) (l u : ℝ), 0 ≤ l → l ≤ u → u ≤ (H a) →
        mindActivity (((R a) ω).realPath l).val i+(D a) < (E a).mind.reads.awarenessBar →
        (E a).mind.reads.awarenessBar+(D a) ≤ mindActivity (((R a) ω).realPath u).val i →
        ∃ t ∈ Icc l u, ((E a).supportHistory ω).x t i=(E a).mind.reads.awarenessBar)) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) c,
          (D a < |(R a ω).path t c| →
            (0 < ((E a).supportHistory ω).state t c ↔ 0 < (R a ω).path t c) ∧
            (((E a).supportHistory ω).state t c < 0 ↔ (R a ω).path t c < 0)) ∧
          ((R a ω).path t c=0 → ((E a).supportHistory ω).state t c ∈ Icc (-(D a)) (D a))) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) c d,
          2*D a < |(R a ω).path t c-(R a ω).path t d| →
          (0 < ((E a).supportHistory ω).state t c-((E a).supportHistory ω).state t d ↔
            0 < (R a ω).path t c-(R a ω).path t d) ∧
          (((E a).supportHistory ω).state t c-((E a).supportHistory ω).state t d < 0 ↔
            (R a ω).path t c-(R a ω).path t d < 0)) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) (γ : CoordinateIndex (Fin N) n T Λ → ℝ),
          |(∑ c, γ c*((E a).supportHistory ω).state t c)-∑ c, γ c*(R a ω).path t c| ≤
            ∑ c, |γ c| * D a) ∧
        (∀ a b (t : HorizonTime (H a : ℝ)) (u : HorizonTime (H b : ℝ)) c d,
          |(((E a).supportHistory ω).state t c-((E b).supportHistory ω).state u d)-
            ((R a ω).path t c-(R b ω).path u d)| ≤ D a+D b) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) (model : MindState (Fin N) n T Λ)
          (template tail : ℝ), ‖(R a ω).path t-model‖ ≤ template+tail →
          ‖((E a).supportHistory ω).state t-model‖ ≤ D a+template+tail) ∧
        (∀ a (t : HorizonTime (H a : ℝ)) c,
          L a*D a+mismatch a ω t <
            |learningForcing (refData a) (H a).coe_nonneg (R a ω).input (R a ω).mode (R a ω).path t c| →
          (0 < assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
              (((E a).supportHistory ω).pulse t) (((E a).supportHistory ω).state t) c ↔
            0 < learningForcing (refData a) (H a).coe_nonneg (R a ω).input (R a ω).mode (R a ω).path t c) ∧
          (assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
              (((E a).supportHistory ω).pulse t) (((E a).supportHistory ω).state t) c < 0 ↔
            learningForcing (refData a) (H a).coe_nonneg (R a ω).input (R a ω).mode (R a ω).path t c < 0))) ∧
      (∀ (ν : Measure Ω) (seed : Set Ω) (mass : ℝ), 0 ≤ mass →
        (∀ A, MeasurableSet A → ν.real (seed ∩ A)=mass*μ.real A) →
        mass*(1-min 1 (∑ a,bill a)) ≤ ν.real (seed ∩ good)) := by
  intro D bill
  have each (a : Case) :     let D := 2*((d0 a)+‖(allowance a)‖+(delta a))*Real.exp (2*(L a)*(H a))
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ (stream a) ∧
      1-min 1 ((failure a)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading a) c ≠ 0),
        2*Real.exp (-((allowance a) c^2/(2*(loading a) c^2*(H a))))) ≤ (E a).ground.μ.real good ∧
      ∀ ω ∈ good,
      (∀ t : HorizonTime ((H a) : ℝ),
        ‖((E a).supportHistory ω).state t-((R a) ω).path t‖ ≤ D ∧
        (∀ c, |((E a).supportHistory ω).state t c-((R a) ω).path t c| ≤ D) ∧
        (∀ c d, |(((E a).supportHistory ω).state t c-((E a).supportHistory ω).state t d)-
          (((R a) ω).path t c-((R a) ω).path t d)| ≤ 2*D) ∧
        (∀ (F : MindState (Fin N) n T Λ → ℝ) (A : ℝ), 0 ≤ A →
          (∀ s, PhysicalMindState s → ‖s-((R a) ω).path t‖ ≤ (clearance a) →
            |F s-F (((R a) ω).path t)| ≤ A*‖s-((R a) ω).path t‖) →
          |F (((E a).supportHistory ω).state t)-F (((R a) ω).path t)| ≤ A*D) ∧
        (∀ i, mindActivity (((R a) ω).path t) i+D < (E a).mind.reads.awarenessBar →
          ((E a).supportHistory ω).x t i < (E a).mind.reads.awarenessBar) ∧
        (∀ i, (E a).mind.reads.awarenessBar+D ≤ mindActivity (((R a) ω).path t) i →
          (E a).mind.reads.awarenessBar ≤ ((E a).supportHistory ω).x t i) ∧
        ‖assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
          (((E a).supportHistory ω).pulse t) (((E a).supportHistory ω).state t)-
          learningForcing (refData a) (H a).coe_nonneg ((R a) ω).input ((R a) ω).mode ((R a) ω).path t‖ ≤
          (L a)*D+(mismatch a) ω t) ∧
      (∀ t : ℝ≥0, t ≤ (H a) → ∀ c, |((E a).supportHistory ω).driver t c| < (allowance a) c) ∧
      (∀ (c : Bool) (K : ℕ) (guardMod scoreMod : Fin N → ℝ),
        (∀ j, 0 ≤ guardMod j) → (∀ j, 0 ≤ scoreMod j) →
        (∀ t ∈ Icc (0 : ℝ) (H a), ∀ x : PhysicalState N n T Λ,
          ‖x.val-(((R a) ω).realPath t).val‖ ≤ (clearance a) → ∀ j,
          |((E a).supportHistory ω).reads.guards c x j-
            ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j| ≤
            guardMod j*‖x.val-(((R a) ω).realPath t).val‖) →
        (∀ t ∈ Icc (0 : ℝ) (H a), ∀ x : PhysicalState N n T Λ,
          ‖x.val-(((R a) ω).realPath t).val‖ ≤ (clearance a) → ∀ j,
          |((E a).supportHistory ω).reads.scores c x j-
            ((E a).supportHistory ω).reads.scores c (((R a) ω).realPath t) j| ≤
            scoreMod j*‖x.val-(((R a) ω).realPath t).val‖) →
        ∀ (lo hi : ℕ → ℝ) (winner : ℕ → Fin N),
        (∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ (H a)) →
        (∀ k ≤ K, Transactions.windowRelease hi (((E a).supportHistory ω).pause c) k ≤ hi k) →
        (∀ k ≤ K, ∀ t ∈ Ico (Transactions.windowRelease lo (((E a).supportHistory ω).pause c) k) (lo k), ∀ j,
          ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j+guardMod j*D < 0) →
        (∀ k ≤ K, guardMod (winner k)*D ≤
          ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath (hi k)) (winner k)) →
        (∀ k ≤ K, ∀ t ∈ Icc (lo k) (hi k), ∀ j, j ≠ winner k →
          guardMod (winner k)*D ≤ ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) (winner k) ∧
          ((E a).supportHistory ω).reads.scores c (((R a) ω).realPath t) j+scoreMod j*D <
            ((E a).supportHistory ω).reads.scores c (((R a) ω).realPath t) (winner k)-scoreMod (winner k)*D) →
        ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), (E a).supportRecord (H a) c k ω=(t,Sum.inl (winner k))) ∧
      (∀ (c : Bool) (k : ℕ) (guardMod : Fin N → ℝ),
        0 ≤ (((E a).supportHistory ω).native (H a) c).release k →
        (∀ j, 0 ≤ guardMod j) →
        (∀ t ∈ Icc (0 : ℝ) (H a), ∀ x : PhysicalState N n T Λ,
          ‖x.val-(((R a) ω).realPath t).val‖ ≤ (clearance a) → ∀ j,
          |((E a).supportHistory ω).reads.guards c x j-
            ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j| ≤
            guardMod j*‖x.val-(((R a) ω).realPath t).val‖) →
        (∀ t ∈ Icc ((((E a).supportHistory ω).native (H a) c).release k) (H a), ∀ j,
          ((E a).supportHistory ω).reads.guards c (((R a) ω).realPath t) j+guardMod j*D < 0) →
        ((((E a).supportHistory ω).native (H a) c).search k).event=none) ∧
      (∀ (i : Fin N) (l u : ℝ), 0 ≤ l → l ≤ u → u ≤ (H a) →
        mindActivity (((R a) ω).realPath l).val i+D < (E a).mind.reads.awarenessBar →
        (E a).mind.reads.awarenessBar+D ≤ mindActivity (((R a) ω).realPath u).val i →
        ∃ t ∈ Icc l u, ((E a).supportHistory ω).x t i=(E a).mind.reads.awarenessBar) := by
    exact finite_value_witness_reference (E a) (H a) (hH a) (refData := refData a) (R a) (stream a) (allowance a) (loading a) (mismatch a) (d0 := d0 a) (L := L a) (delta := delta a) (clearance := clearance a) (h_allowance a) (h_stream a) (failure := failure a) (h_mass a) (h_start a) (h_d0 a) (h_L a) (h_delta a) (h_mismatch a) (h_budget a) (h_drift a) (h_loading a) (h_clearance a)
  dsimp only at each
  choose event hm hs hp hout using each
  have bad (a : Case) : μ.real (event a)ᶜ ≤ bill a := by
    have hb := hp a
    rw [hlaw a] at hb
    have hc := probReal_add_probReal_compl (μ := μ) (hm a)
    change 1-bill a ≤ μ.real (event a) at hb
    linarith
  obtain ⟨good,hmg,_,hg,hp⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε := 0) (by simp) (fun a ↦ (event a)ᶜ) bill bad
    (Q := fun _ ↦ True) (Filter.Eventually.of_forall fun _ ↦ trivial)
  simp only [zero_add] at hp
  have member (ω : Ω) (hω : ω ∈ good) (a : Case) : ω ∈ event a :=
    not_not.mp ((hg ω hω).2 a)
  refine ⟨good,hmg,(fun a ω hω ↦ hs a (member ω hω a)),hp,?_,?_⟩
  · intro ω hω
    have h (a : Case) := hout a ω (member ω hω a)
    refine ⟨h,?_,?_,?_,?_,?_,?_⟩
    · intro a t c
      refine ⟨fun hm ↦ margin_sign (((h a).1 t).2.1 c) hm,?_⟩
      intro hz
      have hc := (abs_le.mp (((h a).1 t).2.1 c))
      rw [hz,sub_zero] at hc
      exact hc
    · intro a t c d hm
      exact margin_sign (((h a).1 t).2.2.1 c d) hm
    · intro a t γ
      exact finite_contrast_error γ _ _ (fun _ ↦ D a) (((h a).1 t).2.1)
    · intro a b t u c d
      exact Transactions.paired_read_error (((h a).1 t).2.1 c) (((h b).1 u).2.1 d)
    · intro a t model template tail bound
      have hb := (norm_sub_le_norm_sub_add_norm_sub (((E a).supportHistory ω).state t) ((R a ω).path t) model).trans
        (add_le_add (((h a).1 t).1) bound)
      linarith
    · intro a t c hm
      have hd := norm_le_pi_norm
        (assembledDrift (E a).mind.drift (((E a).supportHistory ω).input t)
          (((E a).supportHistory ω).pulse t) (((E a).supportHistory ω).state t)-
         learningForcing (refData a) (H a).coe_nonneg (R a ω).input (R a ω).mode (R a ω).path t) c
      have hb := hd.trans (((h a).1 t).2.2.2.2.2.2)
      simp only [Pi.sub_apply,Real.norm_eq_abs] at hb
      exact margin_sign hb hm
  · intro ν seed mass hmass law
    rw [law good hmg]
    exact mul_le_mul_of_nonneg_left hp hmass

end
end MindFormal
