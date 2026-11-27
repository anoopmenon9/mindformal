import MindFormal.Example.A617Choice.TrainingPairedChoices

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G22, the marked-reset common preparation.

**Takes.** A `ChoicePlan`: the primitive RT1.8 parameters of one two-kind,
unequal-rate, nonconstant-gain mind, with its numerical training and
blank/query certificates (the printed RT1.12–15 tests) for a finite profile
collection; a completed original Brownian ground; a clock source on that
ground whose law is the plan's constructed marked Poisson reset law
(`Clock.law`, an explicit Poisson random measure of reset times carrying
uniform cue marks, adapted to the ground's filtration). For each of two
menus, its offered set and pool load, and the printed deadline and pair
margins of its intended winner.

**Provides.** Both menus' native runs start from zero activity, links,
traces and both value banks and are driven by the same sources and the
same reset stream; almost surely they agree at every time through the
whole training, so the preparation is common and actually acquired, not
supplied. For each menu a measurable certificate event of mass at least
`1 - bill`, on which the profile is acquired, every option's native action
score stays within the certificate's error of the noise-free held
comparison throughout the query, and the intended winner is the actual
next native action. Hence the absolute choice share of each menu's winner
is at least `1 - bill`, every other option's share is at most `bill`, and
the first winner's share differs between the two menus by at least
`1 - bill - bill`.

**Scope.** EQUATIONS' mind: finitely many Brownian sources, activity
reflected at zero only, links and values unbounded; the plan's caps are
numerical certificate caps, not state bounds. Every writer, the native
focus and action clocks, the gain and the strict-past action returns move.
The reset stream is world randomness with its constructed law; no Dynkin
martingale, successful preparation, history, event or winner is assumed.

**Instantiation.** Choose a plan (`choice_plan_exists`, or
`choice_plan_from_recipe`) for the consumer's profile and verify the two
menus' printed margins numerically; `common_preparation` then returns the
whole package on every ground and clock source. -/

namespace MindFormal.A767MarkedReset
noncomputable section
open Set MeasureTheory RetainedClock A617Judgment A617Choice A617Choice.TrainingFamily
  A617Choice.TrainingFamily.General
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ}
  {A σstar Qu δ tol bmin p : ℝ} {query : ℝ≥0}
  (C : ChoicePlan A z b σstar Qu δ tol bmin p query)
  {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (PageFamily.Coord (d + 3))) (hB : CompletedEquationGround B)
  (clock : ClockSource B C.clockRate C.clockLaw)

/-- The printed failure bill of profile `j`'s full finite certificate: the
training, blank and query excursion and occupation prices, clipped at one.
Its query input bound covers every menu of the plan, so each menu's
certificate carries this bill. -/
def bill (j : J) : ℝ := (C.read j).data.failure C.clockRate

theorem bill_lt (j : J) : bill C j < p := C.failure j

/-- The absolute choice share of option `w` in the query with input `u`:
the probability that the next native action after the query opens is `w`,
by the query's deadline. -/
def share (j : J) (u : Fin (d + 3) → ℝ) (hu : 0 ≤ u) (w : Fin d) : ℝ :=
  B.μ.real {ω | C.Wins B hB clock j u hu w ω}

/-- In the menu with pool load `bg` and offered set `offered`, every
option's native action score stays within the certificate's error of the
noise-free held comparison at rest start, rate one, target the menu's
normalized share and requirement the profile's, throughout the query. -/
def ScoresWithin (j : J) (u : Fin (d + 3) → ℝ) (hu : 0 ≤ u) (bg : ℝ)
    (offered : Fin d → Bool) (ω : Ω) : Prop :=
  let G := (C.queryExperiment B hB clock j u hu).supportHistory ω
  let a := (C.horizon : ℝ) + (C.read j).data.blank
  ∀ t ∈ Icc (0 : ℝ) query, ∀ i : Fin d,
    |G.reads.guards false (G.realPath (a + t)) (i.castAdd 3) -
      (held 1 (menuTarget A σstar (z j) bg offered i) t - b j i)| ≤
        (C.read j).data.deterministicError

/-- Two native winners of the same query are the same option. -/
theorem wins_unique (j : J) (u : Fin (d + 3) → ℝ) (hu : 0 ≤ u) {w i : Fin d} {ω : Ω}
    (hw : C.Wins B hB clock j u hu w ω) (hi : C.Wins B hB clock j u hu i ω) : w = i := by
  obtain ⟨t, _, ht⟩ := hw
  obtain ⟨s, _, hs⟩ := hi
  rw [ht] at hs
  have hh := congrArg Prod.snd (Option.some.inj hs)
  exact Fin.ext (by simpa using congrArg Fin.val hh)

/-- One menu's full finite certificate event, re-derived from the
constructed training, blank and query history: the acquired profile, every
option's score within the certificate's error and the literal native
winner. Only the menu's primitive load and its printed numerical margins
are supplied. -/
theorem menu_certificate (hσstar : 0 < σstar) (j : J) (bg : ℝ) (hbg : 0 ≤ bg)
    (offered : Fin d → Bool) (hz : ∀ i, 0 ≤ z j i)
    (hQu : 1 ≤ Qu) (hbgQ : bg / C.recipe.ε ≤ Qu)
    (hbmin : ∀ i, bmin ≤ b j i) (htol : ∀ i, tol ≤ b j i)
    (w : Fin d)
    (hdeadline : b j w + tol < held 1 (menuTarget A σstar (z j) bg offered w) query)
    (hpair : ∀ i, i ≠ w → 0 < menuTarget A σstar (z j) bg offered i →
      (b j w + tol) * menuTarget A σstar (z j) bg offered i <
        (b j i - tol) * menuTarget A σstar (z j) bg offered w) :
    let u := menuInput C.σ σstar C.recipe.ε bg offered
    let hu : 0 ≤ u := fun i ↦
      (menuInput_bounds C.σ_pos hσstar C.recipe.ε_pos hbg hQu hbgQ offered i).1
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - bill C j ≤ B.μ.real good ∧
      ∀ ω ∈ good,
        C.Acquired j ((C.queryExperiment B hB clock j u hu).supportHistory ω) ∧
          ScoresWithin C B hB clock j u hu bg offered ω ∧
          C.Wins B hB clock j u hu w ω := by
  intro ub hub
  let E := C.queryExperiment B hB clock j ub hub
  let S := C.read j
  have hub' (i) : 0 ≤ ub i ∧ ub i ≤ S.data.Uq := by
    rw [C.query_bound j]
    exact menuInput_bounds C.σ_pos hσstar C.recipe.ε_pos hbg hQu hbgQ offered i
  obtain ⟨good, hm, hμ, hg⟩ := read_event S B hB (C.readHorizon j)
    (Training.reset_irreducible C.recipe.q_pos)
    (by simpa only [ChoicePlan.generator, Fintype.card_fin] using
      Training.reset_stationary C.recipe.q C.recipe.q_pos.le (I := Fin d))
    (by simpa only [Fintype.card_fin] using Training.reset_occupancy_sum (I := Fin d))
    C.clockRate C.clockRate_pos C.clock_cap clock C.horizon_pos
    (by simp only [ChoicePlan.readHorizon]; exact le_rfl)
    C.clockCut C.clockCut_gt 0 ub hub'
    (menuInput_primary C.σ σstar C.recipe.ε bg offered)
  refine ⟨good, hm, hμ, ?_⟩
  intro ω hω
  obtain ⟨_, htrain, hp, hin, hn⟩ := hg ω hω
  let G := E.supportHistory ω
  have htarget (i : Fin d) :
      (C.certificate j).target ub (i.castAdd 3) = menuTarget A σstar (z j) bg offered i :=
    C.menu_target hσstar j bg hbg offered hz i
  have he : S.data.deterministicError < tol := C.read_error j
  have hneed (i : Fin (d + 3)) (hi : i.val < d) :
      (C.certificate j).need i = b j ⟨i.val, hi⟩ := C.need j ⟨i.val, hi⟩
  refine ⟨C.acquired_of_error j G htrain, ?_, ?_⟩
  · intro t ht i
    have htt : t ∈ Icc (0 : ℝ) S.data.query := by rw [C.query_eq j]; exact ht
    have hh := continued_deterministic_score S G rfl C.horizon.coe_nonneg hp ub hub' hin
      (fun s hs k ↦ hn s hs (.inr (.inl k))) t htt (i.castAdd 3)
    rw [htarget i, C.need j i] at hh
    rw [native_guard G rfl, ite_eq_left (by simp)]
    exact hh
  · apply continued_native_inner S G rfl rfl rfl C.horizon.coe_nonneg hp
      (by rw [C.blank_eq j]; exact C.blank_gt_one.le)
      (by
        intro i hi
        rw [hneed i hi]
        change (C.read j).data.cleared ((C.read j).data.blank - 1) +
          2 * C.recipe.γ * (C.read j).data.Δv < _
        rw [C.blank_eq j]
        exact (C.eligibility j).trans_le (hbmin _))
      ub hub' hin (fun t ht i ↦ hn t ht (.inr (.inl i)))
      (by intro i hi; rw [hneed i hi]; exact he.trans_le (htol _))
      (w.castAdd 3) (by exact w.isLt)
    · rw [C.need j w, htarget w, C.query_eq j]
      exact (show b j w + S.data.deterministicError < b j w + tol by linarith).trans
        hdeadline
    · intro i hi hid hit
      let k : Fin d := ⟨i.val, hid⟩
      have hki : k.castAdd 3 = i := Fin.ext rfl
      have hkw : k ≠ w := by intro h; apply hi; rw [ ← hki, h]
      rw [ ← hki, htarget k] at hit
      rw [ ← hki, htarget k, htarget w, C.need j k, C.need j w]
      have hm0 := mul_le_mul_of_nonneg_right he.le
        (le_max_right ((if offered k then z j k else 0) /
          (σstar + (∑ l, if offered l then z j l else 0) + bg) - (1 - A)) 0)
      have hm1 := mul_le_mul_of_nonneg_right he.le
        (le_max_right ((if offered w then z j w else 0) /
          (σstar + (∑ l, if offered l then z j l else 0) + bg) - (1 - A)) 0)
      have hh := hpair k hkw hit
      dsimp [menuTarget] at hm0 hm1 hh ⊢
      nlinarith

/-- G22. The marked-reset common preparation for two menus: zero start,
almost-sure agreement through the whole training on the same sources and
reset stream, both certificate events with their bills and their joint
event, and the absolute shares they imply. -/
theorem common_preparation (hσstar : 0 < σstar) (j : J) (bg : Fin 2 → ℝ)
    (hbg : ∀ m, 0 ≤ bg m) (offered : Fin 2 → Fin d → Bool) (hz : ∀ i, 0 ≤ z j i)
    (hQu : 1 ≤ Qu) (hbgQ : ∀ m, bg m / C.recipe.ε ≤ Qu)
    (hbmin : ∀ i, bmin ≤ b j i) (htol : ∀ i, tol ≤ b j i)
    (winner : Fin 2 → Fin d)
    (hdeadline : ∀ m, b j (winner m) + tol <
      held 1 (menuTarget A σstar (z j) (bg m) (offered m) (winner m)) query)
    (hpair : ∀ m i, i ≠ winner m → 0 < menuTarget A σstar (z j) (bg m) (offered m) i →
      (b j (winner m) + tol) * menuTarget A σstar (z j) (bg m) (offered m) i <
        (b j i - tol) * menuTarget A σstar (z j) (bg m) (offered m) (winner m)) :
    let u := fun m ↦ menuInput C.σ σstar C.recipe.ε (bg m) (offered m)
    let hu : ∀ m, 0 ≤ u m := fun m i ↦
      (menuInput_bounds C.σ_pos hσstar C.recipe.ε_pos (hbg m) hQu (hbgQ m) (offered m) i).1
    (∀ m ω, ((C.queryExperiment B hB clock j (u m) (hu m)).supportHistory ω).state 0 = 0) ∧
    (∀ᵐ ω ∂B.μ, ∀ t ∈ Icc (0 : ℝ) C.horizon,
      ((C.queryExperiment B hB clock j (u 0) (hu 0)).supportHistory ω).state t =
        ((C.queryExperiment B hB clock j (u 1) (hu 1)).supportHistory ω).state t) ∧
    (∃ good : Fin 2 → Set Ω, (∀ m, MeasurableSet (good m)) ∧
      (∀ m, 1 - bill C j ≤ B.μ.real (good m)) ∧
      1 - min 1 (bill C j + bill C j) ≤ B.μ.real (good 0 ∩ good 1) ∧
      ∀ m, ∀ ω ∈ good m,
        C.Acquired j ((C.queryExperiment B hB clock j (u m) (hu m)).supportHistory ω) ∧
          ScoresWithin C B hB clock j (u m) (hu m) (bg m) (offered m) ω ∧
          C.Wins B hB clock j (u m) (hu m) (winner m) ω) ∧
    (∀ m, 1 - bill C j ≤ share C B hB clock j (u m) (hu m) (winner m)) ∧
    (∀ m i, i ≠ winner m → share C B hB clock j (u m) (hu m) i ≤ bill C j) ∧
    (winner 0 ≠ winner 1 →
      1 - bill C j - bill C j ≤
        share C B hB clock j (u 0) (hu 0) (winner 0) -
          share C B hB clock j (u 1) (hu 1) (winner 0)) := by
  intro u hu
  let := B.probability
  have hcert (m : Fin 2) := menu_certificate C B hB clock hσstar j (bg m) (hbg m) (offered m)
    hz hQu (hbgQ m) hbmin htol (winner m) (hdeadline m) (hpair m)
  choose good hgm hgμ hgood using hcert
  have hlow (m : Fin 2) : 1 - bill C j ≤ share C B hB clock j (u m) (hu m) (winner m) :=
    (hgμ m).trans (measureReal_mono (fun ω hω ↦ (hgood m ω hω).2.2))
  have hhigh (m : Fin 2) (i : Fin d) (hi : i ≠ winner m) :
      share C B hB clock j (u m) (hu m) i ≤ bill C j := by
    have hsub : {ω | C.Wins B hB clock j (u m) (hu m) i ω} ⊆ (good m)ᶜ := by
      intro ω hω hgω
      exact hi (wins_unique C B hB clock j (u m) (hu m) hω (hgood m ω hgω).2.2)
    have hc := measureReal_compl (μ := B.μ) (hgm m)
    rw [probReal_univ] at hc
    have hh := measureReal_mono (μ := B.μ) hsub
    unfold share
    linarith [hgμ m]
  refine ⟨fun m ω ↦ own_start B C.parameters hB _ _ ω,
    C.query_prefix B hB clock j (u 0) (u 1) (hu 0) (hu 1),
    ⟨good, hgm, hgμ, pair_event_mass B.μ _ _ (hgm 0) (hgm 1) (hgμ 0) (hgμ 1), hgood⟩,
    hlow, hhigh, ?_⟩
  intro hne
  have h1 := hhigh 1 (winner 0) hne
  linarith [hlow 0]

end
end MindFormal.A767MarkedReset
