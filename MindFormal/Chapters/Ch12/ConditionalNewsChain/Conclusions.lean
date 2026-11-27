import MindFormal.Chapters.Ch12.ConditionalNewsChain.Fading
set_option linter.style.header false

/-! Complete output bundles for the five conditional source clauses.
All fields are conclusions proved below, never supplied certificates. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]

structure Snapshot (N n : ℕ) (T Λ : Type*) where
  input : Fin N → ℝ
  pulse : Fin N → ℝ
  state : MindState (Fin N) n T Λ

def Snapshot.support (s : Snapshot N n T Λ) (M : EquationInstance N n T Λ J) : Fin N → ℝ :=
  assembledInputs M.drift s.input s.pulse s.state

structure EndpointClaims (M : EquationInstance N n T Λ J) : Prop where
  positive : ∀ (s s' : Snapshot N n T Λ) (χ pminus pplus : ℝ), 0 < χ → ∀ i,
    mindActivity s.state i = normalizedTarget M.activity.σ M.activity.g (s.support M) i →
    mindActivity s'.state i = normalizedTarget M.activity.σ M.activity.g (s'.support M) i →
    0 ≤ s.support M i / pool M.activity.σ (s.support M) - M.activity.g →
    0 ≤ s'.support M i / pool M.activity.σ (s'.support M) - M.activity.g →
      mindActivity s'.state i / χ - pplus = enteredObstruction M.activity.σ M.activity.g χ
        (s.support M) (s'.support M) i (mindActivity s.state i / χ) pminus pplus ∧
      (mindActivity s'.state i / χ = pplus ↔ enteredObstruction M.activity.σ M.activity.g χ
        (s.support M) (s'.support M) i (mindActivity s.state i / χ) pminus pplus = 0)
  clipped : ∀ (s s' : Snapshot N n T Λ) (χ pplus : ℝ), 0 < χ → ∀ i,
    mindActivity s'.state i = normalizedTarget M.activity.σ M.activity.g (s'.support M) i →
      (mindActivity s'.state i / χ = pplus ↔
        max ((s.support M i + (s'.support M i - s.support M i)) /
          (pool M.activity.σ (s.support M) +
            (pool M.activity.σ (s'.support M) - pool M.activity.σ (s.support M))) -
          M.activity.g) 0 = χ * pplus)
  complete_pool : ∀ s s' : Snapshot N n T Λ,
    pool M.activity.σ (s'.support M) - pool M.activity.σ (s.support M) =
      ∑ i, (s'.support M i - s.support M i)
  complete_raw_input : ∀ (s s' : Snapshot N n T Λ) i,
    let D := fun j ↦ M.drift.drive (s.input j) (s.pulse j) (mindValue s.state j)
    let D' := fun j ↦ M.drift.drive (s'.input j) (s'.pulse j) (mindValue s'.state j)
    let R := fun j ↦ M.drift.residue (mindTrace s.state j)
    let R' := fun j ↦ M.drift.residue (mindTrace s'.state j)
    rawInput D' R' (mindRelation s'.state) (mindActivity s'.state) i -
      rawInput D R (mindRelation s.state) (mindActivity s.state) i =
      D' i - D i + (R' i - R i) +
      ∑ j, ((mindRelation s'.state i j - mindRelation s.state i j) * mindActivity s.state j +
        mindRelation s.state i j * (mindActivity s'.state j - mindActivity s.state j) +
        (mindRelation s'.state i j - mindRelation s.state i j) *
          (mindActivity s'.state j - mindActivity s.state j))

omit [Fintype T] in
theorem endpoint_claims (M : EquationInstance N n T Λ J) : EndpointClaims M := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s s' χ pminus pplus hχ i hm hp ha ha'
    exact full_endpoint_error M s.input s.pulse s'.input s'.pulse s.state s'.state
      χ pminus pplus hχ i hm hp ha ha'
  · intro s s' χ pplus hχ i hp
    exact full_clipped_test M s.input s.pulse s'.input s'.pulse s.state s'.state χ pplus hχ i hp
  · intro s s'
    simp only [pool, Finset.sum_sub_distrib]
    ring
  · intro s s' i
    exact CalibrationScale.recurrent_input_change _ _ _ _ _ _ _ _ i

structure FadingClaims {m : ℕ} (P : HeldParameters m) (U L : ℝ)
    (N n : ℕ) (T Λ : Type*) [Fintype T] [Fintype Λ] : Prop where
  direct : ∀ (ν d : ℝ) (x : ℝ → ℝ), 0 < ν → 0 ≤ d →
    (∀ t ∈ Icc 0 d, HasDerivAt x (ν * (0 - x t)) t) →
      x d = x 0 * Real.exp (-ν * d)
  native_zero : ∀ (G : PhysicalGlobalData N n T Λ) (i : Fin N) (d b : ℝ), 0 ≤ d →
    (∀ t ∈ Icc 0 d, G.target i t = 0) →
    (∀ t ∈ Icc 0 d, |G.driver t.toNNReal (.inr (.inl i))| ≤ b) →
      G.targetConv i d = mindActivity (G.state 0) i * Real.exp (-G.data.activity.ν * d) ∧
      |mindActivity (G.state d) i -
        mindActivity (G.state 0) i * Real.exp (-G.data.activity.ν * d)| ≤ 2 * b
  profile : ∀ (d : ℝ) (a : Fin m) (x y : ℝ → Fin m → ℝ),
    HeldChain P U L d a x y → ‖fun i ↦ y d i - P.S / (m : ℝ)‖ ≤ profileBound P U L d
  fades : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
    ∀ d, D < d → ∀ (a : Fin m) (x y : ℝ → Fin m → ℝ),
      HeldChain P U L d a x y → ‖fun i ↦ y d i - P.S / (m : ℝ)‖ < ε
  logarithmic_margin : ∀ (d μ Lox allowance : ℝ), 0 < Lox → allowance < μ →
    Real.log (fadingAmplitude P U L / ((μ - allowance) / Lox)) /
      (P.ν * (1 - P.χ)) < d → ∀ (a : Fin m) (x y : ℝ → Fin m → ℝ),
      HeldChain P U L d a x y →
        Lox * ‖fun i ↦ y d i - P.S / (m : ℝ)‖ + allowance < μ
  margin : ∀ (reference actual : Fin N → ℝ) (winner : Fin N) (μ perturbation allowance : ℝ),
    (∀ i, i ≠ winner → μ ≤ reference winner - reference i) →
    (∀ i, i ≠ winner → |(actual winner - actual i) - (reference winner - reference i)| ≤
      perturbation + allowance) → perturbation + allowance < μ →
        ∀ i, i ≠ winner → actual i < actual winner

theorem fading_claims {m : ℕ} (P : HeldParameters m) (U L : ℝ)
    (hU : 0 < U) (hL : 0 < L) : FadingClaims P U L N n T Λ := by
  exact ⟨fun _ _ _ hν hd hx ↦ zero_target_reference hν hd hx,
    fun G i _ _ hd hz hn ↦ zero_target_physical G i hd hz hn,
    fun d a x y F ↦ (chain_response P U L d a x y F).maximum_norm,
    fun _ hε ↦ chain_fades P U L hU hL hε,
    fun d μ Lox allowance hLox hroom hd a x y F ↦
      chain_margin_delay P U L d μ Lox allowance hU hL hLox hroom hd a x y F,
    protected_score⟩

end
end MindFormal.ConditionalNewsChain
