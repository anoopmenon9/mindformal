import MindFormal.Chapters.Ch03.Certainty.ValueClearance
set_option linter.style.header false

namespace MindFormal.Certainty
noncomputable section
open Set MeasureTheory ProbabilityTheory AccessibleOutcome
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℝ≥0} {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- 03.19 OC1/OC17: the optimizer chooses a maximum of the SAME native
output menu, with the fixed scalar weights. A choice outside the menu is not
an optimizer choice. -/
def IsOptimizer (outputs : Fin N → Bool) (w : Fin n → T → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) : Prop :=
  outputs i = true ∧ ∀ k, outputs k = true → weightedValue w k s ≤ weightedValue w i s

omit [Fintype Λ] in
/-- 03.19 OC17: strict superiority makes H an optimizer and excludes
every different output from the maximizing set, at the values THEN present. -/
theorem ValueBest.optimizer {outputs : Fin N → Bool} {w : Fin n → T → ℝ}
    {H j : Fin N} {s : MindState (Fin N) n T Λ} (hb : ValueBest outputs w H s)
    (hH : outputs H = true) (hj : j ≠ H) :
    IsOptimizer outputs w s H ∧ ¬IsOptimizer outputs w s j := by
  constructor
  · refine ⟨hH, fun k hk ↦ ?_⟩
    by_cases h : k = H
    · subst k; exact le_rfl
    · exact (hb k hk h).le
  · intro ho
    exact (not_le_of_gt (hb j ho.1 hj)) (ho.2 H hH)

/-- 03.19 OC17: the event of a positive-time finite first native rival
action while H stays uniquely best and the rival is excluded from the
optimizer's maximizing set through that action. -/
def rivalAct (C : ConstantSetting L Ω N n T Λ) (w : Fin n → T → ℝ) (H j : Fin N) :
    Set Ω :=
  {ω | ∃ t ∈ Ioc 0 (L : ℝ), (((C.actual ω).native L false).search 0).event = some (t, j) ∧
    ∀ s ∈ Icc 0 t, ValueBest C.mind.reads.outputs w H ((C.actual ω).state s) ∧
      IsOptimizer C.mind.reads.outputs w ((C.actual ω).state s) H ∧
      ¬IsOptimizer C.mind.reads.outputs w ((C.actual ω).state s) j}

/-- 03.19 OC17: unshifted whole-path survival on every independent
original source coordinate; this is p0, before squaring for the shift price. -/
def p₀ (L : ℝ≥0) (d : ℕ) (r : ℝ) : ℝ :=
  BrownianAbsorption.survivalSeries (BrownianAbsorption.ell (L : ℝ) r) ^ d

/-- 03.19 OC17: identify p0 with the original independent rectangular
Brownian tube and prove it positive, including the source dimension. -/
theorem p₀_spec (C : ConstantSetting L Ω N n T Λ) (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    C.ground.μ.real {ω | ∀ j, ∀ t ≤ L, |C.ground.brownian j t ω| < r} =
      p₀ L (Fintype.card (Noisy N n T)) r ∧
      0 < p₀ L (Fintype.card (Noisy N n T)) r := by
  let := C.ground.probability
  refine ⟨?_, pow_pos (BrownianAbsorption.survivalSeries_pos
    (BrownianAbsorption.ell_pos (by exact_mod_cast hL) hr)) _⟩
  exact BrownianAbsorption.measure_rectangular_eq_series C.ground.isBrownian
    C.ground.joint_independent hL hr

/-- 03.19 OC17: full energy with the source's positive scale ε retained
inside the inverse of εΣ. Every scalar noisy I--III row and both writers in
the full drift occur in this integral. -/
def scaledEnergy (C : ConstantSetting L Ω N n T Λ) {j : Fin N} (P : RisingCorridor C j)
    (ε : ℝ) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) : ℝ :=
  ∫ t in Ioc (0 : ℝ) (L : ℝ), ∑ k,
    (ε⁻¹ * S.symm (noisyProjection (fun c ↦ deriv (fun s ↦ P.corridor.state s c) t -
      quietForcing C.deterministic P.corridor.path t c)) k) ^ 2

/-- 03.19 OC17: compute the entire source energy from the constructed
inverse-loading control, rather than assuming finiteness or dropping ε. -/
theorem scaledEnergy_eq (C : ConstantSetting L Ω N n T Λ) {j : Fin N}
    (P : RisingCorridor C j) {ε : ℝ} (hε : 0 < ε)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (hload : ∀ v, C.loading v = ε • S v) :
    P.corridor.energy C.loading = scaledEnergy C P ε S := by
  unfold Corridor.energy scaledEnergy controlDerivative
  apply integral_congr_ae
  filter_upwards [] with t
  apply Finset.sum_congr rfl
  intro k _
  rw [inverse_scaled C.loading S hε hload]
  rfl

/-- 03.19 OC17: the original translated Brownian tube implies the
actual finite rival action AND the preserved unique optimizer throughout
its prefix. The state radius protection is geometric proposed-path data;
the main OC17 theorem below derives it from the initial strict gaps. -/
theorem tube_rival (C : ConstantSetting L Ω N n T Λ) {j H : Fin N}
    (P : RisingCorridor C j) (w : Fin n → T → ℝ) (hH : C.mind.reads.outputs H = true)
    (hj : j ≠ H)
    (hbest : ∀ t z, ‖z - P.corridor.state t‖ < P.clearance →
      ValueBest C.mind.reads.outputs w H z)
    {r : ℝ} (hr : 0 < r)
    (hc : P.corridor.error C.loading C.inputBound r < P.clearance) :
    C.sourceTube P.corridor P.finiteEnergy r ≤ᵐ[C.ground.μ] rivalAct C w H j := by
  filter_upwards [C.tube_prefix P.corridor P.finiteEnergy hr hc] with ω hω hTube
  obtain ⟨t, ht, he, hclose⟩ := hω hTube
  refine ⟨t, ht, he, ?_⟩
  intro s hs
  have hb := hbest s _ (hclose s hs)
  exact ⟨hb, hb.optimizer hH hj⟩

/-- 03.19 OC17: the exact price p0² exp(-Ef) for the actual native
rival event. The positive p0 and shift density are proved tools, not inputs. -/
theorem rival_price (C : ConstantSetting L Ω N n T Λ) (hL : 0 < L) {j H : Fin N}
    (P : RisingCorridor C j) (w : Fin n → T → ℝ) (hH : C.mind.reads.outputs H = true)
    (hj : j ≠ H)
    (hbest : ∀ t z, ‖z - P.corridor.state t‖ < P.clearance →
      ValueBest C.mind.reads.outputs w H z)
    {ε : ℝ} (hε : 0 < ε) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (hload : ∀ v, C.loading v = ε • S v) {r : ℝ} (hr : 0 < r)
    (hc : P.corridor.error C.loading C.inputBound r < P.clearance) :
    0 < p₀ L (Fintype.card (Noisy N n T)) r ^ 2 * Real.exp (-scaledEnergy C P ε S) ∧
      p₀ L (Fintype.card (Noisy N n T)) r ^ 2 * Real.exp (-scaledEnergy C P ε S) ≤
        C.ground.μ.real (rivalAct C w H j) := by
  let := C.ground.probability
  have hb := DeterministicBrownianShift.Joint.translated_tube_price
    (groundFiltration C.ground) hL (P.corridor.control C.loading P.finiteEnergy) hr
  rw [P.corridor.control_energy, scaledEnergy_eq C P hε S hload] at hb
  have hmono := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (tube_rival C P w hH hj hbest hr hc))
  refine ⟨mul_pos (pow_pos (p₀_spec C hL hr).2 _) (Real.exp_pos _), ?_⟩
  convert hb.trans hmono using 1 <;> first | rfl | simp only [p₀, ← pow_mul, Nat.mul_comm]

/-- 03.19 OC17: derive a finite-energy linear corridor, a preserving
Brownian radius and the exact positive native rival price at constant loading
εΣ. H's advantage is derived from the initial unique weighted maximum.
No actual event inclusion, finite hit, energy or probability is supplied. -/
theorem OC17 (C : ConstantSetting L Ω N n T Λ) (hL : 0 < L) {j H : Fin N}
    (P : RisingCorridor C j) (w : Fin n → T → ℝ) (hH : C.mind.reads.outputs H = true)
    (hj : j ≠ H) (hb : ValueBest C.mind.reads.outputs w H C.start.val)
    {ε : ℝ} (hε : 0 < ε) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (hload : ∀ v, C.loading v = ε • S v) :
    ∃ (R : RisingCorridor C j) (r : ℝ), R.speed = P.speed ∧ 0 < r ∧
      R.corridor.error C.loading C.inputBound r < R.clearance ∧
      0 < p₀ L (Fintype.card (Noisy N n T)) r ∧ R.corridor.energy C.loading = scaledEnergy C R ε S ∧
      0 < p₀ L (Fintype.card (Noisy N n T)) r ^ 2 * Real.exp (-scaledEnergy C R ε S) ∧
      p₀ L (Fintype.card (Noisy N n T)) r ^ 2 * Real.exp (-scaledEnergy C R ε S) ≤
        C.ground.μ.real (rivalAct C w H j) := by
  obtain ⟨R, hspeed, hbest⟩ := P.protected w H hb
  obtain ⟨r, hr, hc⟩ := R.corridor.small_radius C.loading C.inputBound
  exact ⟨R, r, hspeed, hr, hc, (p₀_spec C hL hr).2, scaledEnergy_eq C R hε S hload,
    rival_price C hL R w hH hj hbest hε S hload hr hc⟩

/-- 03.19 OC17: if H also has a source corridor with its named finite
energy, it has its separate positive chance; it is not granted by C2 alone. -/
theorem highest_positive (C : ConstantSetting L Ω N n T Λ) (hL : 0 < L) {H : Fin N}
    (P : Corridor C.deterministic H) (he : P.FiniteEnergy C.loading) :
    0 < C.ground.μ.real (C.firstLabel H) := C.firstLabel_pos hL P he

end
end MindFormal.Certainty
