import MindFormal.Run.A678NativeEncounter.Shift
import MindFormal.Run.A678NativeEncounter.Events

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open CountableScopeRepair OriginalWindows Filter
open scoped NNReal ENNReal BigOperators Topology

variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- Complete moving-writer and probe conclusions. Noise envelopes concern
the actual coordinate differences, including the common-source covariance.
Every probe may begin after a positive training/retention interval. -/
structure MovingWriter (G : SharpPath N n V Λ) : Prop where
  damping : ∀ p m t, 0 ≤ Contrast.damping G p m t
  equation : ∀ p m j t,
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (p, j)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (m, j)) =
      Contrast.forcing G p m j t - Contrast.damping G p m t * Contrast.value G p m j t
  variation : ∀ p m j H, 0 ≤ H → ∀ ξ : ℝ → ℝ, Continuous ξ →
    (∀ t ∈ Icc 0 H, ξ t = G.driver t.toNNReal (.inl (p, j)) -
      G.driver t.toNNReal (.inl (m, j))) →
    Contrast.value G p m j H =
      doseRetention (Contrast.damping G p m) H * Contrast.value G p m j 0 +
      (∫ t in (0 : ℝ)..H, doseKernel (Contrast.damping G p m) H t *
        Contrast.forcing G p m j t) +
      (ξ H - ∫ t in (0 : ℝ)..H, doseKernel (Contrast.damping G p m) H t *
        Contrast.damping G p m t * ξ t)
  lower : ∀ p m j H star b, 0 ≤ H → ∀ ξ : ℝ → ℝ, Continuous ξ →
    (∀ t ∈ Icc 0 H, ξ t = G.driver t.toNNReal (.inl (p, j)) -
      G.driver t.toNNReal (.inl (m, j))) →
    (∀ t ∈ Icc 0 H, Contrast.damping G p m t * star ≤ Contrast.forcing G p m j t) →
    (∀ t ∈ Icc 0 H, |ξ t| ≤ b) →
    doseRetention (Contrast.damping G p m) H * Contrast.value G p m j 0 +
      star * (1 - doseRetention (Contrast.damping G p m) H) - 2 * b ≤
        Contrast.value G p m j H
  upper : ∀ p m j H star b, 0 ≤ H → ∀ ξ : ℝ → ℝ, Continuous ξ →
    (∀ t ∈ Icc 0 H, ξ t = G.driver t.toNNReal (.inl (p, j)) -
      G.driver t.toNNReal (.inl (m, j))) →
    (∀ t ∈ Icc 0 H, Contrast.forcing G p m j t ≤ -Contrast.damping G p m t * star) →
    (∀ t ∈ Icc 0 H, |ξ t| ≤ b) →
    Contrast.value G p m j H ≤
      doseRetention (Contrast.damping G p m) H * Contrast.value G p m j 0 -
        star * (1 - doseRetention (Contrast.damping G p m) H) + 2 * b
  dose : ∀ p m j H star margin b, 0 ≤ H → 0 < star →
    margin + 2 * b < star →
    Real.log (star / (star - margin - 2 * b)) ≤
      ∫ t in (0 : ℝ)..H, Contrast.damping G p m t →
    Contrast.value G p m j 0 = 0 → ∀ ξ : ℝ → ℝ, Continuous ξ →
    (∀ t ∈ Icc 0 H, ξ t = G.driver t.toNNReal (.inl (p, j)) -
      G.driver t.toNNReal (.inl (m, j))) →
    (∀ t ∈ Icc 0 H, Contrast.damping G p m t * star ≤ Contrast.forcing G p m j t) →
    (∀ t ∈ Icc 0 H, |ξ t| ≤ b) → margin ≤ Contrast.value G p m j H
  reverseDose : ∀ p m j H star margin b, 0 ≤ H → 0 < star →
    margin + 2 * b < star →
    Real.log (star / (star - margin - 2 * b)) ≤
      ∫ t in (0 : ℝ)..H, Contrast.damping G p m t →
    Contrast.value G p m j 0 = 0 → ∀ ξ : ℝ → ℝ, Continuous ξ →
    (∀ t ∈ Icc 0 H, ξ t = G.driver t.toNNReal (.inl (p, j)) -
      G.driver t.toNNReal (.inl (m, j))) →
    (∀ t ∈ Icc 0 H, Contrast.forcing G p m j t ≤ -Contrast.damping G p m t * star) →
    (∀ t ∈ Icc 0 H, |ξ t| ≤ b) → Contrast.value G p m j H ≤ -margin
  exposure : ∀ p m H a dose, 0 ≤ H → 0 < a →
    (∀ t ∈ Icc 0 H, a ≤ Contrast.damping G p m t) → dose / a ≤ H →
    dose ≤ ∫ t in (0 : ℝ)..H, Contrast.damping G p m t
  probe : ∀ p m H gap b, 0 ≤ H → ∀ ξ : ℝ → ℝ, Continuous ξ →
    (∀ t ∈ Icc 0 H, ξ t = G.driver t.toNNReal (.inr (.inl p)) -
      G.driver t.toNNReal (.inr (.inl m))) →
    (∀ t ∈ Icc 0 H, 0 < Contrast.x G t p ∧ 0 < Contrast.x G t m) →
    (∀ t ∈ Icc 0 H, gap ≤ G.target p t - G.target m t) →
    (∀ t ∈ Icc 0 H, |ξ t| ≤ b) →
    Real.exp (-G.data.activity.ν * H) * (Contrast.x G 0 p - Contrast.x G 0 m) +
      gap * (1 - Real.exp (-G.data.activity.ν * H)) - 2 * b ≤
        Contrast.x G H p - Contrast.x G H m
  raw : ∀ p m j t,
    corridorRaw G.data (G.input t) (G.pulse t) (G.state t) p -
      corridorRaw G.data (G.input t) (G.pulse t) (G.state t) m =
    Contrast.value G p m j t * Contrast.x G t j +
      (G.data.drive (G.input t p) (G.pulse t p) (mindValue (G.state t) p) -
        G.data.drive (G.input t m) (G.pulse t m) (mindValue (G.state t) m)) +
      (G.data.residue (mindTrace (G.state t) p) - G.data.residue (mindTrace (G.state t) m)) +
      ∑ k ∈ Finset.univ.erase j,
        (Contrast.W G t p k - Contrast.W G t m k) * Contrast.x G t k

theorem moving_writer (G : SharpPath N n V Λ)
    (hr : PhysicalCoefficientRegularity G.data) (hu : Measurable G.input)
    (hd : ∀ p m t, 0 ≤ Contrast.damping G p m t) : MovingWriter G where
  damping := hd
  equation := Contrast.drift G
  variation := fun p m j _ hH ξ hc hi ↦ Contrast.kernel G hr hu p m j hH ξ hc hi
  lower := fun p m j _ _ _ hH ξ hc hi he hn ↦
    Contrast.acquisition G hr hu p m j hH ξ hc hi (fun t _ ↦ hd p m t) he hn
  upper := fun p m j _ _ _ hH ξ hc hi he hn ↦
    Contrast.reversed G hr hu p m j hH ξ hc hi (fun t _ ↦ hd p m t) he hn
  dose := by
    intro p m j H star margin b hH hs hf hdose hz ξ hc hi he hn
    have ha := Contrast.acquisition G hr hu p m j hH ξ hc hi
      (fun t _ ↦ hd p m t) he hn
    have hb := Contrast.sufficient_dose hs hf hdose
    rw [hz, mul_zero, zero_add] at ha
    exact hb.trans ha
  reverseDose := by
    intro p m j H star margin b hH hs hf hdose hz ξ hc hi he hn
    have ha := Contrast.reversed G hr hu p m j hH ξ hc hi
      (fun t _ ↦ hd p m t) he hn
    have hb := Contrast.sufficient_dose hs hf hdose
    rw [hz, mul_zero, zero_sub] at ha
    change Contrast.value G p m j H ≤
      -(star * (1 - Real.exp (-∫ t in (0 : ℝ)..H, Contrast.damping G p m t))) + 2 * b at ha
    linarith
  exposure := by
    intro p m H a dose hH ha hl ht
    have hint := intervalIntegral.integral_mono_on hH intervalIntegrable_const
      (Contrast.damping_integrable G hr hu p m hH) hl
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    have hb := (div_le_iff₀ ha).mp ht
    nlinarith
  probe := fun p m _ _ _ hH ξ hc hi ho ht hn ↦
    Contrast.probe G p m hH ξ hc hi ho ht hn
  raw := Contrast.raw_contrast G

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def Identifies (a : A) (ω : Ω) (G : SharpPath (N a) (n a) (V a) (Λ a)) : Prop :=
  G.data = (E.observed.member a).drift ∧
  (∀ t, G.state t = E.observed.path a t.toNNReal ω) ∧
  (∀ t, G.input t = E.observed.input t.toNNReal ω a) ∧
  (∀ t, G.pulse t = E.observed.rawMode t.toNNReal ω a) ∧
  (∀ t c, G.driver t c = CompleteProjection.coordinateInnovation E a c t ω)

/-- Training, retention and probing use the same unmodified native path.
The arbitrary cut S shifts coefficients and original innovations together. -/
theorem native_moving_writer (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (S H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ G : SharpPath (N a) (n a) (V a) (Λ a),
      Identifies E a ω G ∧ MovingWriter (shiftPath G S) ∧
      ∀ c, ∃ ξ : ℝ → ℝ, Continuous ξ ∧ ∀ t ∈ Icc 0 (H : ℝ),
        ξ t = (shiftPath G S).driver t.toNNReal c := by
  filter_upwards [native_contrast E floor a (S + H),
    floor_representation E floor a (S + H)] with ω hG hrep
  obtain ⟨G, hd, hs, hu, hq, hi, hr, hm, hpos, _⟩ := hG
  obtain ⟨_, w, _, hw, _, _⟩ := hrep
  refine ⟨G, ⟨hd, hs, hu, hq, hi⟩, moving_writer (shiftPath G S) hr
    (hm.comp (by fun_prop)) (fun p m t ↦ hpos p m (t + S)), ?_⟩
  intro c
  let ξ : ℝ → ℝ := fun t ↦ w.IccExtend (S + H).coe_nonneg (t + S) c -
    w.IccExtend (S + H).coe_nonneg S c
  refine ⟨ξ, by unfold ξ; fun_prop, ?_⟩
  intro t ht
  have hts : t + S ∈ Icc 0 ((S + H : ℝ≥0) : ℝ) :=
    ⟨add_nonneg ht.1 S.coe_nonneg, by exact_mod_cast (by linarith [ht.2] :
      t + (S : ℝ) ≤ (S : ℝ) + H)⟩
  have hS : (S : ℝ) ∈ Icc 0 ((S + H : ℝ≥0) : ℝ) :=
    ⟨S.coe_nonneg, by simp⟩
  have ht' : (⟨t + S, hts.1⟩ : ℝ≥0) = t.toNNReal + S := by
    ext
    change t + S = (t.toNNReal : ℝ) + S
    rw [Real.coe_toNNReal _ ht.1]
  change ξ t = G.driver (t.toNNReal + S) c - G.driver S c
  dsimp only [ξ]
  simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hts,
    Set.IccExtend_of_mem _ _ hS]
  rw [hi, hi, hw, hw, ht']
  rfl

end
end MindFormal.A678NativeEncounter
