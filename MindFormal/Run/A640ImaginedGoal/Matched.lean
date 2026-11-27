import MindFormal.Run.A640ImaginedGoal.Family
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

def onlyPulse (i : C) : C → ℝ := fun j ↦ if j = i then 1 else 0

def pulseInputs (d : MindDriftData C n T Λ) (F : (Fin n → T → ℝ) → ℝ)
    (strength : ℝ) (u : C → ℝ) (s : MindState C n T Λ) (i : C) : C → ℝ :=
  assembledInputs (pulseData d F strength) u (onlyPulse i) s

/-- Every instantaneous assertion of MS5.1, with the self-including pool
and the actual transform. Later state changes are not held equal by this type. -/
structure MatchedState (d : MindDriftData C n T Λ) (F : (Fin n → T → ℝ) → ℝ)
    (a b : ℝ) (u : C → ℝ) (s : MindState C n T Λ) (i : C) : Prop where
  direct : (pulseData d F b).drive (u i) 1 (mindValue s i) -
    (pulseData d F a).drive (u i) 1 (mindValue s i) = (b - a) * (1 + F (mindValue s i))
  increment_nonnegative : 0 ≤ pulseInputs d F b u s i i - pulseInputs d F a u s i i
  own_share :
    pulseInputs d F b u s i i / pool d.activity.σ (pulseInputs d F b u s i) -
      pulseInputs d F a u s i i / pool d.activity.σ (pulseInputs d F a u s i) =
      (pulseInputs d F b u s i i - pulseInputs d F a u s i i) *
        (pool d.activity.σ (pulseInputs d F a u s i) - pulseInputs d F a u s i i) /
        (pool d.activity.σ (pulseInputs d F a u s i) *
          pool d.activity.σ (pulseInputs d F b u s i))
  rivals : ∀ j, j ≠ i →
    pulseInputs d F b u s i j / pool d.activity.σ (pulseInputs d F b u s i) -
      pulseInputs d F a u s i j / pool d.activity.σ (pulseInputs d F a u s i) =
      -(pulseInputs d F b u s i i - pulseInputs d F a u s i i) * pulseInputs d F a u s i j /
        (pool d.activity.σ (pulseInputs d F a u s i) *
          pool d.activity.σ (pulseInputs d F b u s i))
  own_target : normalizedTarget d.activity.σ d.activity.g (pulseInputs d F a u s i) i ≤
    normalizedTarget d.activity.σ d.activity.g (pulseInputs d F b u s i) i
  rival_targets : ∀ j, j ≠ i →
    normalizedTarget d.activity.σ d.activity.g (pulseInputs d F b u s i) j ≤
      normalizedTarget d.activity.σ d.activity.g (pulseInputs d F a u s i) j
  writer : ∀ j,
    assembledDrift (pulseData d F b) u (onlyPulse i) s (.inl (i, j)) -
      assembledDrift (pulseData d F a) u (onlyPulse i) s (.inl (i, j)) =
      d.gain (fun t k ↦ |assembledResidual d u s t k|) * (1 - d.β) *
        d.presence (mindTrace s j) * ((b - a) * (1 + F (mindValue s i)))
  other_writers : ∀ j, j ≠ i → ∀ k,
    assembledDrift (pulseData d F b) u (onlyPulse i) s (.inl (j, k)) =
      assembledDrift (pulseData d F a) u (onlyPulse i) s (.inl (j, k))
  values : ∀ j k t,
    assembledDrift (pulseData d F b) u (onlyPulse i) s (.inr (.inr (.inl (j, k, t)))) =
      assembledDrift (pulseData d F a) u (onlyPulse i) s (.inr (.inr (.inl (j, k, t))))
  traces : ∀ j l,
    assembledDrift (pulseData d F b) u (onlyPulse i) s (.inr (.inr (.inr (j, l)))) =
      assembledDrift (pulseData d F a) u (onlyPulse i) s (.inr (.inr (.inr (j, l))))

theorem matched_state (d : MindDriftData C n T Λ) (F : (Fin n → T → ℝ) → ℝ)
    (hF : ∀ v, 0 ≤ F v) {a b : ℝ} (hab : a ≤ b)
    (u : C → ℝ) (s : MindState C n T Λ) (i : C) : MatchedState d F a b u s i := by
  let Z := pulseInputs d F a u s i
  let Z' := pulseInputs d F b u s i
  let P := pool d.activity.σ Z
  let delta := Z' i - Z i
  have hP : 0 < P := pool_pos _ _ d.activity.σ_pos (fun j ↦ d.transform.nonneg _)
  have hd : 0 ≤ delta := transformed_increment d F hF hab u s i
  have he : pool d.activity.σ Z' = P + delta := pool_increment d F a b u s i
  have hi : Z' i = Z i + delta := by dsimp only [delta]; ring
  have hj (j : C) (hji : j ≠ i) : Z' j = Z j := other_input d F a b u s i j hji
  have hZi : Z i ≤ P := by
    have hh : Z i ≤ ∑ j, Z j := Finset.single_le_sum
      (fun j _ ↦ d.transform.nonneg _) (Finset.mem_univ i)
    dsimp only [P, pool]
    linarith [d.activity.σ_pos]
  refine ⟨pulse_increment d F a b _ _, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Z' i / pool d.activity.σ Z' - Z i / P =
      delta * (P - Z i) / (P * pool d.activity.σ Z')
    rw [he, hi]
    exact own_share_increment hP hd
  · intro j hji
    change Z' j / pool d.activity.σ Z' - Z j / P =
      -delta * Z j / (P * pool d.activity.σ Z')
    rw [he, hj j hji]
    exact rival_share_increment hP hd
  · change max (Z i / P - d.activity.g) 0 ≤
      max (Z' i / pool d.activity.σ Z' - d.activity.g) 0
    rw [he, hi]
    exact own_target_mono hP hd hZi
  · intro j hji
    change max (Z' j / pool d.activity.σ Z' - d.activity.g) 0 ≤
      max (Z j / P - d.activity.g) 0
    rw [he, hj j hji]
    exact rival_target_antitone hP hd (d.transform.nonneg _)
  · intro j
    simpa only [onlyPulse, ite_true, mul_one] using matched_writer d F a b u (onlyPulse i) s i j
  · intro j hji k
    have hh := matched_writer d F a b u (onlyPulse i) s j k
    simp only [onlyPulse, hji, ite_false, mul_zero, zero_mul] at hh
    exact sub_eq_zero.mp hh
  · exact fun j k t ↦ matched_value d F a b u (onlyPulse i) s j k t
  · exact fun j l ↦ matched_trace d F a b u (onlyPulse i) s j l

theorem corrective_nonnegative (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (hF : ∀ v, 0 ≤ F v) {a b : ℝ} (hab : a ≤ b)
    (u : C → ℝ) (s : MindState C n T Λ) (i j : C)
    (hgain : 0 ≤ d.gain (fun t k ↦ |assembledResidual d u s t k|))
    (hbeta : d.β ≤ 1) (hC : 0 ≤ d.presence (mindTrace s j)) :
    0 ≤ assembledDrift (pulseData d F b) u (onlyPulse i) s (.inl (i, j)) -
      assembledDrift (pulseData d F a) u (onlyPulse i) s (.inl (i, j)) := by
  rw [(matched_state d F hF hab u s i).writer]
  exact mul_nonneg (mul_nonneg (mul_nonneg hgain (sub_nonneg.mpr hbeta)) hC)
    (mul_nonneg (sub_nonneg.mpr hab) (by linarith [hF (mindValue s i)]))

end
end MindFormal.A640ImaginedGoal
