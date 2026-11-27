import MindFormal.Example.PageReductions.FlatNoise
import MindFormal.Example.PageReductions.FlatQuiet
import MindFormal.Run.RestartedBounds
set_option linter.style.header false

/-! PAGE1 A5's original positive-noise scalar family and complete writer. -/
namespace MindFormal.PageReductions.Fading
noncomputable section
open Set
open scoped NNReal

def parameters (N : ℕ) (a : ActivityParameters) (β ζ μ rate α s : ℝ)
    (hβ : 0 < β) (hβ1 : β < 1) (hζ : 0 < ζ) (hμ : 0 < μ)
    (hrate : 0 < rate) (hα : 0 ≤ α) (hs : 0 < s) : Flat.Parameters N where
  activity := a
  β := β
  focus := ζ
  residue := ζ
  gain := μ
  rate := rate
  saturated := true
  κ := Flat.sumDelivery
  awareness := α
  attention := 2
  action := 2
  outputs := fun _ ↦ true
  pause := fun _ ↦ 1
  noise := fun _ ↦ s
  source := id
  β_pos := hβ
  β_lt_one := hβ1
  focus_pos := hζ
  gain_pos := hμ
  rate_pos := hrate
  awareness_nonneg := hα
  pause_pos := fun _ ↦ by norm_num
  noise_pos := fun _ ↦ hs
  κ_nonnegative := Flat.sumDelivery_nonnegative

variable {N : ℕ}

def writerRate (P : Flat.Parameters N) : ℝ := P.gain*((1-P.β)*N+P.β)
def writerForce (P : Flat.Parameters N) (U : ℝ) : ℝ :=
  P.gain*((1-P.β)*(U+P.focus)+P.β)
def writerEnvelope (P : Flat.Parameters N) (U b t : ℝ) : ℝ :=
  Real.exp (writerRate P*t)*b+
    (writerForce P U/writerRate P)*(Real.exp (writerRate P*t)-1)

theorem writerRate_pos (P : Flat.Parameters N) : 0 < writerRate P := by
  have hb := P.β_pos
  have he : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  exact mul_pos P.gain_pos (by positivity)

theorem writerForce_nonneg (P : Flat.Parameters N) {U : ℝ} (hU : 0 ≤ U) :
    0 ≤ writerForce P U := by
  have hb := P.β_pos
  have he : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hz := P.focus_pos
  have hm := P.gain_pos
  unfold writerForce
  positivity

theorem writerEnvelope_mono (P : Flat.Parameters N) {U b t t' : ℝ}
    (hU : 0 ≤ U) (hb : 0 ≤ b) (htt : t ≤ t') :
    writerEnvelope P U b t ≤ writerEnvelope P U b t' := by
  have hk := (writerRate_pos P).le
  have hf := writerForce_nonneg P hU
  unfold writerEnvelope
  gcongr

/-- Both losses in II are present in the original affine growth bound. -/
theorem writer_bound (P : Flat.Parameters N) (hsat : P.saturated = true)
    (z : MindState (Fin N) 1 Unit Unit) (u q : Fin N → ℝ) {U W : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ U) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (i j : Fin N) :
    |assembledDrift (canonicalPresenceData (Flat.mind P).drift) u q z (.inl (i, j))| ≤
      writerForce P U + writerRate P*W := by
  have hC (k : Fin N) : |(Flat.mind P).drift.presence (mindTrace z k)| ≤ 1 := by
    change |PageFamily.presence P.saturated (mindTrace z k)| ≤ 1
    rw [hsat]
    change |Saturation.ratio (mindTrace z k ())| ≤ 1
    rw [abs_of_nonneg (Saturation.ratio_bounds (hz.2 k ())).1]
    exact (Saturation.ratio_bounds (hz.2 k ())).2.le
  exact (Flat.relation_drift_bound P z u q hz hx hC hW hu hq i j).trans_eq
    (by unfold writerForce writerRate; ring)

end
end MindFormal.PageReductions.Fading
