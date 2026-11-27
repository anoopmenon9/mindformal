import MindFormal.Chapters.Ch03.Confidence
import MindFormal.Equations.NativeReads
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 03.19 OC13: the SOURCE terminal score clearance and rival clearance,
with computed full-state-to-output error strictly below mu, give first
native choice H by L with probability >=1-failure. All objects are the
constructed objects; initial release is proved zero.
No ordering of nominal crossing times substitutes for these score margins. -/
theorem live_03_19 (C : LiveData Ω N n T Λ J 𝒩) (winner : Fin N) {μ : ℝ}
    (hout : C.data.reads.outputs winner = true) (herr : C.error < μ)
    (OC13winner : C.data.reads.actionBar+μ ≤ C.score winner C.horizon)
    (OC13rivals : ∀ j, j ≠ winner → C.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.horizon : ℝ), C.score j t ≤ C.data.reads.actionBar-μ) :
    C.good ⊆ C.act 0 winner 0 C.horizon ∧
      1-C.control.failure ≤ C.data.μ.real (C.act 0 winner 0 C.horizon) := by
  let m : LiveWindowMargins C winner 0 C.horizon := {
    phase := 0
    phase_nonneg := le_rfl
    phase_lower := le_rfl
    lower_nonneg := le_rfl
    ordered := C.horizon.coe_nonneg
    within := le_rfl
    output := hout
    winner := by linarith
    before := by intro j hj t ht; exact False.elim (not_lt_of_ge ht.1 ht.2)
    rivals := by intro j hn hj t ht; have hh := OC13rivals j hn hj t ht; linarith }
  exact live_first_window C winner m rfl

/-- 03.19 OC1,OC14: the actual weighted value of a candidate at the
declared value horizon, using the same fixed weights for all candidates. -/
def LiveData.utility (C : LiveData Ω N n T Λ J 𝒩) (w : Fin n → ℝ) (τ : T)
    (i : Fin N) (z : Ω) (t : ℝ) : ℝ :=
  ∑ b, w b*(C.data.toPhysicalNoiseData.globalData z).state t (.inr (.inr (.inl (i,b,τ))))

/-- 03.19 OC14: the weighted value of the source's verified reference. -/
def LiveData.referenceUtility (C : LiveData Ω N n T Λ J 𝒩) (w : Fin n → ℝ)
    (τ : T) (i : Fin N) (t : ℝ) : ℝ :=
  ∑ b, w b*C.reference.path.IccExtend C.horizon.coe_nonneg t (.inr (.inr (.inl (i,b,τ))))

/-- 03.19 OC14: coordinate errors from the constructed state corridor
give the weighted value allowance ||w||_1 E_v with E_v=P.error. Weights may
have either sign; the declared value horizon, candidate and time in [0,H]
are arbitrary. No utility-distance conclusion is supplied as a premise. -/
theorem live_utility_error (C : LiveData Ω N n T Λ J 𝒩) (w : Fin n → ℝ) (τ : T)
    (i : Fin N) {z : Ω} (hz : z ∈ C.good) {t : ℝ} (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
    |C.utility w τ i z t-C.referenceUtility w τ i t| ≤ (∑ b, |w b|)*C.control.error := by
  unfold LiveData.utility LiveData.referenceUtility
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ b, |w b*((C.data.toPhysicalNoiseData.globalData z).state t
        (.inr (.inr (.inl (i,b,τ))))-
          C.reference.path.IccExtend C.horizon.coe_nonneg t (.inr (.inr (.inl (i,b,τ)))))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, |w b| * C.control.error := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (C.control.stateTube.distance z hz _ t ht) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- 03.19 OC13--OC14: with the same fixed weights and source reference
utility gap >2||w||_1 E_v throughout the certified interval, the first
native score winner also remains the unique current-value winner there,
jointly with probability >=1-failure. A constant reference value turns this
into OC14's initial gap. The computed P.error is an admissible value bound. -/
theorem live_03_19_value (C : LiveData Ω N n T Λ J 𝒩) (winner : Fin N)
    (w : Fin n → ℝ) (τ : T) {μ : ℝ} (hout : C.data.reads.outputs winner = true)
    (herr : C.error < μ) (OC13winner : C.data.reads.actionBar+μ ≤ C.score winner C.horizon)
    (OC13rivals : ∀ j, j ≠ winner → C.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.horizon : ℝ), C.score j t ≤ C.data.reads.actionBar-μ)
    (OC14 : ∀ j, j ≠ winner → C.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.horizon : ℝ),
      2*(∑ b, |w b|)*C.control.error <
        C.referenceUtility w τ winner t-C.referenceUtility w τ j t) :
    1-C.control.failure ≤ C.data.μ.real {z | z ∈ C.act 0 winner 0 C.horizon ∧
      ∀ j, j ≠ winner → C.data.reads.outputs j = true →
        ∀ t ∈ Icc 0 (C.horizon : ℝ),
        C.utility w τ j z t < C.utility w τ winner z t} := by
  have hw := (live_03_19 C winner hout herr OC13winner OC13rivals).1
  refine (live_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  refine ⟨hw hz,?_⟩
  intro j hj hjout t ht
  have hi := abs_le.mp (live_utility_error C w τ winner hz ht)
  have ho := abs_le.mp (live_utility_error C w τ j hz ht)
  have hg := OC14 j hj hjout t ht
  nlinarith [hi.1,ho.2]

end
end MindFormal
