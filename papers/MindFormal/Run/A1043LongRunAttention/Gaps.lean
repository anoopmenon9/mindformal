/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1043LongRunAttention.Omission
set_option linter.style.header false

/-! Paper 2, long-run attention, (17): every content has arbitrarily long gaps between consecutive
native selections, almost surely. Visits recur after every time (the cover), and stretches of
any length in which another content wins every selection also recur (the omission); a stretch
lies between the last visit before it and the first visit after it. -/

namespace MindFormal.A1043LongRunAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory A1029AttentionTiming
open scoped NNReal ENNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The `k`-th focus event comes no earlier than `kρ`. -/
theorem event_slot_le (G : PhysicalGlobalData N n T Λ) {k : ℕ} {u : ℝ} {l : Fin N}
    (he : G.event true k = some (u, l)) : (k : ℝ) * G.pause true ≤ u :=
  native_event_time_lower (G.native (u.toNNReal : ℝ) true) k u l
    (native_of_event G he (Real.le_coe_toNNReal u))

/-- The time of slot `k` (zero when absent). -/
def slotAt (G : PhysicalGlobalData N n T Λ) (k : ℕ) : ℝ := ((G.event true k).map Prod.fst).getD 0

theorem slotAt_eq (G : PhysicalGlobalData N n T Λ) {k : ℕ} {u : ℝ} {l : Fin N}
    (he : G.event true k = some (u, l)) : slotAt G k = u := by simp [slotAt, he]

/-- **Pathwise gap.** If `i` is selected before `t`, again after `t + H`, and never in
`[t, t + H]`, then two consecutive selections of `i` are more than `H` apart. -/
theorem gap_of_stretch (G : PhysicalGlobalData N n T Λ) {i : Fin N} {t H : ℝ} (hH : 0 ≤ H)
    {k₀ k₃ : ℕ} {u₀ u₃ : ℝ} (h₀ : G.event true k₀ = some (u₀, i)) (hu₀ : u₀ ≤ t)
    (h₃ : G.event true k₃ = some (u₃, i)) (hu₃ : t + H ≤ u₃)
    (hno : ∀ k u, G.event true k = some (u, i) → u ∉ Icc t (t + H)) :
    ∃ k₁ k₂ t₁ t₂, G.event true k₁ = some (t₁, i) ∧ G.event true k₂ = some (t₂, i) ∧ t₁ < t₂ ∧
      H < t₂ - t₁ ∧ ∀ k u, G.event true k = some (u, i) → u ∉ Ioo t₁ t₂ := by
  classical
  have hρ := G.pause_pos true
  have hk_le : ∀ {k u}, G.event true k = some (u, i) → k ≤ ⌊u / G.pause true⌋₊ := by
    intro k u he
    apply Nat.le_floor
    rw [le_div_iff₀ hρ]
    exact event_slot_le G he
  have hpos : ∀ {k u}, G.event true k = some (u, i) → 0 ≤ u := fun he ↦ event_time_nonneg G he
  set P := (Finset.range (⌊t / G.pause true⌋₊ + 1)).filter
    (fun k ↦ ∃ u, G.event true k = some (u, i) ∧ u ≤ t)
  have hPmem : ∀ {k u}, G.event true k = some (u, i) → u ≤ t → k ∈ P := by
    intro k u he hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), u, he, hu⟩
    exact (hk_le he).trans (Nat.floor_le_floor (div_le_div_of_nonneg_right hu hρ.le))
  obtain ⟨k₁, hk₁P, hk₁max⟩ := P.exists_max_image (slotAt G) ⟨k₀, hPmem h₀ hu₀⟩
  obtain ⟨-, t₁, he₁, ht₁⟩ := Finset.mem_filter.mp hk₁P
  set Q := (Finset.range (⌊u₃ / G.pause true⌋₊ + 1)).filter
    (fun k ↦ ∃ u, G.event true k = some (u, i) ∧ t < u ∧ u ≤ u₃)
  have hQmem : ∀ {k u}, G.event true k = some (u, i) → t < u → u ≤ u₃ → k ∈ Q := by
    intro k u he hu hu'
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), u, he, hu, hu'⟩
    exact (hk_le he).trans (Nat.floor_le_floor (div_le_div_of_nonneg_right hu' hρ.le))
  have ht3 : t < u₃ := by
    by_contra h
    exact hno k₃ u₃ h₃ ⟨by linarith, by linarith [not_lt.mp h]⟩
  obtain ⟨k₂, hk₂Q, hk₂min⟩ := Q.exists_min_image (slotAt G) ⟨k₃, hQmem h₃ ht3 le_rfl⟩
  obtain ⟨-, t₂, he₂, ht₂, ht₂'⟩ := Finset.mem_filter.mp hk₂Q
  have ht₁' : t₁ < t := by
    by_contra h
    exact hno k₁ t₁ he₁ ⟨not_lt.mp h, by linarith⟩
  have ht₂'' : t + H < t₂ := by
    by_contra h
    exact hno k₂ t₂ he₂ ⟨ht₂.le, not_lt.mp h⟩
  refine ⟨k₁, k₂, t₁, t₂, he₁, he₂, by linarith, by linarith, fun k u he hu ↦ ?_⟩
  by_cases hut : u ≤ t
  · have := hk₁max k (hPmem he hut)
    rw [slotAt_eq G he, slotAt_eq G he₁] at this
    linarith [hu.1]
  · have := hk₂min k (hQmem he (not_le.mp hut) (by linarith [hu.2]))
    rw [slotAt_eq G he, slotAt_eq G he₂] at this
    linarith [hu.2]

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- **Unbounded gaps, (17).** With at least two contents, almost surely every content has, for
every `D`, two consecutive native selections more than `D` apart. -/
theorem long_gaps (E : AdmittedExperiment Ω N n T Λ J) (F : (Fin n → T → ℝ) → ℝ)
    {Fb : ℝ} (hY : ∀ z, E.mind.reads.attention z = z.val.1 + F z.val.2) (hF : ∀ v, |F v| ≤ Fb)
    (hpos : ∀ i, 0 < loadNormSq (actRow E i))
    (hind : iIndepFun (fun i ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω) E.ground.μ)
    (h2 : 2 ≤ N) (i : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ D : ℝ, ∃ k₁ k₂ t₁ t₂,
      (E.data.toPhysicalNoiseData.globalData ω).event true k₁ = some (t₁, i) ∧
      (E.data.toPhysicalNoiseData.globalData ω).event true k₂ = some (t₂, i) ∧ t₁ < t₂ ∧
      D < t₂ - t₁ ∧ ∀ k u, (E.data.toPhysicalNoiseData.globalData ω).event true k = some (u, i) →
        u ∉ Ioo t₁ t₂ := by
  obtain ⟨j, hji⟩ : ∃ j : Fin N, j ≠ i := by
    by_cases h : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h' ↦ by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' ↦ h (by rw [← h'])⟩
  filter_upwards [cover_recurrence E F hY hF hpos hind, omit_recurrence E F hY hF hpos hind j]
    with ω hrec hom D
  set G := E.data.toPhysicalNoiseData.globalData ω
  obtain ⟨k₀, u₀, h₀, -⟩ := hrec 0 i
  obtain ⟨t, ht, hst⟩ := hom u₀ (max D 0 + 1)
  obtain ⟨k₃, u₃, h₃, hu₃⟩ := hrec (t + (max D 0 + 1)) i
  obtain ⟨k₁, k₂, t₁, t₂, he₁, he₂, hlt, hgap, hno⟩ := gap_of_stretch G
    (by positivity : (0 : ℝ) ≤ max D 0 + 1) h₀ ht h₃ hu₃
    (fun k u he hu ↦ hji.symm (hst k u i he hu))
  exact ⟨k₁, k₂, t₁, t₂, he₁, he₂, hlt, by linarith [le_max_left D 0], hno⟩

end
end MindFormal.A1043LongRunAttention
