import MindFormal.Run.A907OutputSupport.Steering
import MindFormal.Run.A897NativeProbability.RobustWords
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! From steered scores to the literal native word. When activity is bounded
and every value projection stays within a small error of its profile, the
member's actual action record is the word, one label in each window, and then
silence to the horizon. Both native clocks and every writer remain live. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory GroupsWorld A897NativeProbability
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)

omit [Fintype J] in
theorem word_of_steering {c : ℝ} {ℓ : Fin (n a) → V a → ℝ} (hc : 0 ≤ c)
    (hout : ∀ z, (E.observed.member a).reads.output z = c * z.1.1 + ∑ b, ∑ τ, ℓ b τ * z.1.2 b τ)
    {H : ℝ≥0} {m : ℕ} (word : Fin m → Fin (N a))
    (hword : ∀ k, (E.observed.member a).reads.outputs (word k) = true)
    (L U s : Fin m → ℝ) {ρ tr low high δ eps xC : ℝ} (P : Fin (N a) → ℝ)
    (hρ : 0 < ρ) (htr : 0 < tr) (hδ : 0 < δ)
    (hlow : low = (E.observed.member a).reads.actionBar - c * xC - 2)
    (hhigh : high = (E.observed.member a).reads.actionBar + 2)
    (heps1 : eps ≤ δ / 4) (heps2 : eps ≤ 1 / 4)
    (hs0 : ∀ k, tr ≤ s k) (hρpause : 2 * ρ < (E.observed.member a).pause false)
    (hLs : ∀ k, L k < s k) (hsρU : ∀ k, s k + ρ < U k) (hsρH : ∀ k, s k + ρ ≤ H)
    (hsep : ∀ k k', k < k' → s k + (E.observed.member a).pause false < s k')
    {ω : Ω} (hphys : ∀ t, PhysicalMindState (E.observed.path a t ω))
    (hrel : ∀ k : Fin m, (k : ℕ) = 0 → ((E.observed.release a ω false : ℝ≥0) : ℝ) < s k)
    (hmargin : ∀ i, (E.observed.member a).reads.outputs i = true →
      c * mindActivity (E.observed.path a 0 ω) i + P i -
        (E.observed.member a).reads.actionBar ≤ -δ)
    (hxC : ∀ i (t : ℝ≥0), t ≤ H → mindActivity (E.observed.path a t ω) i ≤ xC)
    (hxr : ∀ i (t : ℝ≥0), (t : ℝ) ≤ tr →
      c * mindActivity (E.observed.path a t ω) i ≤
        c * mindActivity (E.observed.path a 0 ω) i + δ / 4)
    (hrep : ∀ (t : ℝ≥0), t ≤ H → ∀ i, |projection ℓ (E.observed.path a t ω) i -
      (P i + profile word s ρ tr low high P i t)| ≤ eps) :
    (∀ k : Fin m, ∃ t ∈ Ioo (L k) (U k),
      (E.observed.records H ω a false).val.val k = (t, Sum.inl (word k))) ∧
    ∀ k, m ≤ k → (E.observed.records H ω a false).val.val k = emptyActionSlot (Fin (N a)) := by
  set r := E.observed
  set pause := (r.member a).pause false
  set thr := (r.member a).reads.actionBar
  have hpause : 0 < pause := r.pause_positive a false
  -- real-time readings of the path
  let x : Fin (N a) → ℝ → ℝ := fun i t ↦ mindActivity (r.path a t.toNNReal ω) i
  let proj : Fin (N a) → ℝ → ℝ := fun i t ↦ projection ℓ (r.path a t.toNNReal ω) i
  have hx0 : ∀ i, x i 0 = mindActivity (r.path a 0 ω) i := fun i ↦ by
    simp only [x, Real.toNNReal_zero]
  have hmono : ∀ k k' : Fin m, k ≤ k' → s k ≤ s k' := by
    intro k k' h
    rcases h.lt_or_eq with h | h
    · linarith [hsep k k' h]
    · rw [h]
  -- the guard at a real time
  have hguard : ∀ t : ℝ, 0 ≤ t → t ≤ H → ∀ j,
      r.nativeGuard H ω a false t j = if (r.member a).reads.outputs j = true then
        c * x j t + proj j t - thr else -1 := by
    intro t ht0 htH j
    rw [nativeGuard_formula E a hout ⟨ht0, htH⟩ (hphys _) j]
    rfl
  have hquiet_at : ∀ t : ℝ, 0 ≤ t → t ≤ H → ∀ j,
      (∀ k, word k = j → t ≤ s k ∨ s k + 2 * ρ ≤ t) → r.nativeGuard H ω a false t j < 0 := by
    intro t ht0 htH j hj
    rw [hguard t ht0 htH j]
    split_ifs with hjo
    · have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
      refine steering_quiet (high := high) word s P x proj j t hρ htr hδ hc hlow heps1 heps2
        (by rw [hx0]; exact hmargin j hjo) ?_ ?_ ?_ hs0 hj
      · exact hxC j t.toNNReal (by rw [← NNReal.coe_le_coe, hcoe]; exact htH)
      · intro htr'
        have := hxr j t.toNNReal (by rw [hcoe]; exact htr')
        rw [hx0]
        exact this
      · have := hrep t.toNNReal (by rw [← NNReal.coe_le_coe, hcoe]; exact htH) j
        rw [hcoe] at this
        exact this
    · norm_num
  -- panel times
  let L' : ℕ → ℝ := fun k ↦ if h : k < m then s ⟨k, h⟩ else 0
  let U' : ℕ → ℝ := fun k ↦ if h : k < m then s ⟨k, h⟩ + ρ else 0
  have hrel0 : (0 : ℝ) ≤ (r.release a ω false : ℝ≥0) := (r.release a ω false).coe_nonneg
  have hcell := native_word_of_panels r H ω a false m word L' U'
    (by
      intro k hk hk0
      subst hk0
      simp only [U', hk, ↓reduceDIte]
      linarith [hrel ⟨0, hk⟩ rfl])
    (by
      intro k hk hk0
      have hk1 : k - 1 < m := by omega
      simp only [U', hk, hk1, ↓reduceDIte]
      have := hsep ⟨k - 1, hk1⟩ ⟨k, hk⟩ (by
        change k - 1 < k
        omega)
      linarith)
    (by
      intro k hk
      simp only [U', hk, ↓reduceDIte]
      exact hsρH ⟨k, hk⟩)
    (by
      intro k hk t ht1 ht2 j
      have hk' : L' k = s ⟨k, hk⟩ := by simp only [L', hk, ↓reduceDIte]
      rw [hk'] at ht2
      have ht0 : 0 ≤ t := by
        refine le_trans ?_ ht1
        unfold panelEntry
        split_ifs with hk0
        · exact hrel0
        · have hk1 : k - 1 < m := by omega
          simp only [L', hk1, ↓reduceDIte]
          linarith [hs0 ⟨k - 1, hk1⟩, htr]
      have htH : t ≤ H := by linarith [hsρH ⟨k, hk⟩]
      refine hquiet_at t ht0 htH j fun k' _ ↦ ?_
      by_cases hkk : k ≤ (k' : ℕ)
      · left
        exact (le_of_lt ht2).trans (hmono ⟨k, hk⟩ k' hkk)
      · right
        push Not at hkk
        have hk0 : k ≠ 0 := by omega
        have hk1 : k - 1 < m := by omega
        unfold panelEntry at ht1
        simp only [hk0, ↓reduceIte, L', hk1, ↓reduceDIte] at ht1
        have h1 := hmono k' ⟨k - 1, hk1⟩ (by
          change (k' : ℕ) ≤ k - 1
          omega)
        linarith)
    (by
      intro k hk
      have hU : U' k = s ⟨k, hk⟩ + ρ := by simp only [U', hk, ↓reduceDIte]
      rw [hU]
      have ht0 : 0 ≤ s ⟨k, hk⟩ + ρ := by linarith [hs0 ⟨k, hk⟩]
      rw [hguard _ ht0 (hsρH ⟨k, hk⟩) _]
      simp only [hword, ↓reduceIte]
      have hcoe : (((s ⟨k, hk⟩ + ρ).toNNReal : ℝ≥0) : ℝ) = s ⟨k, hk⟩ + ρ :=
        Real.coe_toNNReal _ ht0
      have hpk := steering_peak (low := low) word s P x proj ⟨k, hk⟩ hρ htr hc hhigh heps2
        ((hphys _).1 _) (by
          have := hrep (s ⟨k, hk⟩ + ρ).toNNReal (by rw [← NNReal.coe_le_coe, hcoe]; exact hsρH _)
            (word ⟨k, hk⟩)
          rw [hcoe] at this
          exact this) (hs0 _) (by
          intro k' hk' _
          rcases lt_or_gt_of_ne hk' with h | h
          · right
            linarith [hsep k' ⟨k, hk⟩ h]
          · left
            linarith [hsep ⟨k, hk⟩ k' h])
      linarith)
    (by
      intro k hk t ht j hj
      have hk' : L' k = s ⟨k, hk⟩ := by simp only [L', hk, ↓reduceDIte]
      have hU : U' k = s ⟨k, hk⟩ + ρ := by simp only [U', hk, ↓reduceDIte]
      rw [hk', hU] at ht
      have ht0 : 0 ≤ t := by linarith [ht.1, hs0 ⟨k, hk⟩]
      have htH : t ≤ H := ht.2.trans (hsρH _)
      refine hquiet_at t ht0 htH j fun k' hk'j ↦ ?_
      have hne : k' ≠ ⟨k, hk⟩ := fun h ↦ hj (by rw [← hk'j, h])
      rcases lt_or_gt_of_ne hne with h | h
      · right
        linarith [hsep k' ⟨k, hk⟩ h, ht.1]
      · left
        linarith [hsep ⟨k, hk⟩ k' h, ht.2])
    (by
      intro t ht j
      have ht0 : 0 ≤ t := by
        refine le_trans ?_ ht.1
        unfold panelEntry
        split_ifs with hm0
        · exact hrel0
        · have hk1 : m - 1 < m := by omega
          simp only [L', hk1, ↓reduceDIte]
          linarith [hs0 ⟨m - 1, hk1⟩, htr]
      refine hquiet_at t ht0 ht.2 j fun k' _ ↦ ?_
      right
      have hm0 : m ≠ 0 := by
        intro h
        exact absurd k'.2 (by omega)
      have hk1 : m - 1 < m := by omega
      have h1 := ht.1
      unfold panelEntry at h1
      simp only [hm0, ↓reduceIte, L', hk1, ↓reduceDIte] at h1
      have h2 := hmono k' ⟨m - 1, hk1⟩ (by
        change (k' : ℕ) ≤ m - 1
        omega)
      linarith)
  refine ⟨fun k ↦ ?_, hcell.2⟩
  obtain ⟨t, ht, he⟩ := hcell.1 k k.2
  have hk' : L' k = s k := by simp only [L', k.2, ↓reduceDIte]
  have hU : U' k = s k + ρ := by simp only [U', k.2, ↓reduceDIte]
  rw [hk', hU] at ht
  exact ⟨t, ⟨(hLs k).trans_le ht.1, ht.2.trans_lt (hsρU k)⟩, he⟩

end
end MindFormal.A907OutputSupport
