import MindFormal.Example.A617PaperConsumers.BankReturn

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0)
  (reverse : Bool) (q : Fin 11) (f : Occupants) (hf : OccupantsAllowed f) (ω : Ω)
local notation "W" => world noise B reverse q f hf
local notation "E" => experimentWorld noise hs B hB H (world noise B reverse q f hf)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld noise hs B hB H (world noise B reverse q f hf)) ω

theorem new_input_before
    (hω : (E).own.data.toPhysicalNoiseData.Good ω) {τ r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) τ) (hr25 : r ≤ 25)
    (hfirst : ∀ k s j, (((G).native 25 false).search k).event = some (s, j) →
      (ready : ℝ) ≤ s → τ ≤ s)
    (i : Fin 32) (hi : 15 ≤ i.val ∧ i.val ≤ 18) : (G).input r i = 0 := by
  rw [input_from_record noise hs B hB H reverse q f hf ω hω r ⟨hr.1, hr25⟩]
  have hn := no_return_before ((G).native 25 false) f
    (fun k s j he hcut ↦ hr.2.trans (hfirst k s j he hcut)) i
  have hh := new_literal_fields reverse q
    (actionPast r (nativeActionHistory ((G).native 25 false))) i hi
  simp only [received, hh.1 r, hh.2.1, hh.2.2, hn, and_false, ite_self, add_zero, ↓reduceIte]

theorem forbidden_input
    (hω : (E).own.data.toPhysicalNoiseData.Good ω) (k : ℕ) (c : Fin 6) {τ : ℝ}
    (he : (((G).native 25 false).search k).event = some (τ, address c))
    (hτ : τ ∈ Ioc (ready : ℝ) ((ready : ℝ) + 1 / 5))
    (hfirst : ∀ m s j, (((G).native 25 false).search m).event = some (s, j) →
      (ready : ℝ) ≤ s → τ ≤ s)
    (i : Fin 32) (hi : 15 ≤ i.val ∧ i.val ≤ 18) (hin : i ∉ f c)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (τ + 1 / 20)) : (G).input r i = 0 := by
  by_cases hbefore : r ≤ τ
  · exact new_input_before noise hs B hB H reverse q f hf ω hω ⟨hr.1, hbefore⟩
      (by norm_num [ready] at hτ; linarith [hτ.2, hr.2]) hfirst i hi
  · rw [actual_return noise hs B hB H reverse q f hf ω hω k c he hτ hfirst
      ⟨lt_of_not_ge hbefore, hr.2⟩ i]
    have hh := new_literal_fields reverse q
      (actionPast r (nativeActionHistory ((G).native 25 false))) i hi
    simp only [hh.2.1, hh.2.2, hin, ↓reduceIte, add_zero]

theorem copied_target
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j,
      |(G).driver s.toNNReal (.inr (.inl j))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j l,
      |(G).driver s.toNNReal (.inl (j, l))| ≤ noiseBudget)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 25) (i : Fin 32) (hu : 1 ≤ (G).input r i) :
    (1 / 40 : ℝ) ≤ (G).target i r := by
  have hc := actual_caps noise hs B hB H reverse q f hf ω hω hx hw r hr
  have he j := input_perturbation noise ((G).state r) ((G).input r) ((G).input r)
    ((G).pulse r) ((G).realPath r).property hc.1 hc.2.2
    ((G).input_nonneg r) ((G).input_nonneg r)
    (fun _ ↦ by simpa using ε_pos.le) ((G).pulse_mem r) j
  have hJ j : |(G).J r j - (G).input r j| ≤ roleRawError 1 relationCap := he j
  have hlo : 1 - roleRawError 1 relationCap ≤ (G).J r i := by
    linarith only [(abs_le.mp (hJ i)).1, hu]
  have hhi j : (G).J r j ≤ 1 + ε + roleRawError 1 relationCap := by
    linarith only [(abs_le.mp (hJ j)).2,
      actual_input_bound noise hs B hB H reverse q f hf ω hω r hr j]
  have hpool : pool 1 ((G).J r) ≤ 1 + 32 * (1 + ε + roleRawError 1 relationCap) := by
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hhi j)
    have hh' : (∑ j, (G).J r j) ≤ 32 * (1 + ε + roleRawError 1 relationCap) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] using hh
    exact add_le_add_right hh' 1
  have hp := pool_pos 1 ((G).J r) (by norm_num) (fun j ↦ (G).data.transform.nonneg _)
  have hdiv : g + 1 / 40 ≤ (G).J r i / pool 1 ((G).J r) := by
    rw [le_div_iff₀ hp]
    have hh := mul_le_mul_of_nonneg_left hpool (show 0 ≤ g + 1 / 40 by norm_num [g])
    have hn : (g + 1 / 40) * (1 + 32 * (1 + ε + roleRawError 1 relationCap)) ≤
        1 - roleRawError 1 relationCap := by
      norm_num [g, ε, roleRawError, relationCap]
    exact hh.trans (hn.trans hlo)
  rw [target_as_normalized noise hs B hB H W ω]
  exact (show (1 / 40 : ℝ) ≤ (G).J r i / pool 1 ((G).J r) - g by
    linarith only [hdiv]).trans (le_max_left _ _)

theorem copied_activity
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j,
      |(G).driver s.toNNReal (.inr (.inl j))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j l,
      |(G).driver s.toNNReal (.inl (j, l))| ≤ noiseBudget)
    (k : ℕ) (c : Fin 6) {τ : ℝ}
    (he : (((G).native 25 false).search k).event = some (τ, address c))
    (hτ : τ ∈ Ioc (ready : ℝ) ((ready : ℝ) + 1 / 5))
    (hfirst : ∀ m s j, (((G).native 25 false).search m).event = some (s, j) →
      (ready : ℝ) ≤ s → τ ≤ s) (i : Fin 32) (hin : i ∈ f c) :
    (1 / 50 : ℝ) < mindActivity ((G).state (τ + 1 / 20)) i := by
  have hτ0 : 0 ≤ τ := ready.coe_nonneg.trans hτ.1.le
  have hlast : τ + 1 / 20 ≤ 25 := by norm_num [ready] at hτ; linarith [hτ.2]
  have hn := ((G).activity_from_bounds i hτ0 (by linarith : τ ≤ τ + 1 / 20)
    (lo := 1 / 40) (hi := 1) (b := 2 * noiseBudget)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [noiseBudget]) (by
      intro r hr
      have hr25 : r ∈ Icc (0 : ℝ) 25 := ⟨hτ0.trans hr.1.le, hr.2.trans hlast⟩
      have hu : 1 ≤ (G).input r i := by
        rw [actual_return noise hs B hB H reverse q f hf ω hω k c he hτ hfirst hr i]
        simp only [hin, ↓reduceIte]
        have hq : 0 ≤ queryVector q i := by unfold queryVector; split_ifs <;> norm_num
        have hb := (feedback_bounds
          (actionPast r (nativeActionHistory ((G).native 25 false))) i).1
        linarith only [hq, hb]
      exact ⟨copied_target noise hs B hB H reverse q f hf ω hω hx hw hr25 i hu,
        ((G).target_bounds i r).2.le.trans (sub_le_self 1
          (by rw [(physical_constants noise hs B hB H W ω).2.2.1]; norm_num [g]))⟩)
    (fun r hr ↦ driver_increment noise hs B hB H W ω
      ⟨hτ0, by linarith⟩ ⟨hτ0.trans hr.1, hr.2.trans hlast⟩ hx i)).1
  rw [(physical_constants noise hs B hB H W ω).1] at hn
  have he : Real.exp (-ν * ((τ + 1 / 20) - τ)) ≤ 1 / (1 + ν / 20) := by
    rw [show - ν * ((τ + 1 / 20) - τ) = -(ν / 20) by ring, Real.exp_neg]
    have hh : 1 + ν / 20 ≤ Real.exp (ν / 20) := by
      linarith only [Real.add_one_le_exp (ν / 20)]
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num [ν] : (0 : ℝ) < 1 + ν / 20) hh
  have hprod := mul_nonneg (((G).realPath τ).property.1 i)
    (Real.exp_pos (-ν * ((τ + 1 / 20) - τ))).le
  change 0 ≤ mindActivity ((G).state τ) i * Real.exp (-ν * ((τ + 1 / 20) - τ)) at hprod
  have he' := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1 / 40)
  have hnum : (1 / 50 : ℝ) < 1 / 40 - (1 / 40) * (1 / (1 + ν / 20)) - 4 * noiseBudget := by
    norm_num [ν, noiseBudget]
  change 1 / 40 + (mindActivity ((G).state τ) i - 1 / 40) *
    Real.exp (-ν * ((τ + 1 / 20) - τ)) - 2 * (2 * noiseBudget) ≤ _ at hn
  rw [sub_mul] at hn
  exact hnum.trans_le (by linarith only [hn, hprod, he'])

theorem forbidden_activity
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j,
      |(G).driver s.toNNReal (.inr (.inl j))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ j l,
      |(G).driver s.toNNReal (.inl (j, l))| ≤ noiseBudget)
    (k : ℕ) (c : Fin 6) {τ : ℝ}
    (he : (((G).native 25 false).search k).event = some (τ, address c))
    (hτ : τ ∈ Ioc (ready : ℝ) ((ready : ℝ) + 1 / 5))
    (hfirst : ∀ m s j, (((G).native 25 false).search m).event = some (s, j) →
      (ready : ℝ) ≤ s → τ ≤ s)
    (i : Fin 32) (hi : 15 ≤ i.val ∧ i.val ≤ 18) (hin : i ∉ f c) :
    mindActivity ((G).state (τ + 1 / 20)) i ≤ quietX := by
  have hτ0 : 0 ≤ τ + 1 / 20 := by linarith [ready.coe_nonneg, hτ.1]
  have hlast : τ + 1 / 20 ≤ 25 := by norm_num [ready] at hτ; linarith [hτ.2]
  let T : ℝ≥0 := (τ + 1 / 20).toNNReal
  have hT : (T : ℝ) = τ + 1 / 20 := Real.coe_toNNReal _ hτ0
  have hc := actual_caps noise hs B hB H reverse q f hf ω hω hx hw
  have hh := quiet_row noise hs B hB H W ω (T := T)
    (by exact_mod_cast (show (T : ℝ) ≤ 25 by rw [hT]; exact hlast)) i
    (fun r hr ↦ by
      have hr' : r ∈ Icc (0 : ℝ) (τ + 1 / 20) := by simpa only [hT] using hr
      rw [forbidden_input noise hs B hB H reverse q f hf ω hω k c he hτ hfirst i hi hin hr']
      exact ε_pos.le)
    (fun r hr ↦ (hc r ⟨hr.1, hr.2.trans (by rw [hT]; exact hlast)⟩).1)
    (fun r hr ↦ (hc r ⟨hr.1, hr.2.trans (by rw [hT]; exact hlast)⟩).2.1)
    (fun r hr ↦ hx r ⟨hr.1, hr.2.trans (by rw [hT]; exact hlast)⟩)
    (fun r hr j ↦ hw r ⟨hr.1, hr.2.trans (by rw [hT]; exact hlast)⟩ i j)
    (τ + 1 / 20) ⟨hτ0, by rw [hT]⟩
  exact hh.2

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
