import MindFormal.Example.A617PaperConsumers.NORReadbackPath
import MindFormal.Example.A617PaperConsumers.NORProbability

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
  (hN : 5 ≤ N) (P : PageBank.Program M n)
  (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (H : ℝ≥0)

/-- The same original run, including the final copying aperture, charged
once per release block. No independence of correctness is assumed. -/
theorem readback_guarantee {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hH : (1 / 100 : ℝ) + (n + 1) * (1 / 5) ≤ H) :
    let s := noiseScale N p
    let hs := noiseScale_pos hN hp hp1
    let E := experiment hN s hs P G hG H
    let A := headerReady hN s hs P G hG H
    let bad := fun k ↦ E.ownExcursion billedRow (fun _ ↦ 1 / 1000)
      (blockClock hN s hs P G hG H k) (1 / 5)
    let Q := fun k ↦ A ∩ prefixEvent (fun j ↦ (bad j)ᶜ) k
    (∀ k < (n + 1), G.μ.real (Q k ∩ bad k) / G.μ.real (Q k) ≤ p) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      G.μ.real good = G.μ.real A * ∏ j ∈ Finset.range (n + 1), G.μ.real (bad j)ᶜ ∧
      (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ (n + 1) ≤ G.μ.real good ∧
      G.μ.real goodᶜ ≤ 1 - (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ (n + 1) ∧
      ∀ ω ∈ good, readbackCorrect hN s hs P G hG H ω H := by
  let v := noiseScale N p
  let hv := noiseScale_pos hN hp hp1
  let E := experiment hN v hv P G hG H
  let A := headerReady hN v hv P G hG H
  let τ := blockClock hN v hv P G hG H
  let bad := fun k ↦ E.ownExcursion billedRow (fun _ ↦ 1 / 1000) (τ k) (1 / 5)
  let Q := fun k ↦ A ∩ prefixEvent (fun j ↦ (bad j)ᶜ) k
  change (∀ k < (n + 1), G.μ.real (Q k ∩ bad k) / G.μ.real (Q k) ≤ p) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      G.μ.real good = G.μ.real A * ∏ j ∈ Finset.range (n + 1), G.μ.real (bad j)ᶜ ∧
      (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ (n + 1) ≤ G.μ.real good ∧
      G.μ.real goodᶜ ≤ 1 - (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ (n + 1) ∧
      ∀ ω ∈ good, readbackCorrect hN v hv P G hG H ω H
  have := G.probability
  let C : ConstantInstanceNoise E.mind := constant_noise hN v
  have hτ k : IsStoppingTime G.filtration (fun ω ↦ ((τ k ω : ℝ≥0) : WithTop ℝ≥0)) :=
    blockClock_stopping hN v hv P G hG H k
  have hlength : (1 / 100 : ℝ≥0) + (n + 1) * (1 / 5) ≤ H := by exact_mod_cast hH
  have hhor k (hk : k < (n + 1)) : ∀ᵐ ω ∂G.μ, τ k ω + 1 / 5 ≤ E.horizon := by
    apply Eventually.of_forall
    intro ω
    change blockClock hN v hv P G hG H k ω + 1 / 5 ≤ H
    rw [ ← blockClock_succ]
    refine (blockClock_bound hN v hv P G hG H (k + 1) ω).trans (le_trans ?_ hlength)
    gcongr
    exact_mod_cast (show k + 1 ≤ (n + 1) by omega)
  have hsep k (_hk : k < (n + 1)) ω : τ k ω + 1 / 5 ≤ τ (k + 1) ω :=
    (blockClock_succ hN v hv P G hG H k ω).symm.le
  have hA : MeasurableSet[(hτ 0).measurableSpace] A := by
    apply (cappedFirstAct_stopping E).measurableSpace_mono (hτ 0) ?_
      _ (headerReady_known hN v hv P G hG H)
    intro ω
    simp only [E, τ, blockClock, releaseBlockClock, Nat.cast_zero, zero_mul, add_zero, le_refl]
  have hprefix := E.ownExcursion_prefix C (fun _ ↦ billedRow) (fun _ _ ↦ 1 / 1000)
    τ hτ (1 / 5) (n + 1) hsep hhor A hA
  have hmeas k (hk : k < (n + 1)) : MeasurableSet (bad k) :=
    E.ownExcursion_measurable C billedRow (fun _ ↦ 1 / 1000) (hτ k) (1 / 5) (hhor k hk)
  have hprice k (hk : k < (n + 1)) : G.μ.real (bad k) ≤ p := by
    have hh := excursion_price hN v hv G hG H E.world (hτ k) (1 / 5)
      (by norm_num) (hhor k hk)
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hh
    rwa [block_bill hN hp hp1] at hh
  constructor
  · intro k hk
    have hh := E.ownExcursion_conditional C billedRow (fun _ ↦ 1 / 1000)
      (fun _ ↦ by norm_num) (hτ k) (1 / 5) (by norm_num) (hhor k hk)
      (hprefix k hk.le).1
    change G.μ.real (Q k ∩ bad k) / G.μ.real (Q k) ≤ ∑ d ∈ Finset.univ.filter
      (fun d : Billed N ↦ (constant_noise hN v).matrix (billedRow d) ≠ 0),
      2 * Real.exp (-((1 / 1000 : ℝ) ^ 2 /
        (2 * loadNormSq ((constant_noise hN v).matrix (billedRow d)) * (1 / 5 : ℝ≥0)))) at hh
    rw [billed_price hN hv] at hh
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hh
    rwa [block_bill hN hp hp1] at hh
  · let good := {ω | E.own.data.toPhysicalNoiseData.Good ω} ∩ Q (n + 1)
    have hgood : MeasurableSet good :=
      ((G.filtration.le 0) _
        (physicalBrownian_good_measurable E.own.data.toPhysicalNoiseData)).inter
        ((hτ (n + 1)).measurableSpace_le _ (hprefix (n + 1) le_rfl).1)
    have he : good =ᵐ[G.μ] Q (n + 1) := by
      filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω
      exact propext (by simp only [good, mem_inter_iff, mem_ofPred_eq, hω, true_and])
    have hprod : G.μ.real good = G.μ.real A * ∏ j ∈ Finset.range (n + 1), G.μ.real (bad j)ᶜ :=
      (measureReal_congr he).trans (hprefix (n + 1) le_rfl).2
    have hmassA : 1 - billCount N * (p / billCount N) ^ 20 ≤ G.μ.real A := by
      have hh := headerReady_mass hN v hv P G hG H
        ((le_add_of_nonneg_right (by positivity)).trans hlength)
      rwa [header_bill hN hp hp1] at hh
    have hprodlo : (1 - p) ^ (n + 1) ≤ ∏ j ∈ Finset.range (n + 1), G.μ.real (bad j)ᶜ := by
      calc
        (1 - p) ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), (1 - p) := by simp
        _ ≤ ∏ j ∈ Finset.range (n + 1), G.μ.real (bad j)ᶜ := by
          apply Finset.prod_le_prod₀
          · intro j _; linarith
          · intro j hj
            have hh := hprice j (Finset.mem_range.mp hj)
            have hc := probReal_add_probReal_compl (μ := G.μ) (hmeas j (Finset.mem_range.mp hj))
            linarith
    have hlow : (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ (n + 1) ≤ G.μ.real good := by
      rw [hprod]
      exact mul_le_mul hmassA hprodlo (pow_nonneg (by linarith) _)
        (measureReal_nonneg)
    refine ⟨good, hgood, hprod, hlow, ?_, ?_⟩
    · have hc := probReal_add_probReal_compl (μ := G.μ) hgood
      linarith
    · intro ω hω
      have hGood := hω.1
      have hready := hω.2.1
      have hnone k (hk : k < (n + 1)) : ω ∉ bad k := by
        have hmem : ∀ m, ω ∈ prefixEvent (fun j ↦ (bad j)ᶜ) m →
            ∀ k < m, ω ∈ (bad k)ᶜ := by
          intro m
          induction m with
          | zero => intro k hk; omega
          | succ m ih =>
            intro hn k hk
            by_cases he : k = m
            · subst k; exact hn.2
            · exact ih hn.1 k (by omega)
        exact hmem (n + 1) hω.2.2 k hk
      apply readback_path hN v hv P G hG H ω H hH hGood hready
      · intro k hk r hr i
        have hh := driver_of_no_excursion hN v hv G hG H E.world hGood (hnone k hk)
          (by simpa only [τ, blockClock_succ, NNReal.coe_add, NNReal.coe_div,
            NNReal.coe_one, NNReal.coe_ofNat] using hr) (.inr i)
        exact hh
      · intro k hk r hr i j
        have hh := driver_of_no_excursion hN v hv G hG H E.world hGood (hnone k hk)
          (by simpa only [τ, blockClock_succ, NNReal.coe_add, NNReal.coe_div,
            NNReal.coe_one, NNReal.coe_ofNat] using hr) (.inl (i, j))
        exact hh

end
end MindFormal.A617PaperConsumers.Moving.NOR
