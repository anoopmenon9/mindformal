import MindFormal.Example.A617PaperConsumers.NORProgram
import MindFormal.Example.A617PaperConsumers.NORNoise
set_option linter.style.header false

/-! CO1.22 on the original stopped excursions of the full moving NOR family. -/
namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
variable (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s) (P : PageBank.Program M n)
  (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (H : ℝ≥0)

local notation "bank" => experiment hN s hs P G hG H

/-- The billed own-excursion complement supplies precisely the original
physical driver bounds used in the pathwise proof, at any random start. -/
theorem driver_of_no_excursion
    (W : ConstructedWorld (mind hN s) G) {τ : Ω → ℝ≥0} {h : ℝ≥0} {ω : Ω}
    (hω : (experimentWorld hN s hs G hG H W).own.data.toPhysicalNoiseData.Good ω)
    (hbad : ω ∉ (experimentWorld hN s hs G hG H W).ownExcursion billedRow (fun _ ↦ 1 / 1000) τ h)
    {r : ℝ} (hr : r ∈ Icc (τ ω : ℝ) (τ ω + h : ℝ≥0)) (d : Billed N) :
    |((experimentWorld hN s hs G hG H W).supportHistory ω).driver r.toNNReal (billedRow d) -
      ((experimentWorld hN s hs G hG H W).supportHistory ω).driver (τ ω) (billedRow d)| ≤ 1 /
        1000 := by
  exact (experimentWorld hN s hs G hG H W).driver_of_no_excursion
    billedRow (fun _ ↦ 1 / 1000) hω hbad hr d

/-- The original selected-row excursion price at any stopping start, for
any constructed world of this bank mind. No value row is charged. -/
theorem excursion_price
    (W : ConstructedWorld (mind hN s) G)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime G.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (h : ℝ≥0) (hh : 0 < h)
    (hhor : ∀ᵐ ω ∂G.μ, τ ω + h ≤ H) :
    G.μ.real ((experimentWorld hN s hs G hG H W).ownExcursion
      billedRow (fun _ ↦ 1 / 1000) τ h) ≤
      billCount N * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * s ^ 2 * h))) := by
  have hb := (experimentWorld hN s hs G hG H W).ownExcursion_probability
    (constant_noise hN s) billedRow (fun _ ↦ 1 / 1000)
    (fun _ ↦ by norm_num) hτ h hh hhor
  change G.μ.real _ ≤ ∑ d ∈ Finset.univ.filter
    (fun d : Billed N ↦ (constant_noise hN s).matrix (billedRow d) ≠ 0),
    2 * Real.exp (-((1 / 1000 : ℝ) ^ 2 /
      (2 * loadNormSq ((constant_noise hN s).matrix (billedRow d)) * h))) at hb
  rwa [billed_price hN hs] at hb

/-- Header success is priced at .01, but the event passed to the product is
the stopped `headerReady`, whose measurability was proved at the native clock. -/
theorem headerReady_mass (hH : (1 / 100 : ℝ≥0) ≤ H) :
    1 - billCount N * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * s ^ 2 * (1 / 100)))) ≤
      G.μ.real (headerReady hN s hs P G hG H) := by
  have := G.probability
  let C := constant_noise hN s
  let bad := (bank).ownExcursion billedRow (fun _ ↦ 1 / 1000) (fun _ ↦ 0) (1 / 100)
  have hτ := isStoppingTime_const G.filtration (0 : ℝ≥0)
  have hhor : ∀ᵐ ω ∂G.μ, (0 : ℝ≥0) + 1 / 100 ≤ (bank).horizon :=
    Eventually.of_forall (fun _ ↦ show (0 : ℝ≥0) + 1 / 100 ≤ H from by
      simpa only [zero_add] using hH)
  have hm : MeasurableSet bad := (bank).ownExcursion_measurable C billedRow
    (fun _ ↦ 1 / 1000) hτ (1 / 100) hhor
  have hb := excursion_price hN s hs G hG H (bank).world hτ (1 / 100)
    (by norm_num) hhor
  change G.μ.real bad ≤
    billCount N * Real.exp (-((1 / 1000 : ℝ) ^ 2 / (2 * s ^ 2 * (1 / 100 : ℝ≥0)))) at hb
  have hmono : G.μ.real badᶜ ≤ G.μ.real (headerReady hN s hs P G hG H) := by
    apply ENNReal.toReal_mono (by finiteness)
    apply measure_mono_ae
    filter_upwards [physicalBrownian_good_ae (bank).own.data.toPhysicalNoiseData]
      with ω hω
    intro hn
    apply headerReady_of_small hN s hs P G hG H ω hω
    · intro r hr i
      have hh := driver_of_no_excursion hN s hs G hG H (bank).world hω hn
        (by simpa using hr) (.inr i)
      change |((bank).supportHistory ω).driver r.toNNReal (billedRow _) -
        ((bank).supportHistory ω).driver 0 (billedRow _)| ≤ 1 / 1000 at hh
      simpa only [billedRow, ((bank).supportHistory ω).driver_zero, Pi.zero_apply, sub_zero]
        using hh
    · intro r hr i j
      have hh := driver_of_no_excursion hN s hs G hG H (bank).world hω hn
        (by simpa using hr) (.inl (i, j))
      change |((bank).supportHistory ω).driver r.toNNReal (billedRow _) -
        ((bank).supportHistory ω).driver 0 (billedRow _)| ≤ 1 / 1000 at hh
      simpa only [billedRow, ((bank).supportHistory ω).driver_zero, Pi.zero_apply, sub_zero]
        using hh
  have hc := probReal_add_probReal_compl (μ := G.μ) hm
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hb
  linarith

/-- PG1.14e for the exact interface, every finite program and every 0<p<1,
on the original own run. The exact product and every conditional bill are retained. The same
measurable event gives all native gate bits and focus events simultaneously. -/
theorem program_guarantee {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) :
    let s := noiseScale N p
    let hs := noiseScale_pos hN hp hp1
    let E := experiment hN s hs P G hG H
    let A := headerReady hN s hs P G hG H
    let bad := fun k ↦ E.ownExcursion billedRow (fun _ ↦ 1 / 1000)
      (blockClock hN s hs P G hG H k) (1 / 5)
    let Q := fun k ↦ A ∩ prefixEvent (fun j ↦ (bad j)ᶜ) k
    (∀ k < n, G.μ.real (Q k ∩ bad k) / G.μ.real (Q k) ≤ p) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      G.μ.real good = G.μ.real A * ∏ j ∈ Finset.range n, G.μ.real (bad j)ᶜ ∧
      (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ n ≤ G.μ.real good ∧
      G.μ.real goodᶜ ≤ 1 - (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ n ∧
      ∀ ω ∈ good, programCorrect hN s hs P G hG H ω H := by
  let v := noiseScale N p
  let hv := noiseScale_pos hN hp hp1
  let E := experiment hN v hv P G hG H
  let A := headerReady hN v hv P G hG H
  let τ := blockClock hN v hv P G hG H
  let bad := fun k ↦ E.ownExcursion billedRow (fun _ ↦ 1 / 1000) (τ k) (1 / 5)
  let Q := fun k ↦ A ∩ prefixEvent (fun j ↦ (bad j)ᶜ) k
  change (∀ k < n, G.μ.real (Q k ∩ bad k) / G.μ.real (Q k) ≤ p) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      G.μ.real good = G.μ.real A * ∏ j ∈ Finset.range n, G.μ.real (bad j)ᶜ ∧
      (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ n ≤ G.μ.real good ∧
      G.μ.real goodᶜ ≤ 1 - (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ n ∧
      ∀ ω ∈ good, programCorrect hN v hv P G hG H ω H
  have := G.probability
  let C : ConstantInstanceNoise E.mind := constant_noise hN v
  have hτ k : IsStoppingTime G.filtration (fun ω ↦ ((τ k ω : ℝ≥0) : WithTop ℝ≥0)) :=
    blockClock_stopping hN v hv P G hG H k
  have hlength : (1 / 100 : ℝ≥0) + n * (1 / 5) ≤ H := by exact_mod_cast hH
  have hhor k (hk : k < n) : ∀ᵐ ω ∂G.μ, τ k ω + 1 / 5 ≤ E.horizon := by
    apply Eventually.of_forall
    intro ω
    change blockClock hN v hv P G hG H k ω + 1 / 5 ≤ H
    rw [ ← blockClock_succ]
    refine (blockClock_bound hN v hv P G hG H (k + 1) ω).trans (le_trans ?_ hlength)
    gcongr
    exact_mod_cast (show k + 1 ≤ n by omega)
  have hsep k (_hk : k < n) ω : τ k ω + 1 / 5 ≤ τ (k + 1) ω :=
    (blockClock_succ hN v hv P G hG H k ω).symm.le
  have hA : MeasurableSet[(hτ 0).measurableSpace] A := by
    apply (cappedFirstAct_stopping E).measurableSpace_mono (hτ 0) ?_
      _ (headerReady_known hN v hv P G hG H)
    intro ω
    simp only [E, τ, blockClock, releaseBlockClock, Nat.cast_zero, zero_mul, add_zero, le_refl]
  have hprefix := E.ownExcursion_prefix C (fun _ ↦ billedRow) (fun _ _ ↦ 1 / 1000)
    τ hτ (1 / 5) n hsep hhor A hA
  have hmeas k (hk : k < n) : MeasurableSet (bad k) :=
    E.ownExcursion_measurable C billedRow (fun _ ↦ 1 / 1000) (hτ k) (1 / 5) (hhor k hk)
  have hprice k (hk : k < n) : G.μ.real (bad k) ≤ p := by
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
  · let good := {ω | E.own.data.toPhysicalNoiseData.Good ω} ∩ Q n
    have hgood : MeasurableSet good :=
      ((G.filtration.le 0) _
        (physicalBrownian_good_measurable E.own.data.toPhysicalNoiseData)).inter
        ((hτ n).measurableSpace_le _ (hprefix n le_rfl).1)
    have he : good =ᵐ[G.μ] Q n := by
      filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω
      exact propext (by simp only [good, mem_inter_iff, mem_ofPred_eq, hω, true_and])
    have hprod : G.μ.real good = G.μ.real A * ∏ j ∈ Finset.range n, G.μ.real (bad j)ᶜ :=
      (measureReal_congr he).trans (hprefix n le_rfl).2
    have hmassA : 1 - billCount N * (p / billCount N) ^ 20 ≤ G.μ.real A := by
      have hh := headerReady_mass hN v hv P G hG H
        ((le_add_of_nonneg_right (by positivity)).trans hlength)
      rwa [header_bill hN hp hp1] at hh
    have hprodlo : (1 - p) ^ n ≤ ∏ j ∈ Finset.range n, G.μ.real (bad j)ᶜ := by
      calc
        (1 - p) ^ n = ∏ _j ∈ Finset.range n, (1 - p) := by simp
        _ ≤ ∏ j ∈ Finset.range n, G.μ.real (bad j)ᶜ := by
          apply Finset.prod_le_prod₀
          · intro j _; linarith
          · intro j hj
            have hh := hprice j (Finset.mem_range.mp hj)
            have hc := probReal_add_probReal_compl (μ := G.μ) (hmeas j (Finset.mem_range.mp hj))
            linarith
    have hlow : (1 - billCount N * (p / billCount N) ^ 20) * (1 - p) ^ n ≤ G.μ.real good := by
      rw [hprod]
      exact mul_le_mul hmassA hprodlo (pow_nonneg (by linarith) _)
        (measureReal_nonneg)
    refine ⟨good, hgood, hprod, hlow, ?_, ?_⟩
    · have hc := probReal_add_probReal_compl (μ := G.μ) hgood
      linarith
    · intro ω hω
      have hGood := hω.1
      have hready := hω.2.1
      have hnone k (hk : k < n) : ω ∉ bad k := by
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
        exact hmem n hω.2.2 k hk
      apply program_path hN v hv P G hG H ω H hH hGood hready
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
