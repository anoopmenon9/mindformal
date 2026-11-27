import MindFormal.Chapters.Ch16.A753ReadRepairs.NativeArms
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.38's SD23–SD25 on the 25.7 controller's own runs: every participant's certificate priced by
SD24, one amplitude chosen before the run, and the payment gaps carried through the arms'
certified events, the cost bill and the scaled total deliveries. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory MindFormal.A705SupportPrograms MindFormal.A705SupportPrograms.Page
open scoped NNReal

/-- A beauty-contest participant: text `q0` at address `C`, run for `N` transitions. -/
def beautyPart (q0 : Fin 9) (N : ℕ) : TextPart beautyMachine :=
  ⟨beautyText q0, N, 2, by decide, beautyRecord q0 N, beautyRecord q0 N, rfl⟩

/-- A centipede participant: text `q0` at address `C`, run for `N` transitions. -/
def centipedePart (q0 : CState) (N : ℕ) : TextPart centipedeMachine :=
  ⟨centipedeText q0, N, 2, by decide, centipedeRecord q0 N, centipedeRecord q0 N, rfl⟩

/-- SD25's ranking from the two arms' transfers. -/
theorem arms_ranking {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pay₁ pay₀ : Ω → ℝ) {R ref₁ ref₀ ε₁ ε₀ : ℝ}
    (t₁ : |∫ ω, pay₁ ω ∂μ - ref₁| ≤ R * ε₁) (t₀ : |∫ ω, pay₀ ω ∂μ - ref₀| ≤ R * ε₀) :
    (∀ Λ : ℝ, 0 < Λ → ∀ cost₁ cost₀ : Ω → ℝ,
      Λ * (ref₁ - ref₀ - R * (ε₁ + ε₀)) - (∫ ω, cost₁ ω ∂μ - ∫ ω, cost₀ ω ∂μ) ≤
        (Λ * ∫ ω, pay₁ ω ∂μ - ∫ ω, cost₁ ω ∂μ) - (Λ * ∫ ω, pay₀ ω ∂μ - ∫ ω, cost₀ ω ∂μ)) ∧
    (∀ Λ : ℝ, 0 < Λ → ∀ (cost₁ cost₀ D₁ D₀ : Ω → ℝ) (B : ℝ), Measurable D₁ → Measurable D₀ →
      (∀ ω, |D₁ ω| ≤ B) → (∀ ω, |D₀ ω| ≤ B) → R * (ε₁ + ε₀) < ref₁ - ref₀ →
      (2 * B + |∫ ω, cost₁ ω ∂μ - ∫ ω, cost₀ ω ∂μ|) / (ref₁ - ref₀ - R * (ε₁ + ε₀)) < Λ →
      Λ * ∫ ω, pay₀ ω ∂μ + ∫ ω, D₀ ω ∂μ - ∫ ω, cost₀ ω ∂μ <
        Λ * ∫ ω, pay₁ ω ∂μ + ∫ ω, D₁ ω ∂μ - ∫ ω, cost₁ ω ∂μ) := by
  have hgap : ref₁ - ref₀ - R * (ε₁ + ε₀) ≤ ∫ ω, pay₁ ω ∂μ - ∫ ω, pay₀ ω ∂μ := by
    have a₁ := (abs_le.mp t₁).1
    have a₀ := (abs_le.mp t₀).2
    linarith
  refine ⟨fun Λ hΛ cost₁ cost₀ ↦ ?_, fun Λ hΛ cost₁ cost₀ D₁ D₀ B _ _ hB₁ hB₀ hpos hΛbig ↦ ?_⟩
  · have := mul_le_mul_of_nonneg_left hgap hΛ.le
    linarith
  · have hd₁ : -B ≤ ∫ ω, D₁ ω ∂μ := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (C := B)
        (Filter.Eventually.of_forall fun ω ↦ (show ‖D₁ ω‖ ≤ B by rw [Real.norm_eq_abs]; exact hB₁ ω))
      rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
      exact (abs_le.mp this).1
    have hd₀ : ∫ ω, D₀ ω ∂μ ≤ B := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (C := B)
        (Filter.Eventually.of_forall fun ω ↦ (show ‖D₀ ω‖ ≤ B by rw [Real.norm_eq_abs]; exact hB₀ ω))
      rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
      exact (abs_le.mp this).2
    have hbig : 2 * B + |∫ ω, cost₁ ω ∂μ - ∫ ω, cost₀ ω ∂μ| < Λ * (ref₁ - ref₀ - R * (ε₁ + ε₀)) := by
      rwa [div_lt_iff₀ (by linarith)] at hΛbig
    have hΔ := le_abs_self (∫ ω, cost₁ ω ∂μ - ∫ ω, cost₀ ω ∂μ)
    have := mul_le_mul_of_nonneg_left hgap hΛ.le
    linarith

/-- 19.38, clause 5 (SD23–SD25): the payment gaps survive the complete native run, its noise and
the computation-cost bill. Every participant is a run of 25.7's PG3.1 controller (SD23: three
contents, all sensed, primary and acting, moving surprise gain, two learned value elements with
rates 1 and 2, native IV focus and V acts, eighteen independent innovations of one amplitude `ς`
chosen before the whole run, activity reflected at zero only, links and values unbounded, zero
start), taught an address by 25.7's lesson whose record holds a prepared text (`TextPart`); its
submitted symbol is decoded from its own native record. Grounds share the law `μ`; no independence
across participants is assumed. With `SD24(n) = 24e^{-10⁻¹⁸/(3ς²)} + 24n·e^{-10⁻⁶/(.4ς²)}` (the
twelve activity/relation innovations through `H_prep = 1.5` with budget `10⁻⁹`, then their restarted
`.2` blocks with budget `.001`) and `amp(n, ε) = min{10⁻⁹/√(3 log(96/ε)), .001/√(.4 log(96 max{1,n}/ε))}`:
(choice of noise) for every finite gate count `n` and `0 < ε < 1`, `amp(n, ε) > 0` and at every
`ς ≤ amp(n, ε)` every participant with at most `n` gates has `SD24 ≤ ε/2`. (SD24, SD25) For any two
arms of native participants on one machine (any finite numbers, texts, transitions and addresses,
each participant's gate calendar inside the horizon `H ≥ 1.5`) and payments of the arms'
submitted symbols with range `[0, R]`: each arm `e` has a certified event of failure at most
`ε_e = Σ SD24(gates)` over its participants, on which every submitted symbol is its text's
reference symbol; the arm's expected payment is within `Rε_e` of the reference payment; for every
`Λ > 0` and processing charges, the native advantage of arm 1 is at least
`Λ{Δ - R(ε₁+ε₀)} - ΔC` (`Δ` the reference gap, `ΔC` the expected charge difference); and for total
signed deliveries `D_e` with `|D_e| ≤ B`, whenever `R(ε₁+ε₀) < Δ` and
`Λ > (2B + |ΔC|)/(Δ - R(ε₁+ε₀))`, arm 1's total exceeds arm 0's. (The source's gaps) The beauty
contest at `N = 3`, `γ = 2/3` (payment `35² - L`, range 1225): at every `ς ≤ amp(4L, 1/1500)`,
each of the three participants is charged at most `.001/3`, each arm at most `.001`, and the simple
arm (copy `20`, one circuit) beats the zero-equilibrium arm (four circuits testing `(1-γ)z = 0`) by at
least `2800/81 - 2.45 = 52031/1620 > 32.11` in expected game payment. The centipede (range 6): at
every `ς ≤ amp(4L', 1/1000)`, each of the two participants at most `.0005`, each arm at most
`.001`, and against the partner's pass-then-take plan each unit gap of SD22 survives:
pass-both beats backward-induction first take, and pass-then-take beats pass-both, each by at
least `1 - .012 = .988`. Supplied steps: none. -/
@[clause "19.38" 5]
theorem result_19_38_5_L753 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ς : ℝ) (hς : 0 < ς) (H : ℝ≥0) (hH1 : (3 / 2 : ℝ≥0) ≤ H) :
    let sd24 : ℕ → ℝ := fun n ↦ 24 * Real.exp (-(1 / 10 ^ 18) / (3 * ς ^ 2)) +
      24 * n * Real.exp (-(1 / 10 ^ 6) / (2 / 5 * ς ^ 2))
    let amp : ℕ → ℝ → ℝ := fun n ε ↦ min ((1 / 10 ^ 9) / Real.sqrt (3 * Real.log (96 / ε)))
      ((1 / 1000) / Real.sqrt (2 / 5 * Real.log (96 * max 1 (n : ℝ) / ε)))
    (∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 → 0 < amp n ε ∧ (ς ≤ amp n ε → ∀ m ≤ n, sd24 m ≤ ε / 2)) ∧
    (∀ {Q Γ : Type} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ] [MeasurableSpace Γ]
        [MeasurableSingletonClass Γ] (M : Machine Q Γ) {P₁ P₀ : ℕ}
        (part₁ : Fin P₁ → TextPart M) (part₀ : Fin P₀ → TextPart M)
        (G₁ : Fin P₁ → EquationGround Ω (PageFamily.Coord 3))
        (G₀ : Fin P₀ → EquationGround Ω (PageFamily.Coord 3))
        (hG₁ : ∀ a, CompletedEquationGround (G₁ a)) (hG₀ : ∀ a, CompletedEquationGround (G₀ a)),
        (∀ a, (G₁ a).μ = μ) → (∀ a, (G₀ a).μ = μ) →
        (∀ a, tDead + ((part₁ a).gates : ℝ) * (1 / 5) ≤ H) →
        (∀ a, tDead + ((part₀ a).gates : ℝ) * (1 / 5) ≤ H) →
      ∀ (f₁ : (Fin P₁ → Γ) → ℝ) (f₀ : (Fin P₀ → Γ) → ℝ) (R : ℝ),
        (∀ w, f₁ w ∈ Icc 0 R) → (∀ w, f₀ w ∈ Icc 0 R) →
        let pay₁ : Ω → ℝ := fun ω ↦ f₁ (fun a ↦ (part₁ a).word ς hς (G₁ a) (hG₁ a) H ω)
        let pay₀ : Ω → ℝ := fun ω ↦ f₀ (fun a ↦ (part₀ a).word ς hς (G₀ a) (hG₀ a) H ω)
        let ref₁ : ℝ := f₁ (fun a ↦ (part₁ a).ref)
        let ref₀ : ℝ := f₀ (fun a ↦ (part₀ a).ref)
        let ε₁ : ℝ := ∑ a, sd24 (part₁ a).gates
        let ε₀ : ℝ := ∑ a, sd24 (part₀ a).gates
        (∃ cert : Set Ω, μ.real certᶜ ≤ ε₁ ∧
          ∀ ω ∈ cert, ∀ a, (part₁ a).word ς hς (G₁ a) (hG₁ a) H ω = (part₁ a).ref) ∧
        (∃ cert : Set Ω, μ.real certᶜ ≤ ε₀ ∧
          ∀ ω ∈ cert, ∀ a, (part₀ a).word ς hς (G₀ a) (hG₀ a) H ω = (part₀ a).ref) ∧
        |∫ ω, pay₁ ω ∂μ - ref₁| ≤ R * ε₁ ∧ |∫ ω, pay₀ ω ∂μ - ref₀| ≤ R * ε₀ ∧
        (∀ Λ : ℝ, 0 < Λ → ∀ cost₁ cost₀ : Ω → ℝ,
          Λ * (ref₁ - ref₀ - R * (ε₁ + ε₀)) - (∫ ω, cost₁ ω ∂μ - ∫ ω, cost₀ ω ∂μ) ≤
            (Λ * ∫ ω, pay₁ ω ∂μ - ∫ ω, cost₁ ω ∂μ) - (Λ * ∫ ω, pay₀ ω ∂μ - ∫ ω, cost₀ ω ∂μ)) ∧
        (∀ Λ : ℝ, 0 < Λ → ∀ (cost₁ cost₀ D₁ D₀ : Ω → ℝ) (B : ℝ), Measurable D₁ → Measurable D₀ →
          (∀ ω, |D₁ ω| ≤ B) → (∀ ω, |D₀ ω| ≤ B) → R * (ε₁ + ε₀) < ref₁ - ref₀ →
          (2 * B + |∫ ω, cost₁ ω ∂μ - ∫ ω, cost₀ ω ∂μ|) / (ref₁ - ref₀ - R * (ε₁ + ε₀)) < Λ →
          Λ * ∫ ω, pay₀ ω ∂μ + ∫ ω, D₀ ω ∂μ - ∫ ω, cost₀ ω ∂μ <
            Λ * ∫ ω, pay₁ ω ∂μ + ∫ ω, D₁ ω ∂μ - ∫ ω, cost₁ ω ∂μ)) ∧
    (∀ (Gb : Fin 3 → EquationGround Ω (PageFamily.Coord 3)) (hGb : ∀ a, CompletedEquationGround (Gb a)),
      (∀ a, (Gb a).μ = μ) →
      tDead + ((4 * beautyMachine.program.length : ℕ) : ℝ) * (1 / 5) ≤ H →
      ς ≤ amp (4 * beautyMachine.program.length) (1 / 1500) →
      let bpay (q0 : Fin 9) (N : ℕ) (ω : Ω) : ℝ :=
        beautyPay ((beautyPart q0 N).word ς hς (Gb 0) (hGb 0) H ω)
          ((beautyPart 6 2).word ς hς (Gb 1) (hGb 1) H ω) ((beautyPart 6 2).word ς hς (Gb 2) (hGb 2) H ω)
      (∀ N ≤ 4, sd24 (beautyPart 3 N).gates ≤ 1 / 1000 / 3 ∧ sd24 (beautyPart 6 N).gates ≤ 1 / 1000 / 3) ∧
      sd24 (beautyPart 3 4).gates + 2 * sd24 (beautyPart 6 2).gates ≤ 1 / 1000 ∧
      sd24 (beautyPart 6 1).gates + 2 * sd24 (beautyPart 6 2).gates ≤ 1 / 1000 ∧
      beautyPay 0 1 1 = 1225 - 6400 / 81 ∧ beautyPay 1 1 1 = 1225 - 400 / 9 ∧
      (2800 / 81 : ℝ) - 1225 * (1 / 1000 + 1 / 1000) = 52031 / 1620 ∧ (3211 / 100 : ℝ) < 52031 / 1620 ∧
      52031 / 1620 ≤ ∫ ω, bpay 6 1 ω ∂μ - ∫ ω, bpay 3 4 ω ∂μ) ∧
    (∀ (Gc : Fin 2 → EquationGround Ω (PageFamily.Coord 3)) (hGc : ∀ a, CompletedEquationGround (Gc a)),
      (∀ a, (Gc a).μ = μ) →
      tDead + ((4 * centipedeMachine.program.length : ℕ) : ℝ) * (1 / 5) ≤ H →
      ς ≤ amp (4 * centipedeMachine.program.length) (1 / 1000) →
      let cpay (q0 : CState) (N : ℕ) (ω : Ω) : ℝ :=
        centipedeFocal ((centipedePart q0 N).word ς hς (Gc 0) (hGc 0) H ω).1
          ((centipedePart q0 N).word ς hς (Gc 0) (hGc 0) H ω).2
          ((centipedePart (.inr (.inl (true, false))) 2).word ς hς (Gc 1) (hGc 1) H ω).1
          ((centipedePart (.inr (.inl (true, false))) 2).word ς hς (Gc 1) (hGc 1) H ω).2
      sd24 (centipedePart (.inl (4, 4)) 4).gates + sd24 (centipedePart (.inr (.inl (true, false))) 2).gates ≤ 1 / 1000 ∧
      sd24 (centipedePart (.inr (.inl (true, true))) 1).gates + sd24 (centipedePart (.inr (.inl (true, false))) 2).gates ≤ 1 / 1000 ∧
      sd24 (centipedePart (.inr (.inl (true, false))) 1).gates + sd24 (centipedePart (.inr (.inl (true, false))) 2).gates ≤ 1 / 1000 ∧
      centipedeFocal false false true false = 2 ∧ centipedeFocal true true true false = 3 ∧
      centipedeFocal true false true false = 4 ∧ (1 : ℝ) - 6 * (1 / 1000 + 1 / 1000) = 988 / 1000 ∧
      988 / 1000 ≤ ∫ ω, cpay (.inr (.inl (true, true))) 1 ω ∂μ - ∫ ω, cpay (.inl (4, 4)) 4 ω ∂μ ∧
      988 / 1000 ≤ ∫ ω, cpay (.inr (.inl (true, false))) 1 ω ∂μ -
        ∫ ω, cpay (.inr (.inl (true, true))) 1 ω ∂μ) := by
  intro sd24 amp
  have hsd (n : ℕ) : sd24 n = joinBill ς n := (joinBill_eq_sd24 ς n).symm
  have hamp (n : ℕ) (ε : ℝ) : amp n ε = pg37Amplitude n ε := by
    simp only [amp, pg37Amplitude, bPrep]
  have hchoice (n : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hle : ς ≤ amp n ε) :
      ∀ m ≤ n, sd24 m ≤ ε / 2 := fun m hm ↦ by
    rw [hsd]
    exact joinBill_le m hε0 hε1 hς (hle.trans ((hamp n ε).trans_le (pg37Amplitude_anti hm hε0 hε1)))
  refine ⟨fun n ε hε0 hε1 ↦ ⟨(hamp n ε).symm ▸ pg37Amplitude_pos n hε0 hε1, hchoice n ε hε0 hε1⟩,
    ?_, ?_, ?_⟩
  · intro Q Γ _ _ _ _ _ _ M P₁ P₀ part₁ part₀ G₁ G₀ hG₁ hG₀ hμ₁ hμ₀ hH₁ hH₀ f₁ f₀ R hf₁ hf₀
      pay₁ pay₀ ref₁ ref₀ ε₁ ε₀
    obtain ⟨⟨c₁, hc₁, hon₁⟩, t₁⟩ := native_arm μ ς hς H hH1 part₁ G₁ hG₁ hμ₁ hH₁ f₁ hf₁
    obtain ⟨⟨c₀, hc₀, hon₀⟩, t₀⟩ := native_arm μ ς hς H hH1 part₀ G₀ hG₀ hμ₀ hH₀ f₀ hf₀
    have e₁ : ∑ a, joinBill ς (part₁ a).gates = ε₁ := Finset.sum_congr rfl fun a _ ↦ (hsd _).symm
    have e₀ : ∑ a, joinBill ς (part₀ a).gates = ε₀ := Finset.sum_congr rfl fun a _ ↦ (hsd _).symm
    rw [e₁] at hc₁ t₁
    rw [e₀] at hc₀ t₀
    obtain ⟨r1, r2⟩ := arms_ranking μ pay₁ pay₀ t₁ t₀
    exact ⟨⟨c₁, hc₁, hon₁⟩, ⟨c₀, hc₀, hon₀⟩, t₁, t₀, r1, r2⟩
  · intro Gb hGb hμ hH hsm bpay
    let len := beautyMachine.program.length
    have hlen : 0 < len := beautyMachine.program_pos
    have hgates (q0 : Fin 9) (N : ℕ) : (beautyPart q0 N).gates = N * len := rfl
    have hb (q0 : Fin 9) (N : ℕ) (hN : N ≤ 4) : sd24 (beautyPart q0 N).gates ≤ 1 / 1000 / 3 := by
      have := hchoice (4 * len) (1 / 1500) (by norm_num) (by norm_num) hsm (N * len)
        (Nat.mul_le_mul_right _ hN)
      rw [hgates]; linarith
    have hTN (q0 : Fin 9) (N : ℕ) (hN : N ≤ 4) :
        tDead + (((beautyPart q0 N).gates : ℕ) : ℝ) * (1 / 5) ≤ H := by
      have hN' : ((N * len : ℕ) : ℝ) ≤ ((4 * len : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right _ hN
      rw [hgates]; linarith
    -- each arm through the native arm theorem
    have harm (q0 : Fin 9) (N : ℕ) (hN : N ≤ 4) :
        |∫ ω, bpay q0 N ω ∂μ - beautyPay (beautyPart q0 N).ref (beautyPart 6 2).ref (beautyPart 6 2).ref| ≤
          1225 * (sd24 (beautyPart q0 N).gates + 2 * sd24 (beautyPart 6 2).gates) := by
      have h := (native_arm μ ς hς H hH1 ![beautyPart q0 N, beautyPart 6 2, beautyPart 6 2] Gb hGb hμ
        (fun a ↦ by fin_cases a <;> first | exact hTN q0 N hN | exact hTN 6 2 (by norm_num))
        (fun w ↦ beautyPay (w 0) (w 1) (w 2))
        (fun w ↦ by simpa using beautyPay_mem (w 0) (w 1) (w 2))).2
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ← hsd] at h
      convert h using 2
      ring
    have hrz : (beautyPart 3 4).ref = 0 := zeroText_result
    have hrs : (beautyPart 6 1).ref = 1 := copyText_result 1 1 le_rfl
    have hrp : (beautyPart 6 2).ref = 1 := copyText_result 1 2 (by norm_num)
    have hz := harm 3 4 le_rfl
    have hs := harm 6 1 (by norm_num)
    rw [hrz, hrp] at hz
    rw [hrs, hrp] at hs
    have hz' : beautyPay 0 1 1 = 1225 - 6400 / 81 := by simp [beautyPay, closenessLoss, menuVal]; norm_num
    have hs' : beautyPay 1 1 1 = 1225 - 400 / 9 := by simp [beautyPay, closenessLoss, menuVal]; norm_num
    have b34 := hb 3 4 le_rfl
    have b62 := hb 6 2 (by norm_num)
    have b61 := hb 6 1 (by norm_num)
    have hε4 : sd24 (beautyPart 3 4).gates + 2 * sd24 (beautyPart 6 2).gates ≤ 1 / 1000 := by linarith
    have hε1 : sd24 (beautyPart 6 1).gates + 2 * sd24 (beautyPart 6 2).gates ≤ 1 / 1000 := by linarith
    refine ⟨fun N hN ↦ ⟨hb 3 N hN, hb 6 N hN⟩, hε4, hε1, hz', hs', by norm_num, by norm_num, ?_⟩
    rw [hz'] at hz
    rw [hs'] at hs
    have a1 := (abs_le.mp hz).2
    have a2 := (abs_le.mp hs).1
    nlinarith
  · intro Gc hGc hμ hH hsm cpay
    let len := centipedeMachine.program.length
    have hgates (q0 : CState) (N : ℕ) : (centipedePart q0 N).gates = N * len := rfl
    have hb (q0 : CState) (N : ℕ) (hN : N ≤ 4) : sd24 (centipedePart q0 N).gates ≤ 1 / 1000 / 2 := by
      have := hchoice (4 * len) (1 / 1000) (by norm_num) (by norm_num) hsm (N * len)
        (Nat.mul_le_mul_right _ hN)
      rw [hgates]; linarith
    have hTN (q0 : CState) (N : ℕ) (hN : N ≤ 4) :
        tDead + (((centipedePart q0 N).gates : ℕ) : ℝ) * (1 / 5) ≤ H := by
      have hN' : ((N * len : ℕ) : ℝ) ≤ ((4 * len : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right _ hN
      rw [hgates]; linarith
    have harm (q0 : CState) (N : ℕ) (hN : N ≤ 4) :
        |∫ ω, cpay q0 N ω ∂μ - centipedeFocal (centipedePart q0 N).ref.1 (centipedePart q0 N).ref.2
          (centipedePart (.inr (.inl (true, false))) 2).ref.1
          (centipedePart (.inr (.inl (true, false))) 2).ref.2| ≤
          6 * (sd24 (centipedePart q0 N).gates +
            sd24 (centipedePart (.inr (.inl (true, false))) 2).gates) := by
      have h := (native_arm μ ς hς H hH1 ![centipedePart q0 N, centipedePart (.inr (.inl (true, false))) 2]
        Gc hGc hμ (fun a ↦ by fin_cases a <;> first | exact hTN q0 N hN | exact hTN _ 2 (by norm_num))
        (fun w ↦ centipedeFocal (w 0).1 (w 0).2 (w 1).1 (w 1).2)
        (fun w ↦ by simpa using centipedeFocal_mem (w 0).1 (w 0).2 (w 1).1 (w 1).2)).2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← hsd] at h
      exact h
    have hrp : (centipedePart (.inr (.inl (true, false))) 2).ref = (true, false) :=
      copyPlan_result (true, false) 2 (by norm_num)
    have hrb : (centipedePart (.inl (4, 4)) 4).ref = (false, false) := inductionText_result
    have hrs : (centipedePart (.inr (.inl (true, true))) 1).ref = (true, true) :=
      copyPlan_result (true, true) 1 le_rfl
    have hrc : (centipedePart (.inr (.inl (true, false))) 1).ref = (true, false) :=
      copyPlan_result (true, false) 1 le_rfl
    have hB := harm (.inl (4, 4)) 4 le_rfl
    have hS := harm (.inr (.inl (true, true))) 1 (by norm_num)
    have hC := harm (.inr (.inl (true, false))) 1 (by norm_num)
    rw [hrb, hrp] at hB
    rw [hrs, hrp] at hS
    rw [hrc, hrp] at hC
    have f2 : centipedeFocal false false true false = 2 := by simp [centipedeFocal]
    have f3 : centipedeFocal true true true false = 3 := by simp [centipedeFocal]
    have f4 : centipedeFocal true false true false = 4 := by simp [centipedeFocal]
    simp only [f2, f3, f4] at hB hS hC
    have b1 := hb (.inl (4, 4)) 4 le_rfl
    have b2 := hb (.inr (.inl (true, false))) 2 (by norm_num)
    have b3 := hb (.inr (.inl (true, true))) 1 (by norm_num)
    have b4 := hb (.inr (.inl (true, false))) 1 (by norm_num)
    refine ⟨by linarith, by linarith, by linarith, f2, f3, f4, by norm_num, ?_, ?_⟩
    · have a1 := (abs_le.mp hB).2
      have a2 := (abs_le.mp hS).1
      linarith
    · have a1 := (abs_le.mp hS).2
      have a2 := (abs_le.mp hC).1
      linarith

end
end MindFormal.A753ReadRepairs
