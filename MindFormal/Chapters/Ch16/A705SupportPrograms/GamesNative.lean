import MindFormal.Chapters.Ch16.A705SupportPrograms.Games
import MindFormal.Example.A705SupportPrograms.PageGames

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.38's native arms on the 25.7 join: every participant is a PG3.1 lesson-world run whose
submitted word is read from its own native record; payments are computed from those words, and
their expectations are bounded on one population event. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory Page
open scoped NNReal
attribute [local irreducible] Machine.program

/-- The coupling transfer without measurability of the certified event. -/
theorem pop_transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pay : Ω → ℝ) (hpay : Measurable pay) {R ref ε : ℝ}
    (hbound : ∀ ω, pay ω ∈ Icc 0 (0 + R)) (href : ref ∈ Icc 0 (0 + R))
    (good : Set Ω) (hfail : μ.real goodᶜ ≤ ε) (hcert : ∀ ω ∈ good, pay ω = ref) :
    |∫ ω, pay ω ∂μ - ref| ≤ R * ε := by
  have hm : MeasurableSet (toMeasurable μ goodᶜ)ᶜ := (measurableSet_toMeasurable μ _).compl
  refine payment_transfer μ pay hpay hbound href _ hm ?_ fun ω hω ↦ hcert ω ?_
  · rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]; exact hfail
  · by_contra hn
    exact hω (subset_toMeasurable μ _ hn)

theorem compl_inter_three_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A B C : Set Ω) : μ.real (A ∩ B ∩ C)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ + μ.real Cᶜ := by
  rw [compl_inter, compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)

/-- A participant's submitted symbol: its record's symbol under the head after its whole run. -/
def partSymbol {Ω : Type*} [MeasurableSpace Ω] {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q]
    [Nonempty Γ] (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (m : ℕ) (L : Lesson) (ς : ℝ) (hς : 0 < ς)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (ω : Ω) : Γ :=
  deskSymbol M c0 (recordWord m (nativeReading L ς hς G hG H ω))

/-- The beauty-contest record of a text and its single-text lesson (address `C`). -/
def beautyRecord (q0 : Fin 9) (N : ℕ) : Interface := machineRecord beautyMachine (beautyText q0) N
def beautyLesson (q0 : Fin 9) (N : ℕ) : Lesson := textLesson 2 (beautyRecord q0 N) (beautyRecord q0 N)

def centipedeRecord (q0 : CState) (N : ℕ) : Interface :=
  machineRecord centipedeMachine (centipedeText q0) N
def centipedeLesson (q0 : CState) (N : ℕ) : Lesson :=
  textLesson 2 (centipedeRecord q0 N) (centipedeRecord q0 N)

/-- The beauty contest's net payment `Z_max² - L` at `N = 3`, `γ = 2/3`, for menu numbers. -/
def beautyPay (z a b : Fin 4) : ℝ :=
  1225 - closenessLoss 3 (2 / 3) (menuVal z) ((menuVal a + menuVal b) / 2)

theorem beautyPay_mem (z a b : Fin 4) : beautyPay z a b ∈ Icc 0 (0 + 1225) := by
  fin_cases z <;> fin_cases a <;> fin_cases b <;>
    simp [beautyPay, closenessLoss, menuVal] <;> norm_num

theorem beautyPay_measurable {Ω : Type*} [MeasurableSpace Ω] {f₀ f₁ f₂ : Ω → Fin 4}
    (h₀ : Measurable f₀) (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    Measurable (fun ω ↦ beautyPay (f₀ ω) (f₁ ω) (f₂ ω)) :=
  (measurable_of_finite (fun x : Fin 4 × Fin 4 × Fin 4 ↦ beautyPay x.1 x.2.1 x.2.2)).comp
    (h₀.prodMk (h₁.prodMk h₂))

theorem centipedeFocal_mem (a b c d : Bool) : centipedeFocal a b c d ∈ Icc 0 (0 + 6) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [centipedeFocal] <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

theorem partSymbol_measurable {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ]
    [MeasurableSpace Γ] (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (m : ℕ) (L : Lesson) (ς : ℝ)
    (hς : 0 < ς) (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) : Measurable (partSymbol M c0 m L ς hς G hG H) :=
  (measurable_of_finite (fun rd ↦ deskSymbol M c0 (recordWord m rd))).comp
    (nativeReading_measurable L ς hς G hG H)

/-- A single-text participant: its certificate, its price and its submitted symbol on it. -/
theorem part_cert {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ]
    (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (N : ℕ) (k : Fin 3) (hk : k ≠ 0)
    (rB rC : Interface) (hrec : (textLesson k rB rC).records k = machineRecord M c0 N)
    (ς : ℝ) (hς : 0 < ς) (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH1 : (3 / 2 : ℝ≥0) ≤ H) (hH2 : tDead + (N * M.program.length : ℕ) * (1 / 5) ≤ H) :
    G.μ.real (joinCert (textLesson k rB rC) ς hς G hG H (N * M.program.length))ᶜ ≤
        joinBill ς (N * M.program.length) ∧
      ∀ ω ∈ joinCert (textLesson k rB rC) ς hς G hG H (N * M.program.length), ∀ s ≤ N,
        partSymbol M c0 (s * M.program.length) (textLesson k rB rC) ς hς G hG H ω =
          (M.step^[s] c0).tape (M.step^[s] c0).head := by
  refine ⟨joinCert_price _ ς hς G hG H _ hH1 hH2, fun ω hω s hs ↦ ?_⟩
  have hk' : ∃ k' : Fin 3, k' ≠ 0 ∧ k ≠ k' := by
    fin_cases k
    · exact absurd rfl hk
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  obtain ⟨k', hk'0, hkk⟩ := hk'
  exact machine_symbol (textLesson k rB rC) ς hς G hG H M c0 N hrec hk hk'0 hkk le_rfl hH2 hω s hs

theorem pg37Amplitude_anti {n m : ℕ} (h : n ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    pg37Amplitude m ε ≤ pg37Amplitude n ε := by
  unfold pg37Amplitude
  refine min_le_min le_rfl ?_
  have hm : (1 : ℝ) ≤ max 1 (n : ℝ) := le_max_left _ _
  have hX : 1 < 96 * max 1 (n : ℝ) / ε := by rw [lt_div_iff₀ hε0]; nlinarith
  have hle : 96 * max 1 (n : ℝ) / ε ≤ 96 * max 1 (m : ℝ) / ε := by
    gcongr
  apply div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos hX)))
  apply Real.sqrt_le_sqrt
  gcongr

/-- A beauty-contest participant's certificate and its submitted symbol. -/
theorem beauty_part (q0 : Fin 9) (N : ℕ) (ς : ℝ) (hς : 0 < ς)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (hH1 : (3 / 2 : ℝ≥0) ≤ H)
    (hH2 : tDead + (N * beautyMachine.program.length : ℕ) * (1 / 5) ≤ H) :
    G.μ.real (joinCert (beautyLesson q0 N) ς hς G hG H (N * beautyMachine.program.length))ᶜ ≤
        joinBill ς (N * beautyMachine.program.length) ∧
      ∀ ω ∈ joinCert (beautyLesson q0 N) ς hς G hG H (N * beautyMachine.program.length),
        partSymbol beautyMachine (beautyText q0) (N * beautyMachine.program.length)
          (beautyLesson q0 N) ς hς G hG H ω =
          (beautyMachine.step^[N] (beautyText q0)).tape (beautyMachine.step^[N] (beautyText q0)).head := by
  have h := part_cert beautyMachine (beautyText q0) N 2 (by decide) (beautyRecord q0 N)
    (beautyRecord q0 N) (textLesson_records_C _ _) ς hς G hG H hH1 hH2
  exact ⟨h.1, fun ω hω ↦ h.2 ω hω N le_rfl⟩

/-- 19.38, clause 1: the specified finite beauty-contest controller earns less using a longer
calculation with a wrong opponent prescription than using the simple response. Three participants,
`N = 3`, `γ = 2/3`, menu `{0, 20, 80/7, 35}`, net payment `35² - L` (range 1225): every participant
is the PG3.1 controller of 25.7 (three contents, moving gain, two learned value elements, native IV
focus and V acts, eighteen positive innovations of one amplitude `ς`, zero start) taught address `C`
by 25.7's lesson, whose record there holds a prepared text on one compiled program; the grounds may
share or correlate their noise (common law `μ`, no independence across participants). The two
partners run the simple text (copy 20) for two transitions. The focal learner runs either the
zero-equilibrium text, which tests `(1-γ)z = 0` at `35`, `80/7`, `20`, `0` in four transition circuits
(`4L` native gates), or the simple text, one circuit (`L` gates). Each payment is computed from the
words the native records actually hold. Conclusions: the reference losses `6400/81` and `400/9`,
gap `2800/81`; the expected payments are within `1225 ε_e` of `1225 - 6400/81` and `1225 - 400/9`,
`ε_e` the three participants' join bills; the simple arm's advantage is at least
`2800/81 - 1225(ε_zero + ε_simple)`; and at every amplitude below PG3.7's for `4L` gates and
tolerance `1/200` the longer wrong-prescription calculation earns strictly less. Supplied steps:
none. -/
@[clause "19.38" 1]
theorem result_19_38_1_L706 (μ : Measure Ω) [IsProbabilityMeasure μ] (ς : ℝ) (hς : 0 < ς)
    (G : Fin 3 → EquationGround Ω (PageFamily.Coord 3)) (hG : ∀ a, CompletedEquationGround (G a))
    (hμ : ∀ a, (G a).μ = μ) (H : ℝ≥0) (hH1 : (3 / 2 : ℝ≥0) ≤ H)
    (hH2 : tDead + ((4 * beautyMachine.program.length : ℕ) : ℝ) * (1 / 5) ≤ H) :
    let len := beautyMachine.program.length
    let word (a : Fin 3) (q0 : Fin 9) (N : ℕ) (ω : Ω) : Fin 4 :=
      partSymbol beautyMachine (beautyText q0) (N * len) (beautyLesson q0 N) ς hς (G a) (hG a) H ω
    let pay (q0 : Fin 9) (N : ℕ) (ω : Ω) : ℝ := beautyPay (word 0 q0 N ω) (word 1 6 2 ω) (word 2 6 2 ω)
    let ε (N : ℕ) : ℝ := joinBill ς (N * len) + 2 * joinBill ς (2 * len)
    (closenessLoss 3 (2 / 3) 0 20 = 6400 / 81 ∧ closenessLoss 3 (2 / 3) 20 20 = 400 / 9 ∧
      closenessLoss 3 (2 / 3) 0 20 - closenessLoss 3 (2 / 3) 20 20 = 2800 / 81) ∧
    1 * len < 4 * len ∧
    |∫ ω, pay 3 4 ω ∂μ - (1225 - 6400 / 81)| ≤ 1225 * ε 4 ∧
    |∫ ω, pay 6 1 ω ∂μ - (1225 - 400 / 9)| ≤ 1225 * ε 1 ∧
    2800 / 81 - 1225 * (ε 4 + ε 1) ≤ ∫ ω, pay 6 1 ω ∂μ - ∫ ω, pay 3 4 ω ∂μ ∧
    (ς ≤ pg37Amplitude (4 * len) (1 / 200) → ∫ ω, pay 3 4 ω ∂μ < ∫ ω, pay 6 1 ω ∂μ) := by
  intro len word pay ε
  have hlen : 0 < len := beautyMachine.program_pos
  have hH (N : ℕ) (hN : N ≤ 4) : tDead + ((N * len : ℕ) : ℝ) * (1 / 5) ≤ H := by
    have : ((N * len : ℕ) : ℝ) ≤ ((4 * len : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right _ hN
    linarith
  -- each participant's certificate
  have hpart (a : Fin 3) (q0 : Fin 9) (N : ℕ) (hN : N ≤ 4) :=
    beauty_part q0 N ς hς (G a) (hG a) H hH1 (hH N hN)
  have harm (q0 : Fin 9) (N : ℕ) (hN : N ≤ 4) (ref : Fin 4)
      (href : (beautyMachine.step^[N] (beautyText q0)).tape
        (beautyMachine.step^[N] (beautyText q0)).head = ref) :
      |∫ ω, pay q0 N ω ∂μ - beautyPay ref 1 1| ≤ 1225 * ε N := by
    obtain ⟨f0, c0⟩ := hpart 0 q0 N hN
    obtain ⟨f1, c1⟩ := hpart 1 6 2 (by norm_num)
    obtain ⟨f2, c2⟩ := hpart 2 6 2 (by norm_num)
    rw [hμ] at f0 f1 f2
    have hp : Measurable (pay q0 N) := by
      have h0 := partSymbol_measurable beautyMachine (beautyText q0) (N * len) (beautyLesson q0 N)
        ς hς (G 0) (hG 0) H
      have h1 := partSymbol_measurable beautyMachine (beautyText 6) (2 * len) (beautyLesson 6 2)
        ς hς (G 1) (hG 1) H
      have h2 := partSymbol_measurable beautyMachine (beautyText 6) (2 * len) (beautyLesson 6 2)
        ς hς (G 2) (hG 2) H
      exact beautyPay_measurable h0 h1 h2
    refine pop_transfer μ (pay q0 N) hp (fun ω ↦ beautyPay_mem _ _ _) (beautyPay_mem _ _ _)
      (joinCert (beautyLesson q0 N) ς hς (G 0) (hG 0) H (N * len) ∩
        joinCert (beautyLesson 6 2) ς hς (G 1) (hG 1) H (2 * len) ∩
        joinCert (beautyLesson 6 2) ς hς (G 2) (hG 2) H (2 * len))
      ((compl_inter_three_le μ _ _ _).trans ?_) fun ω hω ↦ ?_
    · change _ ≤ joinBill ς (N * len) + 2 * joinBill ς (2 * len)
      linarith
    · obtain ⟨⟨h0, h1⟩, h2⟩ := hω
      have e1 := c1 ω h1
      have e2 := c2 ω h2
      have hcp : (beautyMachine.step^[2] (beautyText 6)).tape (beautyMachine.step^[2] (beautyText 6)).head = 1 :=
        copyText_result 1 2 (by norm_num)
      change beautyPay (word 0 q0 N ω) (word 1 6 2 ω) (word 2 6 2 ω) = _
      simp only [word]
      rw [c0 ω h0, href, e1, e2, hcp]
  have hz := harm 3 4 le_rfl 0 zeroText_result
  have hs := harm 6 1 (by norm_num) 1 (copyText_result 1 1 le_rfl)
  have hz' : beautyPay 0 1 1 = 1225 - 6400 / 81 := by simp [beautyPay, closenessLoss, menuVal]; norm_num
  have hs' : beautyPay 1 1 1 = 1225 - 400 / 9 := by simp [beautyPay, closenessLoss, menuVal]; norm_num
  rw [hz'] at hz
  rw [hs'] at hs
  have hgap : 2800 / 81 - 1225 * (ε 4 + ε 1) ≤ ∫ ω, pay 6 1 ω ∂μ - ∫ ω, pay 3 4 ω ∂μ := by
    have a1 := (abs_le.mp hz).2
    have a2 := (abs_le.mp hs).1
    linarith
  refine ⟨⟨by unfold closenessLoss; norm_num, by unfold closenessLoss; norm_num,
    by unfold closenessLoss; norm_num⟩, by omega, hz, hs, hgap, fun hsm ↦ ?_⟩
  have hb (n : ℕ) (hn : n ≤ 4 * len) : joinBill ς n ≤ 1 / 200 / 2 :=
    joinBill_le n (by norm_num) (by norm_num) hς
      (hsm.trans (pg37Amplitude_anti hn (by norm_num) (by norm_num)))
  have b4 := hb (4 * len) le_rfl
  have b1 := hb (1 * len) (by omega)
  have b2 := hb (2 * len) (by omega)
  have : ε 4 + ε 1 ≤ 6 * (1 / 200 / 2) := by
    change joinBill ς (4 * len) + 2 * joinBill ς (2 * len) + (joinBill ς (1 * len) +
      2 * joinBill ς (2 * len)) ≤ _
    linarith
  linarith

theorem centipedePay_measurable {Ω : Type*} [MeasurableSpace Ω] {f₀ f₁ : Ω → Bool × Bool}
    (h₀ : Measurable f₀) (h₁ : Measurable f₁) :
    Measurable (fun ω ↦ centipedeFocal (f₀ ω).1 (f₀ ω).2 (f₁ ω).1 (f₁ ω).2) :=
  (measurable_of_finite (fun x : (Bool × Bool) × (Bool × Bool) ↦
    centipedeFocal x.1.1 x.1.2 x.2.1 x.2.2)).comp (h₀.prodMk h₁)

/-- A centipede participant's certificate and its submitted plan. -/
theorem centipede_part (q0 : CState) (N : ℕ) (ς : ℝ) (hς : 0 < ς)
    (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (hH1 : (3 / 2 : ℝ≥0) ≤ H)
    (hH2 : tDead + (N * centipedeMachine.program.length : ℕ) * (1 / 5) ≤ H) :
    G.μ.real (joinCert (centipedeLesson q0 N) ς hς G hG H (N * centipedeMachine.program.length))ᶜ ≤
        joinBill ς (N * centipedeMachine.program.length) ∧
      ∀ ω ∈ joinCert (centipedeLesson q0 N) ς hς G hG H (N * centipedeMachine.program.length),
        partSymbol centipedeMachine (centipedeText q0) (N * centipedeMachine.program.length)
          (centipedeLesson q0 N) ς hς G hG H ω =
          (centipedeMachine.step^[N] (centipedeText q0)).tape
            (centipedeMachine.step^[N] (centipedeText q0)).head := by
  have h := part_cert centipedeMachine (centipedeText q0) N 2 (by decide) (centipedeRecord q0 N)
    (centipedeRecord q0 N) (textLesson_records_C _ _) ς hς G hG H hH1 hH2
  exact ⟨h.1, fun ω hω ↦ h.2 ω hω N le_rfl⟩

/-- 19.38, clause 2: the specified two-player centipede controller earns less using its longer
wrong-opponent prescription than the simple response. The game is SD20's four-node centipede (focal
player 1; terminal cells `(2,1)`, `(1,3)`, `(4,2)`, `(3,5)`, `(6,4)`; finite contingent plans, only
reached moves pay; range 6). Both players are the PG3.1 controller of 25.7, taught address `C` by its
lesson, the record there holding a prepared text on one compiled program; the grounds share a law `μ`
with no independence assumed. The partner's text submits its plan pass node 2, take node 4 (two
transitions). The focal learner runs either the backward-induction text, which evaluates the four
displayed comparisons (`5 > 4`, `4 > 3`, `3 > 2`, `2 > 1`) in four transition circuits (`4L` native
gates) and submits first take, or the simple text, which copies pass-both in one circuit (`L` gates).
Each payment is computed from the plans the native records actually hold. Conclusions: the
reference payments 2 and 3, gap 1; the expected payments are within `6 ε_e` of them (`ε_e` the two
participants' join bills); the simple arm's advantage is at least `1 - 6(ε_BI + ε_simple)`; and at
every amplitude below PG3.7's for `4L` gates and tolerance `1/200` the longer wrong-prescription
calculation earns strictly less. Supplied steps: none. -/
@[clause "19.38" 2]
theorem result_19_38_2_L706 (μ : Measure Ω) [IsProbabilityMeasure μ] (ς : ℝ) (hς : 0 < ς)
    (G : Fin 2 → EquationGround Ω (PageFamily.Coord 3)) (hG : ∀ a, CompletedEquationGround (G a))
    (hμ : ∀ a, (G a).μ = μ) (H : ℝ≥0) (hH1 : (3 / 2 : ℝ≥0) ≤ H)
    (hH2 : tDead + ((4 * centipedeMachine.program.length : ℕ) : ℝ) * (1 / 5) ≤ H) :
    let len := centipedeMachine.program.length
    let plan (a : Fin 2) (q0 : CState) (N : ℕ) (ω : Ω) : Bool × Bool :=
      partSymbol centipedeMachine (centipedeText q0) (N * len) (centipedeLesson q0 N) ς hς (G a)
        (hG a) H ω
    let pay (q0 : CState) (N : ℕ) (ω : Ω) : ℝ :=
      centipedeFocal (plan 0 q0 N ω).1 (plan 0 q0 N ω).2 (plan 1 (.inr (.inl (true, false))) 2 ω).1
        (plan 1 (.inr (.inl (true, false))) 2 ω).2
    let ε (N : ℕ) : ℝ := joinBill ς (N * len) + joinBill ς (2 * len)
    (centipedeFocal false false true false = 2 ∧ centipedeFocal true true true false = 3) ∧
    1 * len < 4 * len ∧
    |∫ ω, pay (.inl (4, 4)) 4 ω ∂μ - 2| ≤ 6 * ε 4 ∧
    |∫ ω, pay (.inr (.inl (true, true))) 1 ω ∂μ - 3| ≤ 6 * ε 1 ∧
    1 - 6 * (ε 4 + ε 1) ≤ ∫ ω, pay (.inr (.inl (true, true))) 1 ω ∂μ - ∫ ω, pay (.inl (4, 4)) 4 ω ∂μ ∧
    (ς ≤ pg37Amplitude (4 * len) (1 / 200) →
      ∫ ω, pay (.inl (4, 4)) 4 ω ∂μ < ∫ ω, pay (.inr (.inl (true, true))) 1 ω ∂μ) := by
  intro len plan pay ε
  have hlen : 0 < len := centipedeMachine.program_pos
  have hH (N : ℕ) (hN : N ≤ 4) : tDead + ((N * len : ℕ) : ℝ) * (1 / 5) ≤ H := by
    have : ((N * len : ℕ) : ℝ) ≤ ((4 * len : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right _ hN
    linarith
  have hpart (a : Fin 2) (q0 : CState) (N : ℕ) (hN : N ≤ 4) :=
    centipede_part q0 N ς hς (G a) (hG a) H hH1 (hH N hN)
  have harm (q0 : CState) (N : ℕ) (hN : N ≤ 4) (ref : Bool × Bool)
      (href : (centipedeMachine.step^[N] (centipedeText q0)).tape
        (centipedeMachine.step^[N] (centipedeText q0)).head = ref) :
      |∫ ω, pay q0 N ω ∂μ - centipedeFocal ref.1 ref.2 true false| ≤ 6 * ε N := by
    obtain ⟨f0, c0⟩ := hpart 0 q0 N hN
    obtain ⟨f1, c1⟩ := hpart 1 (.inr (.inl (true, false))) 2 (by norm_num)
    rw [hμ] at f0 f1
    have hp : Measurable (pay q0 N) := by
      have h0 := partSymbol_measurable centipedeMachine (centipedeText q0) (N * len)
        (centipedeLesson q0 N) ς hς (G 0) (hG 0) H
      have h1 := partSymbol_measurable centipedeMachine (centipedeText (.inr (.inl (true, false))))
        (2 * len) (centipedeLesson (.inr (.inl (true, false))) 2) ς hς (G 1) (hG 1) H
      exact centipedePay_measurable h0 h1
    refine pop_transfer μ (pay q0 N) hp (fun ω ↦ centipedeFocal_mem _ _ _ _)
      (centipedeFocal_mem _ _ _ _)
      (joinCert (centipedeLesson q0 N) ς hς (G 0) (hG 0) H (N * len) ∩
        joinCert (centipedeLesson (.inr (.inl (true, false))) 2) ς hς (G 1) (hG 1) H (2 * len))
      ((measureReal_union_le _ _).trans' (by rw [compl_inter]) |>.trans ?_) fun ω hω ↦ ?_
    · change _ ≤ joinBill ς (N * len) + joinBill ς (2 * len)
      linarith
    · obtain ⟨h0, h1⟩ := hω
      have e1 := c1 ω h1
      have hcp : (centipedeMachine.step^[2] (centipedeText (.inr (.inl (true, false))))).tape
          (centipedeMachine.step^[2] (centipedeText (.inr (.inl (true, false))))).head = (true, false) :=
        copyPlan_result (true, false) 2 (by norm_num)
      change centipedeFocal (plan 0 q0 N ω).1 (plan 0 q0 N ω).2
        (plan 1 (.inr (.inl (true, false))) 2 ω).1 (plan 1 (.inr (.inl (true, false))) 2 ω).2 = _
      simp only [plan]
      rw [c0 ω h0, href, e1, hcp]
  have hz := harm (.inl (4, 4)) 4 le_rfl (false, false) inductionText_result
  have hs := harm (.inr (.inl (true, true))) 1 (by norm_num) (true, true)
    (copyPlan_result (true, true) 1 le_rfl)
  have hz' : centipedeFocal false false true false = 2 := by simp [centipedeFocal]
  have hs' : centipedeFocal true true true false = 3 := by simp [centipedeFocal]
  simp only at hz hs
  rw [hz'] at hz
  rw [hs'] at hs
  have hgap : 1 - 6 * (ε 4 + ε 1) ≤ ∫ ω, pay (.inr (.inl (true, true))) 1 ω ∂μ -
      ∫ ω, pay (.inl (4, 4)) 4 ω ∂μ := by
    have a1 := (abs_le.mp hz).2
    have a2 := (abs_le.mp hs).1
    linarith
  refine ⟨⟨hz', hs'⟩, by omega, hz, hs, hgap, fun hsm ↦ ?_⟩
  have hb (n : ℕ) (hn : n ≤ 4 * len) : joinBill ς n ≤ 1 / 200 / 2 :=
    joinBill_le n (by norm_num) (by norm_num) hς
      (hsm.trans (pg37Amplitude_anti hn (by norm_num) (by norm_num)))
  have b4 := hb (4 * len) le_rfl
  have b1 := hb (1 * len) (by omega)
  have b2 := hb (2 * len) (by omega)
  have : ε 4 + ε 1 ≤ 4 * (1 / 200 / 2) := by
    change joinBill ς (4 * len) + joinBill ς (2 * len) + (joinBill ς (1 * len) +
      joinBill ς (2 * len)) ≤ _
    linarith
  linarith

theorem compl_inter_four_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A B C D : Set Ω) :
    μ.real (A ∩ B ∩ C ∩ D)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ + μ.real Cᶜ + μ.real Dᶜ := by
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add_left (compl_inter_three_le μ A B C) _)

theorem choice_measurable {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {β : Type*} [MeasurableSpace β]
    {d : Ω → α} {c b : Ω → β} (hd : Measurable d) (hc : Measurable c) (hb : Measurable b)
    (P : α → Bool) (keyed : Bool) :
    Measurable (fun ω ↦ if P (d ω) = keyed then c ω else b ω) := by
  have hs : MeasurableSet {ω | P (d ω) = keyed} :=
    measurableSet_eq_fun ((measurable_of_finite P).comp hd) measurable_const
  exact Measurable.ite hs hc hb

theorem beauty_copy_fin (twenty : Bool) (s : ℕ) (hs : 1 ≤ s) :
    (beautyMachine.step^[s] (beautyText (if twenty then 6 else 5))).tape
      (beautyMachine.step^[s] (beautyText (if twenty then 6 else 5))).head =
        if twenty then 1 else 0 := by
  cases twenty
  · simp only [Bool.false_eq_true, ite_false]
    rw [show (5 : Fin 9) = ⟨(0 : Fin 4).val + 5, by omega⟩ from rfl]
    exact copyText_result 0 s hs
  · simp only [ite_true]
    rw [show (6 : Fin 9) = ⟨(1 : Fin 4).val + 5, by omega⟩ from rfl]
    exact copyText_result 1 s hs

/-- 19.38, clause 3: blank-start acquired diagnostic selection of the appropriate prepared strategy
text restores the better native response, in both games. Every participant is the PG3.1 controller
of 25.7 on its own ground (common law `μ`, no independence assumed). Partners have prepared texts
and run one continuous program of two transition circuits: the first emits the diagnostic, the
second the game word, nothing reset between. The focal learner starts blank (zero state, empty
histories) and is taught by 25.7's lesson the address keyed to the partner's actual disclosed
diagnostic (beauty contest: a disclosed 20 teaches `C`, otherwise `B`; centipede: a disclosed take at
node 4 teaches `C`, otherwise `B`); the probe and the address interface are identical in every arm
and its records hold the two prepared response texts (beauty: `C` copies `80/7`, `B` copies `0`;
centipede: `C` pass-then-take, `B` pass-both). The counter-keyed arm teaches the other address.
Conclusions, whatever the partners' type (beauty: both 20 or both 0; centipede: take or pass at node
4): on one population event of failure at most the join bills, the disclosed diagnostic is the
partner's type and the focal learner's first probe act is the keyed address with learned relation
`W ≥ 21.82`; the keyed arm's expected payment is within `1225ε` of the exact best reply's `1225` (beauty)
and within `6ε` of `4` or `6` (centipede); the counter-keyed arm is within the same bills of
`1225 - 6400/81`, and of `3` or `4`; so the acquired selection earns at least `6400/81 - 2450ε` (beauty)
and `1 - 12ε` (centipede) more, strictly at every amplitude below PG3.7's for the run's gates and
tolerance `1/200`. Supplied steps: none. -/
@[clause "19.38" 3]
theorem result_19_38_3_L706 (μ : Measure Ω) [IsProbabilityMeasure μ] (ς : ℝ) (hς : 0 < ς)
    (G : Fin 3 → EquationGround Ω (PageFamily.Coord 3)) (hG : ∀ a, CompletedEquationGround (G a))
    (hμ : ∀ a, (G a).μ = μ) (H : ℝ≥0) (hH1 : (3 / 2 : ℝ≥0) ≤ H)
    (hHb : tDead + ((2 * beautyMachine.program.length : ℕ) : ℝ) * (1 / 5) ≤ H)
    (hHc : tDead + ((2 * centipedeMachine.program.length : ℕ) : ℝ) * (1 / 5) ≤ H) :
    let lb := beautyMachine.program.length
    let lc := centipedeMachine.program.length
    -- beauty contest
    let partner (a : Fin 3) (twenty : Bool) (s : ℕ) (ω : Ω) : Fin 4 :=
      partSymbol beautyMachine (beautyText (if twenty then 6 else 5)) (s * lb)
        (beautyLesson (if twenty then 6 else 5) 2) ς hς (G a) (hG a) H ω
    let LbC := textLesson 2 (beautyRecord 5 1) (beautyRecord 7 1)
    let LbB := textLesson 1 (beautyRecord 5 1) (beautyRecord 7 1)
    let wordC (ω : Ω) : Fin 4 := partSymbol beautyMachine (beautyText 7) (1 * lb) LbC ς hς (G 0) (hG 0) H ω
    let wordB (ω : Ω) : Fin 4 := partSymbol beautyMachine (beautyText 5) (1 * lb) LbB ς hς (G 0) (hG 0) H ω
    let bpay (twenty keyed : Bool) (ω : Ω) : ℝ :=
      beautyPay (if (decide (partner 1 twenty 1 ω = 1)) = keyed then wordC ω else wordB ω)
        (partner 1 twenty 2 ω) (partner 2 twenty 2 ω)
    let εb : ℝ := 2 * joinBill ς (2 * lb) + 2 * joinBill ς (1 * lb)
    -- centipede
    let cpartner (s4 : Bool) (s : ℕ) (ω : Ω) : Bool × Bool :=
      partSymbol centipedeMachine (centipedeText (.inr (.inl (true, s4)))) (s * lc)
        (centipedeLesson (.inr (.inl (true, s4))) 2) ς hς (G 1) (hG 1) H ω
    let rB := centipedeRecord (.inr (.inl (true, true))) 1
    let rC := centipedeRecord (.inr (.inl (true, false))) 1
    let planC (ω : Ω) : Bool × Bool := partSymbol centipedeMachine
      (centipedeText (.inr (.inl (true, false)))) (1 * lc) (textLesson 2 rB rC) ς hς (G 0) (hG 0) H ω
    let planB (ω : Ω) : Bool × Bool := partSymbol centipedeMachine
      (centipedeText (.inr (.inl (true, true)))) (1 * lc) (textLesson 1 rB rC) ς hς (G 0) (hG 0) H ω
    let cpay (s4 keyed : Bool) (ω : Ω) : ℝ :=
      centipedeFocal (if (cpartner s4 1 ω).2 = !keyed then planC ω else planB ω).1
        (if (cpartner s4 1 ω).2 = !keyed then planC ω else planB ω).2
        (cpartner s4 2 ω).1 (cpartner s4 2 ω).2
    let εc : ℝ := joinBill ς (2 * lc) + 2 * joinBill ς (1 * lc)
    (∀ twenty : Bool, ∃ cert : Set Ω, μ.real certᶜ ≤ εb ∧ ∀ ω ∈ cert,
        partner 1 twenty 1 ω = (if twenty then 1 else 0) ∧
        ∃ p τ0, ((((experiment (if twenty then LbC else LbB) ς hς (G 0) (hG 0) H).supportHistory ω).native
            H false).search p).event = some (τ0, if twenty then 2 else 1) ∧
          (2182 / 100 : ℝ) ≤ mindRelation
            (((experiment (if twenty then LbC else LbB) ς hς (G 0) (hG 0) H).supportHistory ω).state τ0)
            (if twenty then 2 else 1) 0) ∧
    (∀ twenty : Bool,
      |∫ ω, bpay twenty true ω ∂μ - 1225| ≤ 1225 * εb ∧
      |∫ ω, bpay twenty false ω ∂μ - (1225 - 6400 / 81)| ≤ 1225 * εb ∧
      6400 / 81 - 2 * 1225 * εb ≤ ∫ ω, bpay twenty true ω ∂μ - ∫ ω, bpay twenty false ω ∂μ ∧
      (ς ≤ pg37Amplitude (2 * lb) (1 / 200) → ∫ ω, bpay twenty false ω ∂μ < ∫ ω, bpay twenty true ω ∂μ)) ∧
    (∀ s4 : Bool,
      |∫ ω, cpay s4 true ω ∂μ - (if s4 then 6 else 4)| ≤ 6 * εc ∧
      |∫ ω, cpay s4 false ω ∂μ - (if s4 then 4 else 3)| ≤ 6 * εc ∧
      1 - 2 * 6 * εc ≤ ∫ ω, cpay s4 true ω ∂μ - ∫ ω, cpay s4 false ω ∂μ ∧
      (ς ≤ pg37Amplitude (2 * lc) (1 / 200) → ∫ ω, cpay s4 false ω ∂μ < ∫ ω, cpay s4 true ω ∂μ)) := by
  intro lb lc partner LbC LbB wordC wordB bpay εb cpartner rB rC planC planB cpay εc
  have hlb : 0 < lb := beautyMachine.program_pos
  have hlc : 0 < lc := centipedeMachine.program_pos
  have hHb1 : tDead + ((1 * lb : ℕ) : ℝ) * (1 / 5) ≤ H := by
    have : ((1 * lb : ℕ) : ℝ) ≤ ((2 * lb : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right _ (by norm_num)
    linarith
  have hHc1 : tDead + ((1 * lc : ℕ) : ℝ) * (1 / 5) ≤ H := by
    have : ((1 * lc : ℕ) : ℝ) ≤ ((2 * lc : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right _ (by norm_num)
    linarith
  -- the beauty participants
  have hP (a : Fin 3) (twenty : Bool) := part_cert beautyMachine (beautyText (if twenty then 6 else 5)) 2 2
    (by decide) (beautyRecord (if twenty then 6 else 5) 2) (beautyRecord (if twenty then 6 else 5) 2)
    (textLesson_records_C _ _) ς hς (G a) (hG a) H hH1 hHb
  have hC := part_cert beautyMachine (beautyText 7) 1 2 (by decide) (beautyRecord 5 1) (beautyRecord 7 1)
    (textLesson_records_C _ _) ς hς (G 0) (hG 0) H hH1 hHb1
  have hB := part_cert beautyMachine (beautyText 5) 1 1 (by decide) (beautyRecord 5 1) (beautyRecord 7 1)
    (textLesson_records_B _ _) ς hς (G 0) (hG 0) H hH1 hHb1
  let bcert (twenty : Bool) : Set Ω :=
    joinCert (textLesson 2 (beautyRecord (if twenty then 6 else 5) 2) (beautyRecord (if twenty then 6 else 5) 2))
        ς hς (G 1) (hG 1) H (2 * beautyMachine.program.length) ∩
      joinCert (textLesson 2 (beautyRecord (if twenty then 6 else 5) 2) (beautyRecord (if twenty then 6 else 5) 2))
        ς hς (G 2) (hG 2) H (2 * beautyMachine.program.length) ∩
      joinCert (textLesson 2 (beautyRecord 5 1) (beautyRecord 7 1)) ς hς (G 0) (hG 0) H
        (1 * beautyMachine.program.length) ∩
      joinCert (textLesson 1 (beautyRecord 5 1) (beautyRecord 7 1)) ς hς (G 0) (hG 0) H
        (1 * beautyMachine.program.length)
  have hbfail (twenty : Bool) : μ.real (bcert twenty)ᶜ ≤ εb := by
    have f1 := (hP 1 twenty).1
    have f2 := (hP 2 twenty).1
    have fC := hC.1
    have fB := hB.1
    rw [hμ] at f1 f2 fC fB
    refine (compl_inter_four_le μ _ _ _ _).trans ?_
    change _ ≤ 2 * joinBill ς (2 * beautyMachine.program.length) +
      2 * joinBill ς (1 * beautyMachine.program.length)
    linarith
  have hbon (twenty : Bool) (ω : Ω) (hω : ω ∈ bcert twenty) :
      partner 1 twenty 1 ω = (if twenty then 1 else 0) ∧ partner 1 twenty 2 ω = (if twenty then 1 else 0) ∧
        partner 2 twenty 2 ω = (if twenty then 1 else 0) ∧ wordC ω = 2 ∧ wordB ω = 0 := by
    obtain ⟨⟨⟨h1, h2⟩, hc⟩, hb⟩ := hω
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ((hP 1 twenty).2 ω h1 1 (by norm_num)).trans (beauty_copy_fin twenty 1 le_rfl)
    · exact ((hP 1 twenty).2 ω h1 2 le_rfl).trans (beauty_copy_fin twenty 2 (by norm_num))
    · exact ((hP 2 twenty).2 ω h2 2 le_rfl).trans (beauty_copy_fin twenty 2 (by norm_num))
    · exact (hC.2 ω hc 1 le_rfl).trans (copyText_result 2 1 le_rfl)
    · exact (hB.2 ω hb 1 le_rfl).trans (copyText_result 0 1 le_rfl)
  have hbmeas (twenty keyed : Bool) : Measurable (bpay twenty keyed) := by
    have hd := partSymbol_measurable beautyMachine (beautyText (if twenty then 6 else 5)) (1 * lb)
      (beautyLesson (if twenty then 6 else 5) 2) ς hς (G 1) (hG 1) H
    have hp := partSymbol_measurable beautyMachine (beautyText (if twenty then 6 else 5)) (2 * lb)
      (beautyLesson (if twenty then 6 else 5) 2) ς hς (G 1) (hG 1) H
    have hq := partSymbol_measurable beautyMachine (beautyText (if twenty then 6 else 5)) (2 * lb)
      (beautyLesson (if twenty then 6 else 5) 2) ς hς (G 2) (hG 2) H
    have hc := partSymbol_measurable beautyMachine (beautyText 7) (1 * lb) LbC ς hς (G 0) (hG 0) H
    have hb := partSymbol_measurable beautyMachine (beautyText 5) (1 * lb) LbB ς hς (G 0) (hG 0) H
    exact beautyPay_measurable (choice_measurable hd hc hb (fun x ↦ decide (x = 1)) keyed) hp hq
  have hbref (twenty keyed : Bool) :
      |∫ ω, bpay twenty keyed ω ∂μ - (if keyed then 1225 else 1225 - 6400 / 81)| ≤ 1225 * εb := by
    refine pop_transfer μ _ (hbmeas twenty keyed) (fun ω ↦ beautyPay_mem _ _ _) ?_ (bcert twenty)
      (hbfail twenty) fun ω hω ↦ ?_
    · cases keyed <;> norm_num
    · obtain ⟨e1, e2, e3, eC, eB⟩ := hbon twenty ω hω
      change beautyPay (if (decide (partner 1 twenty 1 ω = 1)) = keyed then wordC ω else wordB ω)
        (partner 1 twenty 2 ω) (partner 2 twenty 2 ω) = _
      rw [e1, e2, e3, eC, eB]
      cases twenty <;> cases keyed <;> simp [beautyPay, closenessLoss, menuVal] <;> norm_num
  -- the centipede participants
  have hQ (s4 : Bool) := part_cert centipedeMachine (centipedeText (.inr (.inl (true, s4)))) 2 2
    (by decide) (centipedeRecord (.inr (.inl (true, s4))) 2) (centipedeRecord (.inr (.inl (true, s4))) 2)
    (textLesson_records_C _ _) ς hς (G 1) (hG 1) H hH1 hHc
  have hCc := part_cert centipedeMachine (centipedeText (.inr (.inl (true, false)))) 1 2 (by decide)
    rB rC (textLesson_records_C _ _) ς hς (G 0) (hG 0) H hH1 hHc1
  have hBc := part_cert centipedeMachine (centipedeText (.inr (.inl (true, true)))) 1 1 (by decide)
    rB rC (textLesson_records_B _ _) ς hς (G 0) (hG 0) H hH1 hHc1
  let ccert (s4 : Bool) : Set Ω :=
    joinCert (textLesson 2 (centipedeRecord (.inr (.inl (true, s4))) 2)
        (centipedeRecord (.inr (.inl (true, s4))) 2)) ς hς (G 1) (hG 1) H
        (2 * centipedeMachine.program.length) ∩
      joinCert (textLesson 2 (centipedeRecord (.inr (.inl (true, true))) 1)
        (centipedeRecord (.inr (.inl (true, false))) 1)) ς hς (G 0) (hG 0) H
        (1 * centipedeMachine.program.length) ∩
      joinCert (textLesson 1 (centipedeRecord (.inr (.inl (true, true))) 1)
        (centipedeRecord (.inr (.inl (true, false))) 1)) ς hς (G 0) (hG 0) H
        (1 * centipedeMachine.program.length)
  have hcfail (s4 : Bool) : μ.real (ccert s4)ᶜ ≤ εc := by
    have f1 := (hQ s4).1
    have fC := hCc.1
    have fB := hBc.1
    rw [hμ] at f1 fC fB
    refine (compl_inter_three_le μ _ _ _).trans ?_
    change _ ≤ joinBill ς (2 * centipedeMachine.program.length) +
      2 * joinBill ς (1 * centipedeMachine.program.length)
    linarith
  have hcmeas (s4 keyed : Bool) : Measurable (cpay s4 keyed) := by
    have hd := partSymbol_measurable centipedeMachine (centipedeText (.inr (.inl (true, s4)))) (1 * lc)
      (centipedeLesson (.inr (.inl (true, s4))) 2) ς hς (G 1) (hG 1) H
    have hp := partSymbol_measurable centipedeMachine (centipedeText (.inr (.inl (true, s4)))) (2 * lc)
      (centipedeLesson (.inr (.inl (true, s4))) 2) ς hς (G 1) (hG 1) H
    have hc := partSymbol_measurable centipedeMachine (centipedeText (.inr (.inl (true, false))))
      (1 * lc) (textLesson 2 rB rC) ς hς (G 0) (hG 0) H
    have hb := partSymbol_measurable centipedeMachine (centipedeText (.inr (.inl (true, true))))
      (1 * lc) (textLesson 1 rB rC) ς hς (G 0) (hG 0) H
    exact centipedePay_measurable (choice_measurable hd hc hb (fun x ↦ x.2) (!keyed)) hp
  have hcref (s4 keyed : Bool) :
      |∫ ω, cpay s4 keyed ω ∂μ - (if keyed then (if s4 then 6 else 4) else (if s4 then 4 else 3))| ≤
        6 * εc := by
    refine pop_transfer μ _ (hcmeas s4 keyed) (fun ω ↦ centipedeFocal_mem _ _ _ _) ?_ (ccert s4)
      (hcfail s4) fun ω hω ↦ ?_
    · cases keyed <;> cases s4 <;> simp <;> norm_num
    · obtain ⟨⟨h1, hc⟩, hb⟩ := hω
      have e1 := ((hQ s4).2 ω h1 1 (by norm_num)).trans (copyPlan_result (true, s4) 1 le_rfl)
      have e2 := ((hQ s4).2 ω h1 2 le_rfl).trans (copyPlan_result (true, s4) 2 (by norm_num))
      have eC := (hCc.2 ω hc 1 le_rfl).trans (copyPlan_result (true, false) 1 le_rfl)
      have eB := (hBc.2 ω hb 1 le_rfl).trans (copyPlan_result (true, true) 1 le_rfl)
      change centipedeFocal (if (cpartner s4 1 ω).2 = !keyed then planC ω else planB ω).1
        (if (cpartner s4 1 ω).2 = !keyed then planC ω else planB ω).2
        (cpartner s4 2 ω).1 (cpartner s4 2 ω).2 = _
      have e1' : cpartner s4 1 ω = (true, s4) := e1
      have e2' : cpartner s4 2 ω = (true, s4) := e2
      have eC' : planC ω = (true, false) := eC
      have eB' : planB ω = (true, true) := eB
      rw [e1', e2', eC', eB']
      cases s4 <;> cases keyed <;> simp [centipedeFocal]
  have hsmall (n : ℕ) (m : ℕ) (hn : n ≤ m) (hsm : ς ≤ pg37Amplitude m (1 / 200)) :
      joinBill ς n ≤ 1 / 200 / 2 :=
    joinBill_le n (by norm_num) (by norm_num) hς
      (hsm.trans (pg37Amplitude_anti hn (by norm_num) (by norm_num)))
  refine ⟨fun twenty ↦ ⟨bcert twenty, hbfail twenty, fun ω hω ↦ ?_⟩, fun twenty ↦ ?_, fun s4 ↦ ?_⟩
  · obtain ⟨e1, -⟩ := hbon twenty ω hω
    refine ⟨e1, ?_⟩
    obtain ⟨⟨-, hc⟩, hb⟩ := hω
    cases twenty
    · obtain ⟨p, τ0, he, -, -, hlearn, -⟩ := join_on_cert LbB ς hς (G 0) (hG 0) H (k' := 2)
        (by decide) (by decide) (by decide) le_rfl hHb1 hb
      exact ⟨p, τ0, he, hlearn⟩
    · obtain ⟨p, τ0, he, -, -, hlearn, -⟩ := join_on_cert LbC ς hς (G 0) (hG 0) H (k' := 1)
        (by decide) (by decide) (by decide) le_rfl hHb1 hc
      exact ⟨p, τ0, he, hlearn⟩
  · have ht := hbref twenty true
    have hf := hbref twenty false
    simp only [ite_true, Bool.false_eq_true, ite_false] at ht hf
    have hgap : 6400 / 81 - 2 * 1225 * εb ≤ ∫ ω, bpay twenty true ω ∂μ - ∫ ω, bpay twenty false ω ∂μ := by
      have a1 := (abs_le.mp ht).1
      have a2 := (abs_le.mp hf).2
      linarith
    refine ⟨ht, hf, hgap, fun hsm ↦ ?_⟩
    have b2 := hsmall (2 * lb) (2 * lb) le_rfl hsm
    have b1 := hsmall (1 * lb) (2 * lb) (by omega) hsm
    have : εb ≤ 4 * (1 / 200 / 2) := by
      change 2 * joinBill ς (2 * lb) + 2 * joinBill ς (1 * lb) ≤ _
      linarith
    linarith
  · have ht := hcref s4 true
    have hf := hcref s4 false
    simp only [ite_true, Bool.false_eq_true, ite_false] at ht hf
    have href : (1 : ℝ) ≤ (if s4 then 6 else 4) - (if s4 then 4 else 3) := by
      cases s4 <;> norm_num
    have hgap : 1 - 2 * 6 * εc ≤ ∫ ω, cpay s4 true ω ∂μ - ∫ ω, cpay s4 false ω ∂μ := by
      have a1 := (abs_le.mp ht).1
      have a2 := (abs_le.mp hf).2
      linarith
    refine ⟨ht, hf, hgap, fun hsm ↦ ?_⟩
    have b2 := hsmall (2 * lc) (2 * lc) le_rfl hsm
    have b1 := hsmall (1 * lc) (2 * lc) (by omega) hsm
    have : εc ≤ 3 * (1 / 200 / 2) := by
      change joinBill ς (2 * lc) + 2 * joinBill ς (1 * lc) ≤ _
      linarith
    linarith

end
end MindFormal.A705SupportPrograms
