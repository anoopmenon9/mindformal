import MindFormal.Run.A908NativePairs.PersistCycle
import MindFormal.Example.A908NativePairs.ResponsiveNative
set_option linter.style.header false

/-! 05.20's shared finite native witness bank on the primitive stochastic
data: one admitted instance of the value-sensitive family with eight
original independent Brownian sources (every relation, activity and value
coordinate its own; positive amplitudes at most 1/1000000; no trace
innovation), zero world input, and five synchronously coupled runs from the
same preparation that differ only in their initial values: A (3, 7/4),
B (1, 7/4), C (-3, 7/4), E (0, -3), F (3, -3). On one measurable event of
probability at least 1-16exp(-25) all five native certificates hold. -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- The physical preparation with values v₀, v₁. -/
def persStartPhys (v₀ v₁ : ℝ) : PhysicalState 2 1 Unit Unit := ⟨persStart v₀ v₁,
    persStart_physical v₀ v₁⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The shared bank's primitive protocol. -/
structure PersProtocol (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) (ε : Fin 8 → ℝ) :
    Prop where
  data : D.data = persData
  world : ∀ t h ω, D.world t h ω = 0
  reads : D.reads = persReads
  focus_pause : D.pause true = 1
  action_pause : D.pause false = 1
  matrix : D.noise.matrix = respMatrix ε
  ε_pos : ∀ j, 0 < ε j
  ε_le : ∀ j, ε j ≤ 1 / 1000000
  sources : BrownianFiltration D.μ D.filtration D.noise.brownian

/-- The synchronously coupled run from values v₀, v₁: the same instance,
noise, world, reads and clocks; only the start changes. -/
def persRun (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) (v₀ v₁ : ℝ) :
    PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8) :=
  { D with start := fun _ ↦ persStartPhys v₀ v₁, start_measurable := measurable_const }

variable {D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)} {ε : Fin 8 → ℝ}

theorem persRun_driver (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) (v₀ v₁ : ℝ) (ω : Ω)
    (t : ℝ≥0) : ((persRun D v₀ v₁).globalData ω).driver t = (D.globalData ω).driver t := rfl

theorem PersProtocol.setup (P : PersProtocol D ε) (ω : Ω) {v₀ v₁ : ℝ} (h₀ : |v₀| ≤ 3)
    (h₁ : |v₁| ≤ 3) : PersSetup ((persRun D v₀ v₁).globalData ω) v₀ v₁ := by
  classical
  refine ⟨P.data, ?_, P.reads, P.focus_pause, P.action_pause, ?_, h₀, h₁⟩
  · intro t
    change (if D.Good ω then D.world (max t 0) _ ω else 0) = 0
    rw [P.world]
    split_ifs <;> rfl
  · rw [physicalGlobal_state_zero]; rfl

theorem PersProtocol.complete_run (P : PersProtocol D ε) (v₀ v₁ : ℝ) :
    (persRun D v₀ v₁).EvaluatedCompleteRun := by
  apply physicalBrownian_evaluatedCompleteRun
  change ∀ r : Unit → ℝ, 0 ≤ r → HasFDerivWithinAt D.data.presence
    (presenceDifferential D.data r) {r | 0 ≤ r} r
  rw [P.data]
  intro r _
  simpa [persData, presenceDifferential] using (hasFDerivAt_apply () r).hasFDerivWithinAt

theorem pers_driver_tube (P : PersProtocol D ε) (ω : Ω)
    (htube : ω ∈ rawTube D.noise.brownian ε (2 : ℝ≥0) (1 / 100000)) :
    PersNoise (D.globalData ω) := by
  classical
  intro t ht c
  have hle : t.toNNReal ≤ (2 : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht.2)
  by_cases hg : D.Good ω
  · have he : (D.globalData ω).driver t.toNNReal c =
        constantLoading (respMatrix ε) D.noise.brownian t.toNNReal ω c := by
      simp only [PhysicalNoiseData.globalData, hg, dite_eq_left, ite_true, ContinuousMap.coe_mk]
      change constantLoading D.noise.matrix D.noise.brownian t.toNNReal ω c = _
      rw [P.matrix]
    rw [he]
    unfold constantLoading respMatrix
    cases hs : respSource c with
    | none => simp
    | some k =>
      simp only [Option.some.injEq]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simpa using (htube k t.toNNReal hle).le
  · simp [PhysicalNoiseData.globalData, hg]

/-- The bank's five native certificates, evaluated: every usable-count and
activity comparison at D=2 the three 05.20 witnesses use. -/
structure PersBank (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) (ω : Ω) : Prop where
  drivers : ∀ v₀ v₁ t, ((persRun D v₀ v₁).globalData ω).driver t = D.driver.path t ω
  A_events : ∀ k : ℕ, (k : ℝ) ≤ 2 →
    ((((persRun D 3 (7 / 4)).globalData ω).native 2 true).search k).event = some ((k : ℝ), 0)
  B_events : ((((persRun D 1 (7 / 4)).globalData ω).native 2 true).search 0).event = some (0, 0) ∧
    ((((persRun D 1 (7 / 4)).globalData ω).native 2 true).search 1).event = some (1, 1)
  C_events : ∀ k : ℕ, (k : ℝ) ≤ 2 →
    ((((persRun D (-3) (7 / 4)).globalData ω).native 2 true).search k).event = some ((k : ℝ), 1)
  E_events : ∀ k : ℕ, (k : ℝ) ≤ 2 →
    ((((persRun D 0 (-3)).globalData ω).native 2 true).search k).event = some ((k : ℝ), 0)
  F_events : ∀ k : ℕ, (k : ℝ) ≤ 2 →
    ((((persRun D 3 (-3)).globalData ω).native 2 true).search k).event = some ((k : ℝ), 0)
  A0 : 57 / 100 ≤ mindActivity (((persRun D 3 (7 / 4)).globalData ω).state 2) 0
  A1 : mindActivity (((persRun D 3 (7 / 4)).globalData ω).state 2) 1 < 1 / 20
  B0 : 25 / 100 ≤ mindActivity (((persRun D 1 (7 / 4)).globalData ω).state 2) 0 ∧
    mindActivity (((persRun D 1 (7 / 4)).globalData ω).state 2) 0 ≤ 26 / 100
  B1 : 32 / 100 ≤ mindActivity (((persRun D 1 (7 / 4)).globalData ω).state 2) 1 ∧
    mindActivity (((persRun D 1 (7 / 4)).globalData ω).state 2) 1 ≤ 34 / 100
  C0 : mindActivity (((persRun D (-3) (7 / 4)).globalData ω).state 2) 0 < 17 / 100
  C1 : 43 / 100 ≤ mindActivity (((persRun D (-3) (7 / 4)).globalData ω).state 2) 1
  E0 : mindActivity (((persRun D 0 (-3)).globalData ω).state 2) 0 < 37 / 100
  E1 : mindActivity (((persRun D 0 (-3)).globalData ω).state 2) 1 < 1 / 20
  F0 : 57 / 100 ≤ mindActivity (((persRun D 3 (-3)).globalData ω).state 2) 0
  F1 : mindActivity (((persRun D 3 (-3)).globalData ω).state 2) 1 < 1 / 20
  EF_pulse : ∀ t ∈ Icc (0 : ℝ) 2, ((persRun D 0 (-3)).globalData ω).pulse t 0 = 1 ∧
    ((persRun D 3 (-3)).globalData ω).pulse t 0 = 1
  EF_drive : ∀ t ∈ Icc (0 : ℝ) 2,
    persDrive (((persRun D 0 (-3)).globalData ω).state t) (((persRun D 0 (-3)).globalData ω).pulse
        t) 0
      < persDrive (((persRun D 3 (-3)).globalData ω).state t)
        (((persRun D 3 (-3)).globalData ω).pulse t) 0

theorem pers_e2 : 1353 / 10000 < Real.exp (-2) ∧ Real.exp (-2) < 1354 / 10000 := by
  have h := exp_neg_one_bounds
  rw [exp_neg_two_eq]
  constructor <;> nlinarith [h.1, h.2]

theorem pers_bank_of (P : PersProtocol D ε) (ω : Ω) (hg : D.Good ω) (hn : PersNoise (D.globalData
    ω)) :
    PersBank D ω := by
  have e1 := exp_neg_one_bounds
  have e2 := pers_e2
  have hn' (v₀ v₁ : ℝ) : PersNoise ((persRun D v₀ v₁).globalData ω) := by
    intro t ht c; rw [persRun_driver]; exact hn t ht c
  have SA := P.setup ω (v₀ := 3) (v₁ := 7 / 4) (by norm_num) (by norm_num)
  have SB := P.setup ω (v₀ := 1) (v₁ := 7 / 4) (by norm_num) (by norm_num)
  have SC := P.setup ω (v₀ := -3) (v₁ := 7 / 4) (by norm_num) (by norm_num)
  have SE := P.setup ω (v₀ := 0) (v₁ := -3) (by norm_num) (by norm_num)
  have SF := P.setup ω (v₀ := 3) (v₁ := -3) (by norm_num) (by norm_num)
  have hS3 : persSal 3 = 9 / 10 := by norm_num [persSal]
  have hS0 : persSal 0 = 0 := by norm_num [persSal]
  have hS74 : persSal (7 / 4) = 49 / 65 := by norm_num [persSal]
  have hA := SA.single (hn' 3 (7 / 4)) 0 1 (by decide) (by norm_num; linarith)
    (by norm_num; linarith) (Or.inr (by norm_num; linarith))
  have hC := SC.single (hn' (-3) (7 / 4)) 1 0 (by decide) (by norm_num; linarith)
    (by norm_num; linarith) (Or.inl (by norm_num))
  have hE := SE.single (hn' 0 (-3)) 0 1 (by decide) (by norm_num; linarith)
    (by norm_num; linarith) (Or.inl (by norm_num))
  have hF := SF.single (hn' 3 (-3)) 0 1 (by decide) (by norm_num; linarith)
    (by norm_num; linarith) (Or.inl (by norm_num))
  have hB := SB.cycle (hn' 1 (7 / 4))
  obtain ⟨evA, -, A0l, -, A1⟩ := hA
  obtain ⟨evC, -, C1l, -, C0⟩ := hC
  obtain ⟨evE, pE, -, E0u, E1⟩ := hE
  obtain ⟨evF, pF, F0l, -, F1⟩ := hF
  obtain ⟨evB0, evB1, -, -, B0l, B0u, B1l, B1u⟩ := hB
  simp only [persStart_x, persStart_v] at A0l A1 C1l C0 E0u E1 F0l F1
  rw [hS74] at B1l B1u
  have hs1 : persSal 1 = 1 / 2 := by norm_num [persSal]
  rw [hs1] at B0l B0u
  norm_num [hS3, hS0, hS74] at A0l A1 C1l C0 E0u E1 F0l F1 B0l B0u B1l B1u
  have a1 := abs_le.mp A1
  have c0 := abs_le.mp C0
  have q1 := abs_le.mp E1
  have f1 := abs_le.mp F1
  refine ⟨fun v₀ v₁ t ↦ by rw [persRun_driver]; simp [PhysicalNoiseData.globalData, hg],
    evA, ⟨evB0, evB1⟩, evC, evE, evF, by linarith [e2.1], by linarith [e2.2],
    ⟨by linarith [e1.1, e2.1], by linarith [e1.2, e2.2]⟩,
    ⟨by linarith [e1.2, e2.1], by linarith [e1.1, e2.2]⟩, by linarith [e2.2],
    by linarith [e2.1], by linarith [e2.2], by linarith [e2.2], by linarith [e2.1],
    by linarith [e2.2], fun t ht ↦ ⟨(pE t ht).1, (pF t ht).1⟩, ?_⟩
  intro t ht
  have hgE := SE.global (hn' 0 (-3))
  have hgF := SF.global (hn' 3 (-3))
  have vE := (hgE t ht).1.v 0
  have vF := (hgF t ht).1.v 0
  simp only [persStart_v, ↓reduceIte] at vE vF
  have sE := abs_le.mp (persSal_near (v₀ := 0) (by norm_num) vE)
  have sF := abs_le.mp (persSal_near (v₀ := 3) (by norm_num) vF)
  rw [hS0] at sE
  rw [hS3] at sF
  simp only [persDrive, (pE t ht).1, (pF t ht).1, one_mul]
  linarith

/-- The usable count at required activity a: contents with x_i(D) ≥ a. -/
def persCount (s : RespState) (a : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin 2 ↦ a ≤ mindActivity s i)).card

theorem persCount_zero {s : RespState} {a : ℝ} (h0 : mindActivity s 0 < a)
    (h1 : mindActivity s 1 < a) : persCount s a = 0 := by
  unfold persCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; fin_cases i
  · exact not_le.mpr h0
  · exact not_le.mpr h1

theorem persCount_one {s : RespState} {a : ℝ} (h0 : a ≤ mindActivity s 0)
    (h1 : mindActivity s 1 < a) : persCount s a = 1 := by
  unfold persCount
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext i; fin_cases i
  · simp [h0]
  · simp [not_le.mpr h1]

theorem persCount_two {s : RespState} {a : ℝ} (h0 : a ≤ mindActivity s 0)
    (h1 : a ≤ mindActivity s 1) : persCount s a = 2 := by
  unfold persCount
  rw [Finset.filter_true_of_mem (fun i _ ↦ by fin_cases i <;> assumption)]
  rfl

/-- The bank on the original sources: on one measurable event of probability
at least 1-16exp(-25) all five native certificates hold. -/
theorem pers_native (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : PersProtocol D ε) :
    (∀ v₀ v₁, (persRun D v₀ v₁).EvaluatedCompleteRun) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 16 * Real.exp (-25) ≤ D.μ.real E
        ∧ ∀ ω ∈ E, PersBank D ω := by
  have hm : MeasurableSet {ω | D.Good ω} :=
    (D.filtration.le 0) _ (physicalBrownian_good_measurable D)
  have hbill := finite_tube_failure_uniform D.noise.brownian P.sources.brownian ε P.ε_pos
    (1 / 1000000) (by norm_num) P.ε_le (2 : ℝ≥0) (by norm_num) (1 / 100000) (by norm_num)
  obtain ⟨E, hE, hp, hs⟩ := measurable_success_core D.μ
    (rawTube D.noise.brownian ε (2 : ℝ≥0) (1 / 100000)) {ω | D.Good ω} hm
    (physicalBrownian_good_ae D) _ hbill
  refine ⟨P.complete_run, E, hE, ?_, fun ω hω ↦ pers_bank_of P ω (hs hω).2
    (pers_driver_tube P ω (hs hω).1)⟩
  have e : (2 : ℝ) * Fintype.card (Fin 8) * Real.exp (-(1 / 100000 : ℝ) ^ 2 /
      (2 * (1 / 1000000) ^ 2 * ((2 : ℝ≥0) : ℝ))) = 16 * Real.exp (-25) := by
    simp only [Fintype.card_fin, NNReal.coe_ofNat]; norm_num
  linarith

end
end MindFormal.A908NativePairs
