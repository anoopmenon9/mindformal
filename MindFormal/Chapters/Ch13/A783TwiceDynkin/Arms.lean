import MindFormal.Run.A783TwiceDynkin.Conditional
import MindFormal.Chapters.Ch13.A783TwiceDynkin.Coefficients
set_option linter.style.header false

/-! **The three input arms of 03.11 and 13.12, and their forecast means.** Three complete native
experiments of the same mind on one ground share a preparation, the history up to the cut, the
focus pulse and the covariance at matched states; they differ only in one nonprimary input,
whose transformed input moves by `-h, 0, h` on the local region. Each arm's conditional forecast
mean given the cut is its own H01 expansion; the expansions share everything but the second
coefficient, whose arm difference is `ν λ (1 + η_* S₂) z H / (P (P + z))`. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

/-- The arm offsets of the changed transformed input: decrement, unchanged, increment. -/
def armShift (h : ℝ) : Fin 3 → ℝ := ![-h, 0, h]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}

/-- **The common local conditions of 03.11 and 13.12 for three input arms** of member `a` after
the cut `c`: the arms' complete native experiments `E 0, E 1, E 2` (decrement, unchanged,
increment) run the same admitted mind with only activity reflected; each has a local protocol
(constant input, a preparation known at the cut, a compact physical region with negative focus
guards); the preparation, region, focus pulse, the path at the cut on the preparation (common
history) and the full covariance at matched states (`covariance`) are common; the inputs agree
off one nonprimary channel `ch`, whose transformed input moves by `-h, 0, h` on the region
(local affine input). Presence is the trace `r_{l₀}` (`c(r) = r`) at rate `λ > 0` (linear trace);
`ℓ` projects the response linearly, `ℓᵀ[η ⊙ k(z)] = η_* ℓᵀ z`, `η_* > 0`, at the horizon `τv`
(projected linear response). The declared read is bounded and measurable and is the forecast
`Π = Σ r_i w_i` on the region; the normal derivative of its first generator image vanishes on
every activity face in the region (13.12's local domain premise). -/
structure ForecastSetting
    (E : Fin 3 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (c m : ℝ≥0) where
  Q : ∀ i, Protocol (E i) a c m
  m_pos : 0 < m
  floor : ∀ i, A674GeneralNoise.FloorOnly (E i)
  mind : ∀ i, (E i).observed.member a = (E 1).observed.member a
  prep : ∀ i, (Q i).P = (Q 1).P
  region : ∀ i, (Q i).U = (Q 1).U
  mode : ∀ i, (Q i).mode = (Q 1).mode
  history : ∀ i, ∀ ω ∈ (Q 1).P, (E i).observed.path a c ω = (E 1).observed.path a c ω
  covariance : ∀ i, ∀ x ∈ (Q 1).U, (Q i).cov x = (Q 1).cov x
  ch : Fin (N a)
  nonprimary : ch ∉ ((E 1).observed.member a).primary
  off : ∀ i j, j ≠ ch → (Q i).input j = (Q 1).input j
  h : ℝ
  h_pos : 0 < h
  shift : ∀ i, ∀ x ∈ (Q 1).U,
    assembledInputs ((E 1).observed.member a).drift (Q i).input (Q 1).mode x ch =
      assembledInputs ((E 1).observed.member a).drift (Q 1).input (Q 1).mode x ch + armShift h i
  l₀ : Λ a
  presence : ((E 1).observed.member a).presence = fun r ↦ r l₀
  rate_pos : 0 < ((E 1).observed.member a).rate l₀
  τv : V a
  ℓ : Fin (n a) → ℝ
  ηs : ℝ
  ηs_pos : 0 < ηs
  response : ∀ z, ∑ b, ℓ b * (((E 1).observed.member a).η b *
    ((E 1).observed.member a).response z b) = ηs * ∑ b, ℓ b * z b
  read : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ
  read_measurable : Measurable read
  read_bounded : ∃ M, ∀ x, |read x| ≤ M
  read_eq : ∀ x ∈ (Q 1).U, read x = forecast ℓ τv l₀ x
  face : ∀ x ∈ (Q 1).U, ∀ j, mindActivity x j = 0 →
    stateFirst (forecastImage (((E 1).observed.member a).rate l₀) ηs
      (∑ b, ℓ b * ((E 1).observed.member a).drift.reward (Q 1).input b)
      (((E 1).observed.member a).τ τv) ℓ τv l₀) x (.inr (.inl j)) = 0


/-- **The printed local conditions of 03.11 and 13.12 with 03.11's positive branch**: the common
conditions, and on the preparation's states the active set contains `ch` in every arm, every other
target is below the floor in every arm, `h ≤ J_ch` and `H > 0`. -/
structure ForecastArms
    (E : Fin 3 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)
    (c m : ℝ≥0) extends ForecastSetting E a c m where
  active : MindState (Fin (N a)) (n a) (V a) (Λ a) → Finset (Fin (N a))
  active_ch : ∀ x ∈ (Q 1).K, ch ∈ active x
  branch_on : ∀ x ∈ (Q 1).K, ∀ i, ∀ j ∈ active x,
    0 < (assembledInputs ((E 1).observed.member a).drift (Q 1).input (Q 1).mode x j +
      if j = ch then armShift h i else 0) / (pool ((E 1).observed.member a).activity.σ
        (assembledInputs ((E 1).observed.member a).drift (Q 1).input (Q 1).mode x) +
          armShift h i) - ((E 1).observed.member a).activity.g
  branch_off : ∀ x ∈ (Q 1).K, ∀ i, ∀ j ∉ active x,
    (assembledInputs ((E 1).observed.member a).drift (Q 1).input (Q 1).mode x j +
      if j = ch then armShift h i else 0) / (pool ((E 1).observed.member a).activity.σ
        (assembledInputs ((E 1).observed.member a).drift (Q 1).input (Q 1).mode x) +
          armShift h i) - ((E 1).observed.member a).activity.g ≤ 0
  h_le : ∀ x ∈ (Q 1).K,
    h ≤ assembledInputs ((E 1).observed.member a).drift (Q 1).input (Q 1).mode x ch
  H_pos : ∀ x ∈ (Q 1).K,
    0 < pool ((E 1).observed.member a).activity.σ
        (assembledInputs ((E 1).observed.member a).drift (Q 1).input (Q 1).mode x) *
        projValue ℓ τv x ch -
      ∑ j ∈ active x, projValue ℓ τv x j *
        assembledInputs ((E 1).observed.member a).drift (Q 1).input (Q 1).mode x j

variable {E : Fin 3 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {c m : ℝ≥0}

namespace ForecastSetting
variable (S : ForecastSetting E a c m)

/-- The common mind. -/
abbrev inst (_S : ForecastSetting E a c m) : EquationInstance (N a) (n a) (V a) (Λ a) J :=
  (E 1).observed.member a

/-- The transformed inputs of the unchanged arm at a state. -/
def inputs (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) : Fin (N a) → ℝ :=
  assembledInputs S.inst.drift (S.Q 1).input (S.Q 1).mode x

/-- The pool `P` at a state. -/
def poolAt (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) : ℝ :=
  pool S.inst.activity.σ (S.inputs x)

/-- The delivered projection `d = ℓᵀ κ(u_B)` of the unchanged arm. -/
def delivered : ℝ := ∑ b, S.ℓ b * S.inst.drift.reward (S.Q 1).input b

/-- The forecast's first generator image. -/
def imageRead : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ :=
  forecastImage (S.inst.rate S.l₀) S.ηs S.delivered (S.inst.τ S.τv) S.ℓ S.τv S.l₀

/-- The bounded C² copy of the forecast near the region. -/
def readCopy : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ :=
  Classical.choose (exists_local_copy (S.Q 1).U_compact (forecast_contDiff S.ℓ S.τv S.l₀))

/-- The bounded C² copy of the forecast's first image near the region. -/
def imageCopy : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ :=
  Classical.choose (exists_local_copy (S.Q 1).U_compact
    (forecastImage_contDiff (S.inst.rate S.l₀) S.ηs S.delivered (S.inst.τ S.τv) S.ℓ S.τv S.l₀))

theorem readCopy_spec : ContDiff ℝ 2 S.readCopy ∧ (∃ M, ∀ x, |S.readCopy x| ≤ M) ∧
    (∃ C₁, ∀ x i, |stateFirst S.readCopy x i| ≤ C₁) ∧
    (∃ C₂, ∀ x i k, |stateSecond S.readCopy x i k| ≤ C₂) ∧
    ∀ x ∈ (S.Q 1).U, S.readCopy x = forecast S.ℓ S.τv S.l₀ x ∧
      (∀ i, stateFirst S.readCopy x i = stateFirst (forecast S.ℓ S.τv S.l₀) x i) ∧
      ∀ i k, stateSecond S.readCopy x i k = stateSecond (forecast S.ℓ S.τv S.l₀) x i k :=
  Classical.choose_spec (exists_local_copy (S.Q 1).U_compact (forecast_contDiff S.ℓ S.τv S.l₀))

theorem imageCopy_spec : ContDiff ℝ 2 S.imageCopy ∧ (∃ M, ∀ x, |S.imageCopy x| ≤ M) ∧
    (∃ C₁, ∀ x i, |stateFirst S.imageCopy x i| ≤ C₁) ∧
    (∃ C₂, ∀ x i k, |stateSecond S.imageCopy x i k| ≤ C₂) ∧
    ∀ x ∈ (S.Q 1).U, S.imageCopy x = S.imageRead x ∧
      (∀ i, stateFirst S.imageCopy x i = stateFirst S.imageRead x i) ∧
      ∀ i k, stateSecond S.imageCopy x i k = stateSecond S.imageRead x i k :=
  Classical.choose_spec (exists_local_copy (S.Q 1).U_compact
    (forecastImage_contDiff (S.inst.rate S.l₀) S.ηs S.delivered (S.inst.τ S.τv) S.ℓ S.τv S.l₀))

theorem armShift_ge (h : ℝ) (hh : 0 ≤ h) (i : Fin 3) : -h ≤ armShift h i := by
  fin_cases i <;> simp [armShift] <;> linarith

/-- An arm's transformed inputs on the region: the unchanged arm's, with `ch` moved. -/
theorem inputs_arm (i : Fin 3) {x : MindState (Fin (N a)) (n a) (V a) (Λ a)} (hx : x ∈ (S.Q 1).U) :
    assembledInputs S.inst.drift (S.Q i).input (S.Q 1).mode x =
      fun j ↦ S.inputs x j + if j = S.ch then armShift S.h i else 0 := by
  funext j
  by_cases hj : j = S.ch
  · subst hj
    simp only [ite_true]
    exact S.shift i x hx
  · simp only [hj, ite_false, add_zero, inputs, assembledInputs, rawInput, S.off i j hj]

theorem drift_eq (i : Fin 3) :
    (S.Q i).drift = assembledDrift S.inst.drift (S.Q i).input (S.Q 1).mode := by
  unfold Protocol.drift
  rw [S.mind i, S.mode i]

theorem reward_eq (i : Fin 3) :
    S.inst.drift.reward (S.Q i).input = S.inst.drift.reward (S.Q 1).input := by
  simp only [EquationInstance.drift]
  congr 1
  funext k
  exact S.off i k.val fun h ↦ S.nonprimary (h ▸ k.property)

theorem cov_trace_row (i : Fin 3) (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) (j : Fin (N a))
    (l : Λ a) (k : Coord N n V Λ a) : (S.Q i).cov x (.inr (.inr (.inr (j, l)))) k = 0 := by
  simp only [Protocol.cov, ((E i).admitted a).trace_noise_zero, zero_mul, Finset.sum_const_zero]

theorem cov_trace_col (i : Fin 3) (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) (j : Fin (N a))
    (l : Λ a) (k : Coord N n V Λ a) : (S.Q i).cov x k (.inr (.inr (.inr (j, l)))) = 0 := by
  simp only [Protocol.cov, ((E i).admitted a).trace_noise_zero, mul_zero, Finset.sum_const_zero]

/-- **Every arm's generator sends the read's copy to the forecast's first image on the region.** -/
theorem gen_read (i : Fin 3) {x : MindState (Fin (N a)) (n a) (V a) (Λ a)} (hx : x ∈ (S.Q 1).U) :
    gen (S.Q i).drift (S.Q i).cov S.readCopy x = S.imageRead x := by
  obtain ⟨-, -, -, -, hcopy⟩ := S.readCopy_spec
  obtain ⟨-, h1, h2⟩ := hcopy x hx
  rw [gen_congr _ _ h1 h2, S.drift_eq i,
    gen_forecast_drift S.inst S.presence S.response _ _ _ x ((S.Q 1).physical x hx)
      (fun j k ↦ S.cov_trace_row i x j S.l₀ k) (fun j k ↦ S.cov_trace_col i x j S.l₀ k),
    S.reward_eq i]
  rfl

/-- The arm's second coefficient against the unchanged arm's, on the common covariance. -/
def coef (i : Fin 3) (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) : ℝ :=
  gen (S.Q i).drift (S.Q 1).cov S.imageCopy x - gen (S.Q 1).drift (S.Q 1).cov S.imageCopy x

theorem coef_continuousOn (i : Fin 3) : ContinuousOn (S.coef i) (S.Q 1).U := by
  have hG := S.imageCopy_spec.1
  have hβ := (S.Q i).drift_continuousOn
  rw [S.region i] at hβ
  exact (gen_continuousOn hβ (S.Q 1).cov_continuousOn hG).sub
    (gen_continuousOn (S.Q 1).drift_continuousOn (S.Q 1).cov_continuousOn hG)

/-- **The arm coefficient in targets**, on the region:
`ν λ (1 + η_* S₂) Σ_j w_j (T_j(z) - T_j(0))`. -/
theorem coef_targets (i : Fin 3) {x : MindState (Fin (N a)) (n a) (V a) (Λ a)}
    (hxU : x ∈ (S.Q 1).U) :
    S.coef i x = S.inst.activity.ν * (S.inst.rate S.l₀ *
      (1 + S.ηs * ∑ k, mindTrace x k S.l₀ ^ 2)) * ∑ j, projValue S.ℓ S.τv x j *
        (normalizedTarget S.inst.activity.σ S.inst.activity.g
          (assembledInputs S.inst.drift (S.Q i).input (S.Q 1).mode x) j -
          normalizedTarget S.inst.activity.σ S.inst.activity.g (S.inputs x) j) := by
  obtain ⟨-, -, -, -, hcopy⟩ := S.imageCopy_spec
  obtain ⟨-, h1, -⟩ := hcopy x hxU
  unfold coef
  rw [S.drift_eq i, S.drift_eq 1]
  rw [gen_arm_difference S.inst S.ch S.nonprimary (S.off i) (S.Q 1).cov S.imageCopy x
    fun p ↦ by rw [h1, imageRead, forecastImage_relation]]
  simp only [h1, imageRead, forecastImage_activity]
  have hJ1 : assembledInputs S.inst.drift (S.Q 1).input (S.Q 1).mode x = S.inputs x := rfl
  rw [hJ1, mul_assoc]
  congr 1
  set cc := S.inst.rate S.l₀ * (1 + S.ηs * ∑ k, mindTrace x k S.l₀ ^ 2)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The conditional forecast mean of arm `i` at `c + t`, given the cut. -/
def mean (i : Fin 3) (t : ℝ≥0) : Ω → ℝ :=
  condExp (ℱ c) μ (fun ω ↦ S.read ((E i).observed.path a (c + t) ω))

/-- The part of the three expansions common to every arm. -/
def common (t : ℝ≥0) (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) : ℝ :=
  S.read x + t * S.imageCopy x + (t : ℝ) ^ 2 / 2 * gen (S.Q 1).drift (S.Q 1).cov S.imageCopy x

theorem gen_cov_congr {I : Type*} [Fintype I] [DecidableEq I] (β : (I → ℝ) → I → ℝ)
    {α α' : (I → ℝ) → I → I → ℝ} (F : (I → ℝ) → ℝ) {x : I → ℝ} (h : α x = α' x) :
    gen β α F x = gen β α' F x := by
  simp only [gen, h]

/-- **One arm's H01 expansion of its conditional forecast mean**, at the common cut state. -/
theorem arm_bound (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (i : Fin 3) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ (S.Q 1).P →
      |S.mean i t ω - (S.common t ((E 1).observed.path a c ω) +
        (t : ℝ) ^ 2 / 2 * S.coef i ((E 1).observed.path a c ω))| ≤ ε * (t : ℝ) ^ 2 := by
  obtain ⟨Mf, hMf⟩ := S.read_bounded
  obtain ⟨hφ, ⟨Mφ, hMφ⟩, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, hφU⟩ := S.readCopy_spec
  obtain ⟨hG, ⟨MG, hMG⟩, ⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩, hGU⟩ := S.imageCopy_spec
  have hU : ∀ x ∈ (S.Q i).U, x ∈ (S.Q 1).U := fun x hx ↦ S.region i ▸ hx
  obtain ⟨t₀, ht₀, hb⟩ := h01_cond hnull (S.floor i) (S.Q i) S.m_pos S.read_measurable hMf hφ hMφ
    hC₁ hC₂ (fun x hx ↦ (S.read_eq x (hU x hx)).trans (hφU x (hU x hx)).1.symm)
    (fun x hx ↦ ((hGU x (hU x hx)).1.trans (S.gen_read i (hU x hx)).symm))
    (fun x hx k hk _ ↦ by
      obtain ⟨j, rfl⟩ := hk
      rw [(hφU x (hU x hx)).2.1, forecast_activity])
    hG hMG hD₁ hD₂
    (fun x hx k hk hx0 ↦ by
      obtain ⟨j, rfl⟩ := hk
      rw [(hGU x (hU x hx)).2.1]
      exact S.face x (hU x hx) j hx0)
    hε
  refine ⟨t₀, ht₀, fun t ht0 htt ↦ ?_⟩
  filter_upwards [hb t ht0 htt] with ω hω hωP
  have hP : ω ∈ (S.Q i).P := (S.prep i).symm ▸ hωP
  have hpath := S.history i ω hωP
  have hxU : (E 1).observed.path a c ω ∈ (S.Q 1).U :=
    (S.Q 1).margin _ ((S.Q 1).prep_state ω hωP) _ (by rw [dist_self]; exact (S.Q 1).δ.coe_nonneg)
  have hcov := gen_cov_congr (S.Q i).drift S.imageCopy (S.covariance i _ hxU)
  have := hω hP
  rw [hpath, hcov] at this
  refine (le_of_eq ?_).trans this
  unfold mean common coef
  congr 1
  ring

end ForecastSetting

namespace ForecastArms
variable (S : ForecastArms E a c m)

/-- 03.11's `H = P w_ch - Σ_{j ∈ K} w_j J_j` at a state. -/
def branchH (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) : ℝ :=
  S.poolAt x * projValue S.ℓ S.τv x S.ch - ∑ j ∈ S.active x, projValue S.ℓ S.τv x j * S.inputs x j

theorem pool_gt (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) (hx : x ∈ (S.Q 1).K) :
    S.h < S.poolAt x := by
  have hJ : ∀ j, 0 ≤ S.inputs x j := fun j ↦ S.inst.drift.transform.nonneg _
  have hle : S.inputs x S.ch ≤ ∑ j, S.inputs x j :=
    Finset.single_le_sum (fun j _ ↦ hJ j) (Finset.mem_univ _)
  have h1 : S.h ≤ S.inputs x S.ch := S.h_le x hx
  have hσ : 0 < S.inst.activity.σ := S.inst.activity.σ_pos
  have hp : S.poolAt x = S.inst.activity.σ + ∑ j, S.inputs x j := rfl
  rw [hp]
  linarith

/-- **The arm coefficient on the preparation's states**: `ν λ (1 + η_* S₂) z H / (P (P + z))`. -/
theorem coef_eq (i : Fin 3) {x : MindState (Fin (N a)) (n a) (V a) (Λ a)} (hx : x ∈ (S.Q 1).K) :
    S.coef i x = S.inst.activity.ν * (S.inst.rate S.l₀ *
      (1 + S.ηs * ∑ k, mindTrace x k S.l₀ ^ 2)) *
        (armShift S.h i * S.branchH x / (S.poolAt x * (S.poolAt x + armShift S.h i))) := by
  have hxU : x ∈ (S.Q 1).U :=
    (S.Q 1).margin x hx x (by rw [dist_self]; exact (S.Q 1).δ.coe_nonneg)
  obtain ⟨-, -, -, -, hcopy⟩ := S.imageCopy_spec
  obtain ⟨-, h1, -⟩ := hcopy x hxU
  unfold ForecastSetting.coef
  rw [S.drift_eq i, S.drift_eq 1]
  rw [gen_arm_difference S.inst S.ch S.nonprimary (S.off i) (S.Q 1).cov S.imageCopy x
    fun p ↦ by rw [h1, ForecastSetting.imageRead, forecastImage_relation]]
  simp only [h1, ForecastSetting.imageRead, forecastImage_activity]
  rw [S.inputs_arm i hxU]
  have hJ1 : assembledInputs S.inst.drift (S.Q 1).input (S.Q 1).mode x = S.inputs x := rfl
  rw [hJ1]
  have hP := S.pool_gt x hx
  have hPz : 0 < S.poolAt x + armShift S.h i := by
    have := ForecastSetting.armShift_ge S.h S.h_pos.le i
    linarith
  have h0 : armShift S.h 1 = 0 := by simp [armShift]
  have hb := branch_difference S.inst.activity.σ S.inst.activity.g (S.inputs x)
    (projValue S.ℓ S.τv x) S.ch (S.active x) (S.active_ch x hx) (armShift S.h i)
    (S.h_pos.trans hP) hPz
    (fun j hj ↦ by
      have := S.branch_on x hx 1 j hj
      simp only [h0, ite_self, add_zero] at this
      exact this)
    (fun j hj ↦ S.branch_on x hx i j hj)
    (fun j hj ↦ by
      have := S.branch_off x hx 1 j hj
      simp only [h0, ite_self, add_zero] at this
      exact this)
    (fun j hj ↦ S.branch_off x hx i j hj)
  have hfac : ∑ j, S.inst.rate S.l₀ * (1 + S.ηs * ∑ k, mindTrace x k S.l₀ ^ 2) *
      projValue S.ℓ S.τv x j * (normalizedTarget S.inst.activity.σ S.inst.activity.g
        (fun j ↦ S.inputs x j + if j = S.ch then armShift S.h i else 0) j -
        normalizedTarget S.inst.activity.σ S.inst.activity.g (S.inputs x) j) =
      S.inst.rate S.l₀ * (1 + S.ηs * ∑ k, mindTrace x k S.l₀ ^ 2) *
        ∑ j, projValue S.ℓ S.τv x j * (normalizedTarget S.inst.activity.σ S.inst.activity.g
          (fun j ↦ S.inputs x j + if j = S.ch then armShift S.h i else 0) j -
          normalizedTarget S.inst.activity.σ S.inst.activity.g (S.inputs x) j) := by
    set cc := S.inst.rate S.l₀ * (1 + S.ηs * ∑ k, mindTrace x k S.l₀ ^ 2)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac, hb]
  simp only [branchH, ForecastSetting.poolAt]
  ring

end ForecastArms

end
end MindFormal.A783TwiceDynkin
