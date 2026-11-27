import MindFormal.Run.A630TwoRaces.Coefficients
import MindTag
set_option linter.style.header false

/-! L633: the explicitly held passage derivatives and fixed-state partials.
The statements retain their named branch conditions and make no coupled-path order claim. -/
namespace MindFormal.A630TwoRaces
noncomputable section
open Set GroupsWorld
open scoped BigOperators

/-- 03.20.34. P: the fixed-target/value/feedback comparison TR1.3.
H: positive activity rate and start below requirement. C: on the whole finite
crossing branch the target derivative is the printed negative fraction and
passage time strictly decreases. These are auxiliary held comparisons. -/
@[clause "03.20" 34]
theorem result_03_20_34_L633 {ν z h : ℝ} (hν : 0 < ν) (hzh : z < h) :
    (∀ T, h < T → HasDerivAt (fun s ↦ passageTime ν s z h)
      ((z - h) / (ν * (T - z) * (T - h))) T) ∧
    StrictAntiOn (fun T ↦ passageTime ν T z h) (Ioi h) :=
  ⟨fun _ hhT ↦ crossing_target_derivative hν hzh hhT, crossing_target_strictAnti hν hzh⟩

/-- 03.20.35. P: TR1.3's held comparison. H: positive rate and requirement
below target. C: the printed start derivative and strict decrease on the
entire finite crossing branch; no noisy-trajectory derivative is asserted. -/
@[clause "03.20" 35]
theorem result_03_20_35_L633 {ν T h : ℝ} (hν : 0 < ν) (hhT : h < T) :
    (∀ z, z < h → HasDerivAt (fun s ↦ passageTime ν T s h)
      (-1 / (ν * (T - z))) z) ∧
    StrictAntiOn (fun z ↦ passageTime ν T z h) (Iio h) :=
  ⟨fun _ hzh ↦ crossing_start_derivative hν hzh hhT, crossing_start_strictAnti hν hhT⟩

/-- 03.20.36. P: TR1.3's held comparison. H: positive rate. C: for every
requirement strictly between start and target the printed derivative is
positive and passage time strictly increases throughout that finite branch. -/
@[clause "03.20" 36]
theorem result_03_20_36_L633 {ν T z : ℝ} (hν : 0 < ν) :
    (∀ h ∈ Ioo z T, HasDerivAt (fun s ↦ passageTime ν T z s)
      (1 / (ν * (T - h))) h) ∧
    StrictMonoOn (fun h ↦ passageTime ν T z h) (Ioo z T) :=
  ⟨fun _ hh ↦ crossing_requirement_derivative hν hh.1 hh.2,
    crossing_requirement_strictMono hν⟩

/-- 03.20.40. P: the full, fixed transformed raw-input array, including all
pool contents. H: nonnegative supports and a positive original background.
C: raising sigma lowers or preserves every clipped target. -/
@[clause "03.20" 40]
theorem result_03_20_40_L633 {N : ℕ} {σ σ' g : ℝ} (hσ : 0 < σ) (hσσ' : σ ≤ σ')
    (K : Fin N → ℝ) (hK : ∀ i, 0 ≤ K i) :
    ∀ i, normalizedTarget σ' g K i ≤ normalizedTarget σ g K i :=
  sigma_antitone hσ hσσ' K hK

/-- 03.20.41. P: the complete fixed input pool. H: g is increased.
C: every rectified target decreases or stays equal, including its zero branch. -/
@[clause "03.20" 41]
theorem result_03_20_41_L633 {N : ℕ} {σ g g' : ℝ} (hgg' : g ≤ g') (K : Fin N → ℝ) :
    ∀ i, normalizedTarget σ g' K i ≤ normalizedTarget σ g K i := g_antitone hgg' K

/-- 03.20.42. P: I's adjustment with fixed target and activity. H: the
original rate is positive and the new rate is larger. C: the adjustment is
scaled by their ratio; the increase has the sign of target minus activity. -/
@[clause "03.20" 42]
theorem result_03_20_42_L633 {ν ν' : ℝ} (hν : 0 < ν) (hν' : ν ≤ ν') (T x : ℝ) :
    ν' * (T - x) = (ν' / ν) * (ν * (T - x)) ∧
      (x ≤ T → ν * (T - x) ≤ ν' * (T - x)) ∧
      (T ≤ x → ν' * (T - x) ≤ ν * (T - x)) := by
  have h := signed_scale (e := T - x) hν hν'
  exact ⟨h.1, fun hx ↦ h.2.1 (sub_nonneg.mpr hx), fun hx ↦ h.2.2 (sub_nonpos.mpr hx)⟩

/-- 03.20.48. P: TR1.22's solved row, holding activity, presence and load fixed.
H: positive activity, 0<beta<1, and nonnegative presence/load. C: the exact
drive derivative is nonnegative and the solved row is nondecreasing in drive. -/
@[clause "03.20" 48]
theorem result_03_20_48_L633 {β x C χ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hx : 0 < x) (hC : 0 ≤ C) (hχ : 0 ≤ χ) :
    (∀ e, HasDerivAt (solvedRow β x C χ)
      (C * (1 - β) / (β * x + (1 - β) * χ)) e) ∧ Monotone (solvedRow β x C χ) := by
  have hD : 0 < β * x + (1 - β) * χ := by positivity
  refine ⟨fun e ↦ solvedRow_drive_derivative β x C χ e, ?_⟩
  exact monotone_of_hasDerivAt_nonneg (fun e ↦ solvedRow_drive_derivative β x C χ e)
    (fun _ ↦ div_nonneg (mul_nonneg hC (sub_pos.mpr hβ1).le) hD.le)

/-- 03.20.52. P: the positive-activity solved row, with x, C, chi and drive
fixed. H: its positive-activity branch and 0<beta<1. C: the complete printed
beta derivative; its sign is retained through chi minus drive. -/
@[clause "03.20" 52]
theorem result_03_20_52_L633 {β x χ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hx : 0 < x) (hχ : 0 ≤ χ) (C e : ℝ) :
    HasDerivAt (fun b ↦ solvedRow b x C χ e)
      (C * x * (χ - e) / (β * x + (1 - β) * χ)^2) β := by
  exact solvedRow_beta_derivative (ne_of_gt (by positivity))

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- 03.20.45. P: the full coefficient at one fixed state and input, with
any focus-mode change. H: none beyond that hold. C: the exact II increment
in each row and no instantaneous III change. A one-content onset has zero
drive change in all other rows; the complete moving gain is retained. -/
@[clause "03.20" 45]
theorem result_03_20_45_L633 (d : MindDriftData (Fin N) n T Λ) (u q q' : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) :
    (∀ i j, assembledDrift d u q' s (.inl (i, j)) - assembledDrift d u q s (.inl (i, j)) =
      (1 - d.β) * d.presence (mindTrace s j) *
        (d.drive (u i) (q' i) (mindValue s i) - d.drive (u i) (q i) (mindValue s i)) *
          gainAt d u s) ∧
    (∀ i b a, assembledDrift d u q' s (.inr (.inr (.inl (i, b, a)))) =
      assembledDrift d u q s (.inr (.inr (.inl (i, b, a))))) := onset_writers d u q q' s

/-- 03.20.51. P: the actual complete relation coefficient at a fixed
state, input and mode. H: only beta is varied. C: its derivative is
[x_i(C_j-W_ij)-C_j E_i] times the unchanged complete surprise gain;
both writers and all prediction contributors remain. -/
@[clause "03.20" 51]
theorem result_03_20_51_L633 (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    HasDerivAt (fun b ↦ assembledDrift {d with β := b} u q s (.inl (i, j)))
      ((mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j) -
        d.presence (mindTrace s j) *
          (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)) *
            gainAt d u s) d.β :=
  complete_writer_beta_derivative (mindActivity s i) (d.presence (mindTrace s j))
    (mindRelation s i j)
    (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)
    (gainAt d u s) d.β

variable [Fintype T]

/-- 03.20.53. P: D4 at fixed state. H: its original trace rate is
positive and the new rate is larger. C: the actual signed trace coefficient
is scaled toward activity; no residue or later race direction is inferred. -/
@[clause "03.20" 53]
theorem result_03_20_53_L633 {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (l : Λ)
    {newRate : ℝ} (hRate : I.rate l ≤ newRate) :
    let D := assembledDrift I.drift u q s (.inr (.inr (.inr (i, l))))
    newRate * (mindActivity s i - mindTrace s i l) = (newRate / I.rate l) * D ∧
      (mindTrace s i l ≤ mindActivity s i →
        D ≤ newRate * (mindActivity s i - mindTrace s i l)) ∧
      (mindActivity s i ≤ mindTrace s i l →
        newRate * (mindActivity s i - mindTrace s i l) ≤ D) := by
  exact result_03_20_42_L633 (A.rate_positive l) hRate _ _

/-- 03.20.55. P: the full native III coefficient at any state.
H: positive presence and the admitted positive coordinate learning rate.
C: its positive, negative and zero signs are exactly those of the same
response coordinate at the full moving vector surprise. -/
@[clause "03.20" 55]
theorem result_03_20_55_L633 {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T)
    (hi : 0 < I.presence (mindTrace s i)) :
    let D := assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a))))
    (0 < D ↔ 0 < I.response (assembledResidual I.drift u s a) b) ∧
    (D < 0 ↔ I.response (assembledResidual I.drift u s a) b < 0) ∧
    (D = 0 ↔ I.response (assembledResidual I.drift u s a) b = 0) :=
  value_writer_sign A u q s i b a hi

/-- 03.20.56. P: the complete fixed-state II bracket. H: positive
original gain and a larger gain. C: the whole signed drift scales by the
gain ratio, increasing a nonnegative drift and decreasing a negative one. -/
@[clause "03.20" 56]
theorem result_03_20_56_L633 {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N)
    {M : ℝ} (hM : gainAt I.drift u s ≤ M) :
    let B := rowBracket I.drift u q s i j
    let D := assembledDrift I.drift u q s (.inl (i, j))
    B * M = (M / gainAt I.drift u s) * D ∧
      (0 ≤ B → D ≤ B * M) ∧ (B ≤ 0 → B * M ≤ D) := by
  have h := signed_scale (a := gainAt I.drift u s) (e := rowBracket I.drift u q s i j)
    (A.gain_positive _ (fun _ _ ↦ abs_nonneg _)) hM
  simpa only [relation_coefficient, mul_comm] using h

end
end MindFormal.A630TwoRaces
