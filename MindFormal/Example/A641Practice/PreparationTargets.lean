import MindFormal.Example.A641Practice.PreparationExperiment

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def raw (ε noise : ℝ) (s : State) (u q : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  rawInput (fun j ↦ (mind ε noise).drift.drive (u j) (q j) (mindValue s j))
    (fun j ↦ (mind ε noise).drift.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i

theorem raw_eq (ε noise : ℝ) (s : State) (u q : Fin 6 → ℝ) (i : Fin 6) :
    raw ε noise s u q i=PageFamily.drive ε (u i) (q i) (mindValue s i)+
      ∑ j,mindRelation s i j*mindActivity s j := by
  simp [raw,rawInput,mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,data]

theorem transform_eq (ε noise z : ℝ) : (mind ε noise).drift.transform.ψ z=max z 0 := rfl

theorem sigma_eq (ε noise : ℝ) : (mind ε noise).drift.activity.σ=1 := by
  norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,data]

theorem g_eq (ε noise : ℝ) : (mind ε noise).drift.activity.g=1/100 := by
  norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,data]

theorem raw_error {ε : ℝ} (he : 0 ≤ ε) (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hW : ‖relationBank s‖ ≤ 86*ε) (hu : 0 ≤ u) (hq : ∀ i,q i∈({0,1}:Set ℝ)) (i : Fin 6) :
    |raw ε noise s u q i-u i| ≤ 520*ε := by
  have hd := PageFamily.drive_bounds he (hu i) (hq i) (mindValue s i)
  have hdrive : |PageFamily.drive ε (u i) (q i) (mindValue s i)-u i| ≤ 3*ε := by
    rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
    linarith [hd.2]
  have hp := (prediction_bound s hx i).trans
    (mul_le_mul_of_nonneg_left hW (by norm_num : (0:ℝ) ≤ 3003/500))
  rw [raw_eq]
  calc
    _ = |(PageFamily.drive ε (u i) (q i) (mindValue s i)-u i)+
        ∑ j,mindRelation s i j*mindActivity s j| := by congr 1;ring
    _ ≤ |PageFamily.drive ε (u i) (q i) (mindValue s i)-u i|+
        |∑ j,mindRelation s i j*mindActivity s j| := abs_add_le _ _
    _ ≤ 520*ε := by linarith

theorem support_error {ε : ℝ} (he : 0 ≤ ε) (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hW : ‖relationBank s‖ ≤ 86*ε) (hu : 0 ≤ u) (hq : ∀ i,q i∈({0,1}:Set ℝ)) (i : Fin 6) :
    |assembledInputs (mind ε noise).drift u q s i-u i| ≤ 520*ε := by
  change |(mind ε noise).drift.transform.ψ (raw ε noise s u q i)-u i| ≤ _
  rw [transform_eq,← max_eq_left (hu i)]
  exact (abs_max_sub_max_le_abs _ _ 0).trans (raw_error he noise s u q hx hW hu hq i)

theorem target_error {ε : ℝ} (he : 0 ≤ ε) (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hW : ‖relationBank s‖ ≤ 86*ε) (hu : 0 ≤ u) (hq : ∀ i,q i∈({0,1}:Set ℝ)) (i : Fin 6) :
    |normalizedTarget (mind ε noise).drift.activity.σ (mind ε noise).drift.activity.g
      (assembledInputs (mind ε noise).drift u q s) i-normalizedTarget 1 (1/100) u i| ≤ 3120*ε := by
  rw [sigma_eq,g_eq]
  have h := normalizedTarget_lipschitz (g:=1/100) (by norm_num : (0:ℝ) < 1)
    (assembledInputs (mind ε noise).drift u q s) u
    (fun i ↦ (mind ε noise).drift.transform.nonneg _) hu i
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ support_error he noise s u q hx hW hu hq j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  norm_num at hs
  norm_num at h
  linarith

/-- An unattended or attended zero-input content stays below the clipping
floor; all incoming links, including its diagonal, are in the estimate. -/
theorem zero_target {ε : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1/1000000)
    (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hW : ‖relationBank s‖ ≤ 86*ε) (hu : 0 ≤ u) (hq : ∀ i,q i∈({0,1}:Set ℝ))
    (i : Fin 6) (hi : u i=0) :
    normalizedTarget (mind ε noise).drift.activity.σ (mind ε noise).drift.activity.g
      (assembledInputs (mind ε noise).drift u q s) i=0 := by
  let J := assembledInputs (mind ε noise).drift u q s
  have hn : ∀ j,0 ≤ J j := fun j ↦ (mind ε noise).drift.transform.nonneg _
  have hj : J i ≤ 520*ε := by
    have hb := support_error he noise s u q hx hW hu hq i
    rw [hi,sub_zero,abs_of_nonneg (hn i)] at hb
    exact hb
  have hP : 1 ≤ pool 1 J := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hn j)
  rw [sigma_eq,g_eq]
  change max (J i/pool 1 J-1/100) 0=0
  apply max_eq_right
  apply sub_nonpos.mpr
  rw [div_le_iff₀ (by linarith : 0 < pool 1 J)]
  nlinarith

/-- The full primary pool may vary with every actual act. These strict
diagnostic target margins hold uniformly over all such returns. -/
theorem diagnostic_targets {ε : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1/1000000)
    (noise : ℝ) (s : State) (u q : Fin 6 → ℝ)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hW : ‖relationBank s‖ ≤ 86*ε) (hu : 0 ≤ u) (hq : ∀ i,q i∈({0,1}:Set ℝ))
    (h0 : u 0=0) (h1 : u 1=0) (h2 : u 2=10) (h3 : u 3=10)
    (h4 : u 4 ≤ 1/5) (h5 : u 5 ≤ 1/5) (i : Fin 6) (hi : i=2 ∨ i=3) :
    normalizedTarget (mind ε noise).drift.activity.σ (mind ε noise).drift.activity.g
      (assembledInputs (mind ε noise).drift u q s) i∈Ioo (45/100:ℝ) (47/100) := by
  have hpool : pool 1 u=21+u 4+u 5 := by
    norm_num [pool,Fin.sum_univ_succ,h0,h1,h2,h3]
    ring
  have hu4 : (0:ℝ) ≤ u 4 := hu 4
  have hu5 : (0:ℝ) ≤ u 5 := hu 5
  have hp : 21 ≤ pool 1 u ∧ pool 1 u ≤ 107/5 := by rw [hpool];constructor <;> linarith
  have hP : 0 < pool 1 u := by linarith [hp.1]
  have hui : u i=10 := by rcases hi with rfl | rfl <;> assumption
  have hlow : 457/1000 ≤ normalizedTarget 1 (1/100) u i := by
    apply le_max_of_le_left
    rw [hui,le_sub_iff_add_le,le_div_iff₀ hP]
    nlinarith [hp.2]
  have hhigh : normalizedTarget 1 (1/100) u i ≤ 4663/10000 := by
    rw [normalizedTarget,max_le_iff]
    constructor
    · rw [hui,sub_le_iff_le_add,div_le_iff₀ hP]
      nlinarith [hp.1]
    · norm_num
  have hb := abs_le.mp (target_error he noise s u q hx hW hu hq i)
  constructor <;> linarith [hb.1,hb.2]

end
end MindFormal.A641Practice.Preparation
