import MindFormal.Tools.ContractCompletion.AffineCount
import MindFormal.Chapters.Ch15.ContractPresentation.Support
import MindFormal.Equations.TargetCompletion
import MindFormal.Run.SupportRecords

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! 17.15(1.2)--(1.4). A finite family of complete support vectors for one
mind, not a family of unrelated denominators. The held targets and endpoint
value bank specify a reference only. Native transfer is in Response. -/
namespace MindFormal.ContractCompletion
noncomputable section
open Set
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

structure AffineSupportFamily (E : StateExperiment Ω N n T Λ J) where
  cap : ℕ
  (accept refuse : Fin N)
  distinct : accept ≠ refuse
  (base step : Fin N → ℝ)
  nonnegative : ∀ k : ℕ, k ≤ cap → ∀ i, 0 ≤ base i+(k:ℝ)*step i
  branches : ∀ k : ℕ, k ≤ cap → ∀ i ∈ ({accept,refuse}:Set (Fin N)),
    E.mind.activity.g ≤ (base i+(k:ℝ)*step i)/
      pool E.mind.activity.σ (fun j ↦ base j+(k:ℝ)*step j)

namespace AffineSupportFamily
variable {E : StateExperiment Ω N n T Λ J} (F : AffineSupportFamily E)

def support (k : ℝ) (i : Fin N) : ℝ := F.base i+k*F.step i
def P : ℝ := pool E.mind.activity.σ F.base
def L : ℝ := ∑ i, F.step i
def d₀ : ℝ := F.base F.accept-F.base F.refuse
def d₁ : ℝ := F.step F.accept-F.step F.refuse
def target (k : ℝ) (i : Fin N) : ℝ :=
  normalizedTarget E.mind.activity.σ E.mind.activity.g (F.support k) i

theorem full_pool (k : ℝ) : pool E.mind.activity.σ (F.support k) = F.P+k*F.L := by
  simp only [support,P,L,pool,Finset.sum_add_distrib,Finset.mul_sum]
  ring

theorem pool_positive (k : ℕ) (hk : k ≤ F.cap) : 0 < F.P+(k:ℝ)*F.L := by
  rw [← F.full_pool]
  exact pool_pos _ _ E.mind.activity.σ_pos (F.nonnegative k hk)

theorem target_difference (k : ℕ) (hk : k ≤ F.cap) :
    F.target k F.accept-F.target k F.refuse = (F.d₀+(k:ℝ)*F.d₁)/(F.P+(k:ℝ)*F.L) := by
  have ha := F.branches k hk F.accept (by simp)
  have hd := F.branches k hk F.refuse (by simp)
  change E.mind.activity.g ≤ F.support k F.accept/pool E.mind.activity.σ (F.support k) at ha
  change E.mind.activity.g ≤ F.support k F.refuse/pool E.mind.activity.σ (F.support k) at hd
  dsimp only [target,normalizedTarget]
  rw [max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hd),F.full_pool]
  dsimp [support,d₀,d₁]
  ring

/-- All other transformed supports, including unaware carriers, contribute
to L. This exact identity does not assume that L is positive. -/
theorem clipped_branches (k : ℕ) (hk : k ≤ F.cap) :
    let a := F.support k F.accept
    let d := F.support k F.refuse
    let P := F.P+(k:ℝ)*F.L
    let g := E.mind.activity.g
    (g ≤ a/P → g ≤ d/P → max (a/P-g) 0-max (d/P-g) 0 = (a-d)/P) ∧
    (g ≤ a/P → d/P ≤ g → max (a/P-g) 0-max (d/P-g) 0 = a/P-g) ∧
    (a/P ≤ g → g ≤ d/P → max (a/P-g) 0-max (d/P-g) 0 = -(d/P-g)) ∧
    (a/P ≤ g → d/P ≤ g → max (a/P-g) 0-max (d/P-g) 0 = 0) :=
  ContractCount.clipped (F.support k F.accept) (F.support k F.refuse)
    (F.P+(k:ℝ)*F.L) E.mind.activity.g (F.pool_positive k hk)

end AffineSupportFamily

/-- C1 admission is carried by E. Affineness is an additional local read
condition, not a consequence of C1. The activity coefficient is explicit;
unit calibration recovers the printed equations. -/
structure AffineOutput (E : StateExperiment Ω N n T Λ J) where
  activity : ℝ
  nonnegative : 0 ≤ activity
  value : (Fin n → T → ℝ) →L[ℝ] ℝ
  offset : ℝ
  formula : ∀ x : ℝ, 0 ≤ x → ∀ v,
    physicalReadReal E.mind.reads.output x v = activity*x+value v+offset

namespace AffineSupportFamily
variable {E : StateExperiment Ω N n T Λ J} (F : AffineSupportFamily E)

def A (_F : AffineSupportFamily E) (read : AffineOutput E) (H xa xd : ℝ)
    (va vd : Fin n → T → ℝ) : ℝ :=
  read.activity*Real.exp (-E.mind.activity.ν*H)*(xa-xd)+(read.value va-read.value vd)
def B (_F : AffineSupportFamily E) (read : AffineOutput E) (H : ℝ) : ℝ :=
  read.activity*(1-Real.exp (-E.mind.activity.ν*H))

theorem reference_difference (read : AffineOutput E) (H xa xd : ℝ)
    (hH : 0 ≤ H) (ha : 0 ≤ xa) (hd : 0 ≤ xd) (va vd : Fin n → T → ℝ)
    (k : ℕ) (hk : k ≤ F.cap) :
    physicalReadReal E.mind.reads.output
        (referenceActivity E.mind.activity.ν (F.target k F.accept) xa H) va-
      physicalReadReal E.mind.reads.output
        (referenceActivity E.mind.activity.ν (F.target k F.refuse) xd H) vd =
      ContractCount.comparison (F.A read H xa xd va vd) (F.B read H)
        F.d₀ F.d₁ F.P F.L k := by
  have ht (i : Fin N) : 0 ≤ F.target k i := le_max_right _ _
  rw [read.formula _ (reference_nonnegative E.mind.activity.ν_pos.le (ht _) ha hH),
    read.formula _ (reference_nonnegative E.mind.activity.ν_pos.le (ht _) hd hH)]
  have hdiff := F.target_difference k hk
  dsimp only [referenceActivity,ContractCount.comparison,A,B]
  calc
    _ = read.activity*Real.exp (-E.mind.activity.ν*H)*(xa-xd)+
        (read.value va-read.value vd)+read.activity*(1-Real.exp (-E.mind.activity.ν*H))*
          (F.target k F.accept-F.target k F.refuse) := by ring
    _ = _ := by rw [hdiff]; ring

theorem unit_B_positive (read : AffineOutput E) (unit : read.activity=1)
    (H : ℝ) (hH : 0 < H) : 0 < F.B read H := by
  dsimp [B]
  rw [unit]
  have he : Real.exp (-E.mind.activity.ν*H) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [E.mind.activity.ν_pos])
  linarith

/-- Complete signed real interpolation, exact integer crossing in both
directions, finite tested range, and the zero-slope/all-tied alternative. -/
structure CountLaws (A B : ℝ) : Prop where
  denominator : ∀ k : ℝ, pool E.mind.activity.σ (F.support k) = F.P+k*F.L
  targets : ∀ k : ℕ, k ≤ F.cap →
    F.target k F.accept-F.target k F.refuse = (F.d₀+(k:ℝ)*F.d₁)/(F.P+(k:ℝ)*F.L)
  derivative : ∀ k : ℝ, F.P+k*F.L ≠ 0 →
    HasDerivAt (ContractCount.comparison A B F.d₀ F.d₁ F.P F.L)
      (B*(F.d₁*F.P-F.L*F.d₀)/(F.P+k*F.L)^2) k
  signs : ∀ k : ℕ, k ≤ F.cap →
    (0 < ContractCount.comparison A B F.d₀ F.d₁ F.P F.L k ↔
      0 < ContractCount.intercept A B F.d₀ F.P+(k:ℝ)*ContractCount.slope A B F.d₁ F.L) ∧
    (ContractCount.comparison A B F.d₀ F.d₁ F.P F.L k < 0 ↔
      ContractCount.intercept A B F.d₀ F.P+(k:ℝ)*ContractCount.slope A B F.d₁ F.L < 0) ∧
    (ContractCount.comparison A B F.d₀ F.d₁ F.P F.L k = 0 ↔
      ContractCount.intercept A B F.d₀ F.P+(k:ℝ)*ContractCount.slope A B F.d₁ F.L = 0)
  integer_up : ∀ k : ℕ, k ≤ F.cap → 0 < ContractCount.slope A B F.d₁ F.L →
    (0 < ContractCount.comparison A B F.d₀ F.d₁ F.P F.L k ↔
      ⌊ContractCount.crossing A B F.d₀ F.d₁ F.P F.L⌋ < (k:ℤ))
  integer_down : ∀ k : ℕ, k ≤ F.cap → ContractCount.slope A B F.d₁ F.L < 0 →
    (0 < ContractCount.comparison A B F.d₀ F.d₁ F.P F.L k ↔
      (k:ℤ) < ⌈ContractCount.crossing A B F.d₀ F.d₁ F.P F.L⌉)
  tie : ∀ k : ℕ, k ≤ F.cap → ContractCount.slope A B F.d₁ F.L ≠ 0 →
    (ContractCount.comparison A B F.d₀ F.d₁ F.P F.L k = 0 ↔
      (k:ℝ) = ContractCount.crossing A B F.d₀ F.d₁ F.P F.L)
  zero_slope : ∀ k : ℕ, k ≤ F.cap → ContractCount.slope A B F.d₁ F.L = 0 →
    (0 < ContractCount.comparison A B F.d₀ F.d₁ F.P F.L k ↔
      0 < ContractCount.intercept A B F.d₀ F.P) ∧
    (ContractCount.comparison A B F.d₀ F.d₁ F.P F.L k = 0 ↔
      ContractCount.intercept A B F.d₀ F.P = 0)
  tested_range : ∀ lo hi : ℝ, (∀ k ∈ Icc lo hi, 0 < F.P+k*F.L) →
    ContractCount.slope A B F.d₁ F.L ≠ 0 →
    ((∃ k ∈ Icc lo hi, ContractCount.comparison A B F.d₀ F.d₁ F.P F.L k = 0) ↔
      ContractCount.crossing A B F.d₀ F.d₁ F.P F.L ∈ Icc lo hi)

theorem count_laws (A B : ℝ) : F.CountLaws A B where
  denominator := F.full_pool
  targets := F.target_difference
  derivative := ContractCount.derivative A B F.d₀ F.d₁ F.P F.L
  signs := fun k hk ↦ ContractCount.signs A B F.d₀ F.d₁ F.P F.L k (F.pool_positive k hk)
  integer_up := by
    intro k hk hs
    rw [ContractCount.increasing_crossing A B F.d₀ F.d₁ F.P F.L k (F.pool_positive k hk) hs]
    exact (Int.floor_lt (a := ContractCount.crossing A B F.d₀ F.d₁ F.P F.L)
      (z := (k:ℤ))).symm
  integer_down := by
    intro k hk hs
    rw [ContractCount.decreasing_crossing A B F.d₀ F.d₁ F.P F.L k (F.pool_positive k hk) hs]
    exact (Int.lt_ceil (a := ContractCount.crossing A B F.d₀ F.d₁ F.P F.L)
      (z := (k:ℤ))).symm
  tie := fun k hk hs ↦ ContractCount.tie A B F.d₀ F.d₁ F.P F.L k (F.pool_positive k hk) hs
  zero_slope := fun k hk hs ↦
    ContractCount.zero_slope A B F.d₀ F.d₁ F.P F.L k (F.pool_positive k hk) hs
  tested_range := ContractCount.tested_crossing A B F.d₀ F.d₁ F.P F.L

end AffineSupportFamily
end
end MindFormal.ContractCompletion
