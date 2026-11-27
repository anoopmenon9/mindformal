import MindFormal.Equations.CoefficientRegularity
set_option linter.style.header false

/-!
02.12: extending the paper's physical primitive domains for localization.
Lipschitz regularity is required only on bounded subsets of those domains;
positive-part retractions and a bounded interpolation of the two attention
modes provide ordinary real-coordinate extensions. Constant amplitudes only.
-/

namespace MindFormal
noncomputable section
open Set Filter
open scoped NNReal Topology

/-- 02.12: C1's bounded-set Lipschitz condition on a specified primitive domain. -/
def LipschitzOnBalls {E F : Type*} [NormedAddCommGroup E] [PseudoMetricSpace F]
    (f : E → F) (S : Set E) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K : ℝ≥0, LipschitzOnWith K f (S ∩ Metric.closedBall 0 R)

/-- 02.12, constant-amplitude primitive extension. In normed argument space
E and metric target F, suppose f is Lipschitz on each bounded part of S and
r is a K-Lipschitz map into S with norm(r z)<=norm(z). Then f composed with r
is locally Lipschitz on the whole space. No regularity of f outside S is
required. Agreement on S follows separately when r fixes S. -/
theorem locallyLipschitz_retract {E F : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace F] {f : E → F} {S : Set E} (hf : LipschitzOnBalls f S)
    {r : E → E} {K : ℝ≥0} (hr : LipschitzWith K r)
    (hS : ∀ z, r z ∈ S) (hn : ∀ z, ‖r z‖ ≤ ‖z‖) : LocallyLipschitz (f ∘ r) := by
  intro x
  let R := ‖x‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨L,hL⟩ := hf R hR
  refine ⟨L*K,Metric.ball 0 R,Metric.isOpen_ball.mem_nhds ?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right]
    dsimp [R]
    linarith
  · exact hL.comp hr.lipschitzOnWith (fun z hz ↦ ⟨hS z,by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (hn z).trans ((mem_ball_zero_iff.mp hz).le)⟩)

/-- 02.12: coordinatewise positive-part retraction onto a finite orthant. -/
def positiveVector {J : Type*} (z : J → ℝ) : J → ℝ := fun j ↦ max (z j) 0

/-- 02.12, constant-amplitude domain extension. On a finite real vector
space, coordinatewise positive part is one-Lipschitz, decreases the maximum
norm, has nonnegative coordinates, and fixes every nonnegative vector. -/
theorem positiveVector_properties {J : Type*} [Fintype J] :
    LipschitzWith 1 (@positiveVector J) ∧
    (∀ z : J → ℝ, ‖positiveVector z‖ ≤ ‖z‖) ∧
    (∀ z : J → ℝ, 0 ≤ positiveVector z) ∧
    ∀ z : J → ℝ, 0 ≤ z → positiveVector z = z := by
  have hl : LipschitzWith 1 (@positiveVector J) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,NNReal.coe_one,one_mul,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x-y))).mpr
    intro j
    exact ((LipschitzWith.id.max_const 0).dist_le_mul (x j) (y j)).trans
      (by simpa only [NNReal.coe_one,one_mul,Real.dist_eq,Real.norm_eq_abs,Pi.sub_apply] using
        norm_le_pi_norm (x-y) j)
  refine ⟨hl,?_,fun z j ↦ le_max_right _ _,fun z hz ↦ funext (fun j ↦ max_eq_left (hz j))⟩
  intro z
  have h := hl.dist_le_mul z 0
  have hz : positiveVector (0 : J → ℝ) = 0 := by ext; simp [positiveVector]
  rw [hz,dist_zero_right,dist_zero_right,NNReal.coe_one,one_mul] at h
  exact h

/-- 02.12: positive-part retraction for the horizon-by-element gain argument. -/
def positiveMatrix {J K : Type*} (z : J → K → ℝ) : J → K → ℝ :=
  fun j ↦ positiveVector (z j)

/-- 02.12, constant-amplitude domain extension. For finite row/column
sets, coordinatewise positive part of a matrix is one-Lipschitz, norm
decreasing, nonnegative, and the identity on the nonnegative matrix cone. -/
theorem positiveMatrix_properties {J K : Type*} [Fintype J] [Fintype K] :
    LipschitzWith 1 (@positiveMatrix J K) ∧
    (∀ z : J → K → ℝ, ‖positiveMatrix z‖ ≤ ‖z‖) ∧
    (∀ z : J → K → ℝ, 0 ≤ positiveMatrix z) ∧
    ∀ z : J → K → ℝ, 0 ≤ z → positiveMatrix z = z := by
  have hp := positiveVector_properties (J := K)
  have hl : LipschitzWith 1 (@positiveMatrix J K) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,NNReal.coe_one,one_mul,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x-y))).mpr
    intro j
    exact ((hp.1).dist_le_mul (x j) (y j)).trans
      (by simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Pi.sub_apply] using
        norm_le_pi_norm (x-y) j)
  refine ⟨hl,?_,fun z j ↦ hp.2.2.1 (z j),fun z hz ↦ funext (fun j ↦ hp.2.2.2 (z j) (hz j))⟩
  intro z
  have h := hl.dist_le_mul z 0
  have hz : positiveMatrix (0 : J → K → ℝ) = 0 := by ext; simp [positiveMatrix,positiveVector]
  rw [hz,dist_zero_right,dist_zero_right,NNReal.coe_one,one_mul] at h
  exact h

/-- 02.12: retraction of drive input onto nonnegative input, retaining values. -/
def positiveDriveArgument {V : Type*} (z : ℝ × V) : ℝ × V := (max z.1 0,z.2)

/-- 02.12, constant-amplitude drive extension. For any normed value space,
positiveDriveArgument is one-Lipschitz, norm decreasing and has nonnegative
input. The value argument is retained, including signed learned values. -/
theorem positiveDriveArgument_properties {V : Type*} [NormedAddCommGroup V] :
    LipschitzWith 1 (@positiveDriveArgument V) ∧
    (∀ z : ℝ × V, ‖positiveDriveArgument z‖ ≤ ‖z‖) ∧
    ∀ z : ℝ × V, 0 ≤ (positiveDriveArgument z).1 := by
  have hl : LipschitzWith 1 (@positiveDriveArgument V) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [positiveDriveArgument,Prod.dist_eq,NNReal.coe_one,one_mul]
    apply max_le
    · exact ((LipschitzWith.id.max_const 0).dist_le_mul x.1 y.1).trans
        (by simp)
    · exact le_max_right _ _
  refine ⟨hl,fun z ↦ ?_,fun _ ↦ le_max_right _ _⟩
  have h := hl.dist_le_mul z 0
  have hz : positiveDriveArgument (0 : ℝ × V) = 0 := by simp [positiveDriveArgument]
  rw [hz,dist_zero_right,dist_zero_right,NNReal.coe_one,one_mul] at h
  exact h

/-- 02.12: bounded extension of a binary attention coordinate to [0,1]. -/
def modeWeight (q : ℝ) : ℝ := min (max q 0) 1

/-- 02.12: extend the two physical attention branches by convex interpolation. -/
def extendedDrive {V : Type*} (D : ℝ → ℝ → V → ℝ) (u q : ℝ) (v : V) : ℝ :=
  (1-modeWeight q)*D (max u 0) 0 v + modeWeight q*D (max u 0) 1 v

/-- 02.12, constant-amplitude binary-mode extension. For a normed value
space, if each physical drive branch q=0,1 is Lipschitz on bounded parts of
u>=0, then extendedDrive is locally Lipschitz jointly in all real u,q,v.
No interpolation regularity was assumed of the original binary primitive. -/
theorem extendedDrive_localLipschitz {V : Type*} [NormedAddCommGroup V]
    (D : ℝ → ℝ → V → ℝ)
    (hD : ∀ q ∈ ({0,1} : Set ℝ), LipschitzOnBalls (fun z : ℝ × V ↦ D z.1 q z.2)
      {z | 0 ≤ z.1}) :
    LocallyLipschitz (fun z : ℝ × ℝ × V ↦ extendedDrive D z.1 z.2.1 z.2.2) := by
  have hp := positiveDriveArgument_properties (V := V)
  have hbranch (q : ℝ) (hq : q ∈ ({0,1} : Set ℝ)) :
      LocallyLipschitz (fun z : ℝ × ℝ × V ↦ D (max z.1 0) q z.2.2) :=
    (locallyLipschitz_retract (hD q hq) hp.1 hp.2.2 hp.2.1).comp
      (LipschitzWith.prod_fst.locallyLipschitz.prodMk
        ((LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz))
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × V ↦ modeWeight z.2.1) :=
    (((LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz.max_const 0)
      |>.min_const 1)
  exact (localLipschitz_real_mul ((LocallyLipschitz.const 1).sub hq)
    (hbranch 0 (by simp))).add (localLipschitz_real_mul hq (hbranch 1 (by simp)))

/-- 02.12, constant-amplitude binary-mode extension. On its physical domain
u>=0, q=0 or q=1, extendedDrive agrees exactly with the original drive. -/
theorem extendedDrive_eq {V : Type*} (D : ℝ → ℝ → V → ℝ) {u q : ℝ}
    (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ)) (v : V) : extendedDrive D u q v = D u q v := by
  rcases hq with hq | hq
  · subst q
    simp [extendedDrive,modeWeight,max_eq_left hu]
  · simp only [Set.mem_singleton_iff] at hq
    subst q
    simp [extendedDrive,modeWeight,max_eq_left hu]

/-- 02.12, constant-amplitude binary-mode extension. If both physical drive
branches have a common nonnegative linear-growth constant G in nonnegative
input and signed value norm, the extended drive has global growth constant
G in 1+abs(u)+abs(q)+norm(v). Bounded interpolation supplies this bound. -/
theorem extendedDrive_growth {V : Type*} [NormedAddCommGroup V]
    (D : ℝ → ℝ → V → ℝ) {G : ℝ} (hG : 0 ≤ G)
    (hD : ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v,
      |D u q v| ≤ G * (1 + u + ‖v‖)) (u q : ℝ) (v : V) :
    |extendedDrive D u q v| ≤ G*(1+|u|+|q|+‖v‖) := by
  have hw0 : 0 ≤ modeWeight q := le_min (le_max_right _ _) (by norm_num)
  have hw1 : modeWeight q ≤ 1 := min_le_right _ _
  have h0 := hD (max u 0) (le_max_right _ _) 0 (by simp) v
  have h1 := hD (max u 0) (le_max_right _ _) 1 (by simp) v
  have hmax : max u 0 ≤ |u| := max_le (le_abs_self u) (abs_nonneg u)
  calc
    _ ≤ |(1-modeWeight q)*D (max u 0) 0 v| + |modeWeight q*D (max u 0) 1 v| := abs_add_le _ _
    _ ≤ (1-modeWeight q)*(G*(1+max u 0+‖v‖)) + modeWeight q*(G*(1+max u 0+‖v‖)) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hw1),abs_of_nonneg hw0]
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hw1))
        (mul_le_mul_of_nonneg_left h1 hw0)
    _ = G*(1+max u 0+‖v‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg q]) hG

end
end MindFormal
