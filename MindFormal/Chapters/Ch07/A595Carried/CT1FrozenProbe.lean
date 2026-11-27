import MindFormal.Chapters.Ch07.A595Carried.CT1IdealClosure
import MindFormal.Chapters.Ch06.SymmetricLaunch
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N M K : ℕ}

def frozenInputs (W : Bank N) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ max (∑ j,W i j*x j) 0

def frozenTarget (W : Bank N) (x : Fin N → ℝ) : Fin N → ℝ :=
  normalizedTarget (17/1000) (1/10) (frozenInputs W x)

theorem frozenTarget_continuous (W : Bank N) : Continuous (frozenTarget W) := by
  unfold frozenTarget normalizedTarget pool frozenInputs
  apply continuous_pi
  intro i
  apply Continuous.max _ continuous_const
  apply Continuous.sub _ continuous_const
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro x
    have h : 0 ≤ ∑ l : Fin N,max (∑ j,W l j*x j) 0 :=
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith

theorem frozenTarget_bounds (W : Bank N) (x : Fin N → ℝ) (i : Fin N) :
    frozenTarget W x i ∈ Ico 0 1 := by
  have h := normalizedTarget_bounds (17/1000) (1/10) (frozenInputs W x) i
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ le_max_right _ _)
  change 0 ≤ frozenTarget W x i ∧ frozenTarget W x i < 1-1/10 at h
  exact ⟨h.1,by linarith [h.2]⟩

structure FrozenSolution (W : Bank N) (x : Fin N → ℝ → ℝ) : Prop where
  continuous : ∀ i,ContinuousOn (x i) (Ici 0)
  nonnegative : ∀ i t,0 ≤ t → 0 ≤ x i t
  right : ∀ i t,0 ≤ t → HasDerivWithinAt (x i)
    (frozenTarget W (fun j ↦ x j t) i-x i t) (Ici t) t
  inner : ∀ i t,0 < t → HasDerivAt (x i)
    (frozenTarget W (fun j ↦ x j t) i-x i t) t

namespace FrozenSolution
variable {W : Bank N} {x : Fin N → ℝ → ℝ} (hx : FrozenSolution W x)
include hx

theorem unit (h₀ : ∀ i,x i 0 ≤ 1) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    x i t ∈ Icc 0 1 := by
  refine ⟨hx.nonnegative i t ht,?_⟩
  have hu := member_upper_curve (ν := 1) (Tb := 1) (by norm_num) (hx.continuous i)
    (fun s hs ↦ by simpa only [one_mul] using hx.inner i s hs)
    (fun s _ ↦ (frozenTarget_bounds W (fun j ↦ x j s) i).2.le) t ht
  have he : referenceActivity 1 1 (x i 0) t ≤ 1 := by
    unfold referenceActivity
    have hprod := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h₀ i)) (Real.exp_pos (-1*t)).le
    linarith
  exact hu.trans he

theorem equation (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    x i t=x i 0+∫ s in (0 : ℝ)..t,frozenTarget W (fun j ↦ x j s) i-x i s := by
  have hc : ContinuousOn (fun s ↦ frozenTarget W (fun j ↦ x j s) i-x i s) (Ici 0) :=
    (((continuous_apply i).comp (frozenTarget_continuous W)).continuousOn.comp
      (continuousOn_pi.mpr (fun j ↦ hx.continuous j)) (fun _ _ ↦ mem_univ _)).sub (hx.continuous i)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((hx.continuous i).mono Icc_subset_Ici_self)
    (fun s hs ↦ hx.inner i s hs.1)
    ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
  linarith

end FrozenSolution

/-- A complete clique may be embedded next to an arbitrary dormant bank.
The dormant coordinates still contribute their actual zero inputs to the
same normalized pool; the lemma does not discard a receiver. -/
def blockBank (E : Fin N ≃ Fin M ⊕ Fin K) (w : ℝ) (V : Bank K) : Bank N :=
  fun i j ↦ match E i,E j with
    | .inl _,.inl _ => w
    | .inr a,.inr b => V a b
    | _,_ => 0

def liftGroup (E : Fin N ≃ Fin M ⊕ Fin K) (x : Fin M → ℝ → ℝ) : Fin N → ℝ → ℝ :=
  fun i ↦ match E i with | .inl j => x j | .inr _ => fun _ ↦ 0

theorem block_prediction (E : Fin N ≃ Fin M ⊕ Fin K) (w : ℝ) (V : Bank K)
    (x : Fin M → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    (∑ j,blockBank E w V i j*liftGroup E x j t)=
      match E i with | .inl _ => w*∑ j,x j t | .inr _ => 0 := by
  rw [← E.symm.sum_comp (fun j ↦ blockBank E w V i j*liftGroup E x j t)]
  cases hi : E i <;>
    simp [blockBank,liftGroup,hi,Fintype.sum_sum_type,← Finset.mul_sum]

theorem block_inputs (E : Fin N ≃ Fin M ⊕ Fin K) {w : ℝ} (hw : 0 ≤ w) (V : Bank K)
    (x : Fin M → ℝ → ℝ) {t : ℝ} (hx : ∀ j,0 ≤ x j t) (i : Fin N) :
    frozenInputs (blockBank E w V) (fun j ↦ liftGroup E x j t) i=
      match E i with | .inl _ => w*∑ j,x j t | .inr _ => 0 := by
  unfold frozenInputs
  rw [block_prediction]
  cases E i
  · exact max_eq_left (mul_nonneg hw (Finset.sum_nonneg fun j _ ↦ hx j))
  · exact max_self 0

theorem block_target (E : Fin N ≃ Fin M ⊕ Fin K) {w : ℝ} (hw : 0 ≤ w) (V : Bank K)
    (x : Fin M → ℝ → ℝ) {t : ℝ} (hx : ∀ j,0 ≤ x j t) (i : Fin N) :
    frozenTarget (blockBank E w V) (fun j ↦ liftGroup E x j t) i=
      match E i with
      | .inl _ => symTarget M 0 w (17/1000) (1/10) (∑ j,x j t)
      | .inr _ => 0 := by
  have hin := block_inputs E hw V x hx
  have hsum : (∑ j,frozenInputs (blockBank E w V) (fun k ↦ liftGroup E x k t) j)=
      M*(w*∑ j,x j t) := by
    rw [← E.symm.sum_comp (fun j : Fin N ↦
      frozenInputs (blockBank E w V) (fun k ↦ liftGroup E x k t) j)]
    simp [hin,Fintype.sum_sum_type]
  unfold frozenTarget normalizedTarget pool
  rw [hsum,hin]
  cases E i <;> simp [symTarget]

theorem liftGroup_solution (E : Fin N ≃ Fin M ⊕ Fin K) {w : ℝ} (hw : 0 ≤ w) (V : Bank K)
    {x : Fin M → ℝ → ℝ} (hx : SymSystemSolution 1 0 w (17/1000) (1/10) x)
    (h₀ : ∀ j,0 ≤ x j 0) : FrozenSolution (blockBank E w V) (liftGroup E x) := by
  have hn := sym_system_nonneg (by norm_num : (0 : ℝ) ≤ 1) hx h₀
  refine ⟨fun i ↦ ?_,fun i t ht ↦ ?_,fun i t ht ↦ ?_,fun i t ht ↦ ?_⟩
  · cases hi : E i with
    | inl j => simpa only [liftGroup,hi] using hx.continuous j
    | inr _ => simpa only [liftGroup,hi] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))
  · cases hi : E i with
    | inl j => simpa only [liftGroup,hi] using hn j t ht
    | inr _ => simp only [liftGroup,hi,le_refl]
  · rw [block_target E hw V x (fun j ↦ hn j t ht)]
    cases hi : E i with
    | inl j => simpa only [liftGroup,hi,one_mul] using hx.right j t ht
    | inr _ => simpa only [liftGroup,hi,sub_self] using hasDerivWithinAt_const t (Ici t) (0 : ℝ)
  · rw [block_target E hw V x (fun j ↦ hn j t ht.le)]
    cases hi : E i with
    | inl j => simpa only [liftGroup,hi,one_mul] using hx.inner j t ht
    | inr _ => simpa only [liftGroup,hi,sub_self] using hasDerivAt_const t (0 : ℝ)

end
end MindFormal.A595Carried.CT1
