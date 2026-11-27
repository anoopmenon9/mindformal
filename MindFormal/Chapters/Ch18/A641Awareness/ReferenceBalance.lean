import MindTag
import MindFormal.Chapters.Ch18.SameObject
import MindFormal.Chapters.Ch12.ConditionalNewsChain.Balances
import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  (I : EquationInstance N n T Λ J)

omit [Fintype T] in
/-- MC1.4. P: either member's complete admitted instantaneous state.
H: positive gain, beta in (0,1), nonnegative physical activity/presence.
C: every active row has exactly the full positive-row balance, and an
inactive row retains both undivided degeneracies. No stationary path
or acquired interpretation is inferred from these coefficient zeros. -/
@[clause "21.11" 6]
theorem result_21_11_6_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hβ : 0 < I.β) (hβ1 : I.β < 1)
    (hM : 0 < currentGain I.drift u s)
    (hx : ∀ i,0 ≤ mindActivity s i)
    (hC : ∀ j,0 ≤ I.presence (mindTrace s j)) (i : Fin N) :
    (0 < mindActivity s i →
      ((∀ j,assembledDrift I.drift u q s (.inl (i,j))=0) ↔
        ∀ j,mindRelation s i j=
          ((1-I.β)*I.drive (u i) (q i) (mindValue s i)+I.β*mindActivity s i)/
          (I.β*mindActivity s i+(1-I.β)*presenceLoad I.drift s)*
            I.presence (mindTrace s j))) ∧
    (mindActivity s i=0 →
      ((∀ j,assembledDrift I.drift u q s (.inl (i,j))=0) ↔
        (∀ j,I.presence (mindTrace s j)=0) ∨
          (∑ j,mindRelation s i j*mindActivity s j)=
            I.drive (u i) (q i) (mindValue s i))) := by
  have hzero : (∀ j,assembledDrift I.drift u q s (.inl (i,j))=0) ↔
      ∀ j,structuralBracket I.drift u q s i j=0 := by
    simp only [relation_drift_eq,mul_eq_zero_iff_left hM.ne']
  have hS : 0 ≤ presenceLoad I.drift s :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j) (hx j)
  exact ⟨fun hi ↦ hzero.trans
    (FourReads.balanced_active_row I.drift u q s i hβ hβ1 hi hS),
    fun hi ↦ hzero.trans (FourReads.balanced_inactive_row I.drift u q s i hβ1 hi)⟩

omit [Fintype T] in
/-- MC1.5. P: either member's full instantaneous drift with its actual
input and native focus. H: positive gain, all D4 rates and every distinct
III element rate. C: zero drift iff target/activity equality, trace/activity
equality, every complete II bracket and every nonlinear III write vanish
simultaneously. The trace condition makes all presence velocities zero. -/
@[clause "21.11" 7]
theorem result_21_11_7_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hM : 0 < currentGain I.drift u s) (hr : ∀ l,0 < I.rate l)
    (hη : ∀ b,0 < I.η b) :
    assembledDrift I.drift u q s=0 ↔ ConditionalNewsChain.balanceConditions I u q s :=
  ConditionalNewsChain.complete_balance_iff I u q s hM hr hη

omit [Fintype T] in
/-- MC1.5's forecast specialization. H: zero presence velocity, a
positive presence, nonzero horizon, positive element rates, and a response
whose only zero is zero. C: all value-kind writes vanish iff the aggregate
forecast equals horizon times the actual primary delivery, elementwise. -/
@[clause "21.11" 8]
theorem result_21_11_8_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (a : T) (i : Fin N) (hr : ∀ j,assembledPresenceRate I.drift s j=0)
    (hτ : I.τ a ≠ 0) (hC : 0 < I.presence (mindTrace s i))
    (hη : ∀ b,I.η b ≠ 0) (hk : ∀ z,I.response z=0 ↔ z=0) :
    (∀ b,assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a))))=0) ↔
      ∀ b,(∑ j,I.presence (mindTrace s j)*mindValue s j b a)=I.τ a*I.drift.reward u b :=
  FourReads.balanced_forecast I.drift u q s a i hr hτ hC hη hk

omit [Fintype T] in
/-- 19.30's h_state/h_noise comparison: the active receiving bank has
one common full presence direction. This is a conditional coefficient
comparison, not an asserted constant noisy trajectory. -/
@[clause "19.30" 5]
theorem result_19_30_5_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hβ : 0 < I.β) (hβ1 : I.β < 1)
    (hM : 0 < currentGain I.drift u s)
    (hx : ∀ i,0 ≤ mindActivity s i)
    (hC : ∀ j,0 ≤ I.presence (mindTrace s j))
    (rows : Finset (Fin N)) (active : ∀ i∈rows,0 < mindActivity s i)
    (balanced : ∀ i∈rows,∀ j,assembledDrift I.drift u q s (.inl (i,j))=0) :
    Matrix.rank (fun (i : {i // i∈rows}) j ↦ mindRelation s i j :
      Matrix {i // i∈rows} (Fin N) ℝ) ≤ 1 := by
  classical
  let c := fun (i : {i // i∈rows}) ↦
    ((1-I.β)*I.drive (u i) (q i) (mindValue s i)+I.β*mindActivity s i)/
      (I.β*mindActivity s i+(1-I.β)*presenceLoad I.drift s)
  have he : (fun (i : {i // i∈rows}) j ↦ mindRelation s i j) =
      Matrix.vecMulVec c (fun j ↦ I.presence (mindTrace s j)) := by
    funext i j
    exact ((result_21_11_6_L645 I u q s hβ hβ1 hM hx hC i).1
      (active i i.property)).mp (balanced i i.property) j
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

end
end MindFormal.A641Awareness
