import MindFormal.Tools.A617Judgment.SupportValueBound
import MindFormal.Tools.A617Judgment.SupportDriveDistance
import MindFormal.Tools.A617Judgment.SupportPolynomials
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.SlowParameters
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : SlowParameters)

def writer (L : ℝ) (reward : Fin 2 → ℝ) (u x r : TrainingPort d → ℝ)
    (y : Slow d → ℝ) : Slow d → ℝ
  | .inl (i,j) => relationWriter P.β P.m
      (fun k ↦ u k*(P.ε+min |y (.inr (k,0))| L)) x r
      (fun i j ↦ y (.inl (i,j))) i j
  | .inr (i,b) => valueWriter P.η P.rate P.τ reward x r
      (fun i b ↦ y (.inr (i,b))) i b

def affineWriter (reward : Fin 2 → ℝ) (u x r : TrainingPort d → ℝ)
    (y : Slow d → ℝ) : Slow d → ℝ
  | .inl (i,j) => relationWriter P.β P.m
      (fun k ↦ u k*(P.ε+y (.inr (k,0)))) x r
      (fun i j ↦ y (.inl (i,j))) i j
  | .inr (i,b) => valueWriter P.η P.rate P.τ reward x r
      (fun i b ↦ y (.inr (i,b))) i b

def lip (X p : ℝ) : ℝ := max
  (P.m*((d+3)*(1-P.β)*X^2+P.β*X+(1-P.β)*X*(P.U+p)))
  (P.η*(d+3)*(2*P.rate+1/P.τ)*X^2)

def discrepancy (L X A K V Y0 δ ep : ℝ) : ℝ := max
  (P.m*(((1-P.β)*P.U*(P.ε+L)+P.β*(X+A)+
    ((d+3)*(1-P.β)*(X+A)+P.β)*K)*δ+(1-P.β)*X*ep))
  (P.η*(Y0+(d+3)*(2*P.rate+1/P.τ)*(X+A)*V)*δ)

/-- Exactly S16, derived from the two complete native writers. The clip
is evaluated on the actual slow vector; only the deterministic baseline is
required to lie on its declared affine branch. -/
theorem writer_distance {L X A K V Y0 δ p : ℝ}
    (hβ : 0 ≤ P.β) (hβ1 : P.β ≤ 1) (hm : 0 ≤ P.m) (hη : 0 ≤ P.η)
    (hrate : 0 ≤ P.rate) (hτ : 0 < P.τ) (hε : 0 ≤ P.ε) (hU : 0 ≤ P.U)
    (hL : 0 ≤ L) (hX : 0 ≤ X) (hK : 0 ≤ K) (hV : 0 ≤ V) (hY : 0 ≤ Y0)
    (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (reward : Fin 2 → ℝ) (hreward : ∀ b, |reward b| ≤ Y0)
    (u ub x r xb rb : TrainingPort d → ℝ) (y yb : Slow d → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ P.U + p)
    (hub : ∀ i, 0 ≤ ub i ∧ ub i ≤ P.U)
    (hex : ∀ i, 0 ≤ u i - ub i ∧ u i - ub i ≤ p)
    (hx : ∀ i, |x i| ≤ X) (hr : ∀ i, |r i| ≤ X)
    (hxb : ∀ i, |xb i| ≤ A) (hrb : ∀ i, |rb i| ≤ A)
    (hxd : ∀ i, |x i - xb i| ≤ δ) (hrd : ∀ i, |r i - rb i| ≤ δ)
    (hWb : ∀ i j, |yb (.inl (i, j))| ≤ K)
    (hvb : ∀ i b, |yb (.inr (i, b))| ≤ V)
    (hbranch : ∀ i, 0 ≤ yb (.inr (i, 0)) ∧ yb (.inr (i, 0)) ≤ L) :
    ‖P.writer L reward u x r y-P.affineWriter reward ub xb rb yb‖ ≤
      P.lip (d := d) X p*‖y-yb‖+
        P.discrepancy (d := d) L X A K V Y0 δ (p*(P.ε+L)) := by
  let e := ‖y-yb‖
  have he : 0 ≤ e := norm_nonneg _
  have hc (c : Slow d) : |y c-yb c| ≤ e := by
    simpa only [e,Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (y-yb) c
  have hζ : 0 ≤ 1-P.β := sub_nonneg.mpr hβ1
  let Lw := P.m*((d+3)*(1-P.β)*X^2+P.β*X+(1-P.β)*X*(P.U+p))
  let Lv := P.η*(d+3)*(2*P.rate+1/P.τ)*X^2
  let Gw := P.m*(((1-P.β)*P.U*(P.ε+L)+P.β*(X+A)+
    ((d+3)*(1-P.β)*(X+A)+P.β)*K)*δ+(1-P.β)*X*(p*(P.ε+L)))
  let Gv := P.η*(Y0+(d+3)*(2*P.rate+1/P.τ)*(X+A)*V)*δ
  have hLw : 0 ≤ Lw := by dsimp [Lw]; positivity
  have hLmax : Lw ≤ P.lip (d := d) X p := le_max_left _ _
  have hGmax : Gw ≤ P.discrepancy (d := d) L X A K V Y0 δ (p*(P.ε+L)) := le_max_left _ _
  have hLmaxv : Lv ≤ P.lip (d := d) X p := le_max_right _ _
  have hGmaxv : Gv ≤ P.discrepancy (d := d) L X A K V Y0 δ (p*(P.ε+L)) := le_max_right _ _
  have hD0 : 0 ≤ (P.U+p)*e+p*(P.ε+L) := by positivity
  have hdrive (i : TrainingPort d) :
      |u i*(P.ε+min |y (.inr (i,0))| L)-ub i*(P.ε+yb (.inr (i,0)))| ≤
        (P.U+p)*e+p*(P.ε+L) :=
    drive_distance_to_affine hε hL (hu i).1 (hu i).2 (hex i).1 (hex i).2
      (hbranch i).1 (hbranch i).2 he (hc _)
  have hbase (i : TrainingPort d) : |ub i*(P.ε+yb (.inr (i,0)))| ≤ P.U*(P.ε+L) := by
    rw [abs_mul,abs_of_nonneg (hub i).1,abs_of_nonneg (add_nonneg hε (hbranch i).1)]
    exact mul_le_mul (hub i).2 (add_le_add le_rfl (hbranch i).2)
      (add_nonneg hε (hbranch i).1) hU
  have hbound : 0 ≤ P.lip (d := d) X p*e+
      P.discrepancy (d := d) L X A K V Y0 δ (p*(P.ε+L)) := by
    have hv0 : 0 ≤ Gv := by
      have hA : 0 ≤ A := (abs_nonneg (xb 0)).trans (hxb 0)
      dsimp [Gv]; positivity
    exact add_nonneg (mul_nonneg (hLw.trans hLmax) he) (hv0.trans hGmaxv)
  apply (pi_norm_le_iff_of_nonneg hbound).mpr
  intro c
  rw [Real.norm_eq_abs,Pi.sub_apply]
  rcases c with ⟨i,j⟩|⟨i,b⟩
  · have hw := relationWriter_distance (I := TrainingPort d) hβ hβ1 hm hX hδ he hD0
      (mul_nonneg hU (add_nonneg hε hL)) hK
      (fun k ↦ u k*(P.ε+min |y (.inr (k,0))| L))
      (fun k ↦ ub k*(P.ε+yb (.inr (k,0)))) x r xb rb
      (fun i j ↦ y (.inl (i,j))) (fun i j ↦ yb (.inl (i,j))) hx hr hxb hxd hrd
      (fun i j ↦ hc (.inl (i,j))) hWb hdrive hbase i j
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at hw
    simp only [writer,affineWriter]
    apply hw.trans
    calc
      _ = Lw*e+Gw := by dsimp [Lw,Gw]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hLmax he) hGmax
  · have hvd := valueWriter_distance (I := TrainingPort d) hη hrate hτ hX hδ he hV hY reward hreward
      x r xb rb (fun i b ↦ y (.inr (i,b))) (fun i b ↦ yb (.inr (i,b)))
      hx hr hxb hrb hxd hrd (fun i b ↦ hc (.inr (i,b))) hvb i b
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at hvd
    simp only [writer,affineWriter]
    apply hvd.trans
    calc
      _ = Lv*e+Gv := by dsimp [Lv,Gv]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hLmaxv he) hGmaxv

end
end MindFormal.A617Judgment.SupportLearning.SlowParameters
