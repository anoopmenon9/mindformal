import MindFormal.Equations.AdmittedMind
import MindFormal.Equations.Writing
set_option linter.style.header false
set_option linter.style.whitespace false

/-! CH1.2--4. The entire incoming row and full D3 gain are retained.
Balance is instantaneous; it is not a settled state of I--V and D4. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {C : Type*} [Fintype C]

def rowDamping (β receiver : ℝ) (presence activity : C → ℝ) : ℝ :=
  β*receiver+(1-β)*∑ j, presence j*activity j

def rowBalance (β receiver input : ℝ) (presence activity : C → ℝ) (j : C) : ℝ :=
  presence j*((1-β)*input+β*receiver)/rowDamping β receiver presence activity

theorem rank_one_zero_iff {a b F gain : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hg : 0 < gain) (p x w : C → ℝ) (hp : ∀ j, 0 ≤ p j) (hx : ∀ j, 0 ≤ x j) :
    (∀ j, gain*(p j*F-(a*w j+b*p j*(∑ k, w k*x k))) = 0) ↔
      ∀ j, w j = p j*F/(a+b*∑ k, p k*x k) := by
  let S := ∑ k, p k*x k
  let Q := ∑ k, w k*x k
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hx j)
  have hd : 0 < a+b*S := add_pos_of_pos_of_nonneg ha (mul_nonneg hb hS)
  constructor
  · intro h
    have hpoint (j : C) : a*w j+b*p j*Q = p j*F := by
      have hh := (mul_eq_zero.mp (h j)).resolve_left hg.ne'
      dsimp only [Q]
      linarith
    have hweighted : (a+b*S)*Q = F*S := by
      have hA : a*Q = ∑ j, a*w j*x j := by
        dsimp only [Q]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have hB : b*Q*S = ∑ j, b*p j*Q*x j := by
        dsimp only [S]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      calc
        (a+b*S)*Q = ∑ j, (a*w j+b*p j*Q)*x j := by
          calc
            (a+b*S)*Q = a*Q+b*Q*S := by ring
            _ = _ := by
              rw [hA,hB,← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ j, (p j*F)*x j := by simp_rw [hpoint]
        _ = F*S := by
          dsimp [S]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
    intro j
    apply (eq_div_iff hd.ne').mpr
    have hm := congrArg (fun z : ℝ ↦ z*(a+b*S)) (hpoint j)
    have hm' := congrArg (fun z : ℝ ↦ z*(b*p j)) hweighted
    nlinarith [hpoint j]
  · intro h j
    have hQ : Q = F*S/(a+b*S) := by
      calc
        Q = ∑ k, (p k*F/(a+b*S))*x k := by
          dsimp only [Q]
          apply Finset.sum_congr rfl; intro k _
          rw [h k]
        _ = (∑ k, (p k*F)*x k)/(a+b*S) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro k _; ring
        _ = F*S/(a+b*S) := by
          congr 1
          dsimp only [S]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring
    change gain*(p j*F-(a*w j+b*p j*Q)) = 0
    have hj : w j = p j*F/(a+b*S) := h j
    rw [hj,hQ]
    field_simp [hd.ne']
    ring

theorem full_row_zero_iff {β receiver input gain : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hr : 0 < receiver) (hg : 0 < gain)
    (p x w : C → ℝ) (hp : ∀ j, 0 ≤ p j) (hx : ∀ j, 0 ≤ x j) :
    (∀ j, gain*writerFactor β (p j) receiver (input-∑ k, w k*x k) (w j) = 0) ↔
      ∀ j, w j = rowBalance β receiver input p x j := by
  have hid (j : C) : writerFactor β (p j) receiver (input-∑ k, w k*x k) (w j) =
      p j*((1-β)*input+β*receiver) -
        (β*receiver*w j+(1-β)*p j*(∑ k, w k*x k)) := by
    unfold writerFactor; ring
  simp_rw [hid]
  exact rank_one_zero_iff (mul_pos hβ hr) (by linarith) hg p x w hp hx

theorem relation_forcing_loss {T Λ : Type*} {n : ℕ} [Fintype Λ]
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ) (i j : C) :
    assembledDrift d u q s (.inl (i,j)) =
      d.gain (fun a b ↦ |assembledResidual d u s a b|) *
      (d.presence (mindTrace s j)*((1-d.β)*
        (d.drive (u i) (q i) (mindValue s i)-
          ∑ k ∈ Finset.univ.erase j, mindRelation s i k*mindActivity s k)+
        d.β*mindActivity s i) -
      ((1-d.β)*d.presence (mindTrace s j)*mindActivity s j+d.β*mindActivity s i)*
        mindRelation s i j) := by
  classical
  change writerFactor d.β (d.presence (mindTrace s j)) (mindActivity s i)
    (d.drive (u i) (q i) (mindValue s i)-∑ k, mindRelation s i k*mindActivity s k)
      (mindRelation s i j) * _ = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hh := writer_forcing_loss d.β (d.presence (mindTrace s j))
    (mindActivity s j) (mindActivity s i) (d.drive (u i) (q i) (mindValue s i))
    (∑ k ∈ Finset.univ.erase j, mindRelation s i k*mindActivity s k) (mindRelation s i j)
  rw [show d.drive (u i) (q i) (mindValue s i)-
      (mindRelation s i j*mindActivity s j+∑ k ∈ Finset.univ.erase j,
        mindRelation s i k*mindActivity s k) =
      d.drive (u i) (q i) (mindValue s i)-mindRelation s i j*mindActivity s j-
        ∑ k ∈ Finset.univ.erase j, mindRelation s i k*mindActivity s k by ring,hh]
  ring

theorem admitted_row_balance {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (hI : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (i : Fin N) (hi : 0 < mindActivity s i) :
    (∀ j, assembledDrift I.drift u q s (.inl (i,j)) = 0) ↔
      ∀ j, mindRelation s i j = rowBalance I.β (mindActivity s i)
        (I.drive (u i) (q i) (mindValue s i))
        (fun k ↦ I.presence (mindTrace s k)) (mindActivity s) j := by
  have hg := hI.gain_positive (fun a b ↦ |assembledResidual I.drift u s a b|)
    (fun a b ↦ abs_nonneg _)
  have hh := full_row_zero_iff (input := I.drive (u i) (q i) (mindValue s i))
    hI.binding_positive hI.binding_lt_one hi hg
    (fun k ↦ I.presence (mindTrace s k)) (mindActivity s) (mindRelation s i)
    (fun k ↦ hI.presence_nonnegative _ (hs.2 k)) hs.1
  simpa only [assembledDrift,EquationInstance.drift,writerFactor,Sum.elim_inl,mul_comm] using hh

end
end MindFormal.CoholdingCH1
