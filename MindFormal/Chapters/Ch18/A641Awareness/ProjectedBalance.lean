import MindTag
import MindFormal.Run.A641Awareness.ProjectedDrift

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open GivenCompleteHistory
open scoped BigOperators

variable {N n : ℕ} {T Λ J D : Type*} [Fintype T] [Fintype Λ]
  (I : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
  (s : MindState (Fin N) n T Λ) (Q : D → Fin N → ℝ) (i : Fin N)

omit [Fintype T] in
/-- PV20.1.1 at continuous drift balance. P: the actual full II
coefficient at the supplied state/input/mode, and a fixed orthogonal
projection (the proof works for every fixed linear map). H: positive actual
gain and a balanced row. C: beta*x*QW equals the complete transverse forcing.
This is an instantaneous balance and asserts no convergence. -/
@[clause "23.10" 42]
theorem result_23_10_42_L645 (hM : 0 < rowGain I.drift u s)
    (hbal : ∀ j,assembledDrift I.drift u q s (.inl (i,j))=0) (k : D) :
    I.β*mindActivity s i*projectRow Q (mindRelation s i) k=
      fullRowForce I.drift u q s i*projectRow Q (fun j ↦ I.presence (mindTrace s j)) k := by
  have hh := projected_writer I.drift u q s Q i k
  simp only [projectRow,hbal,mul_zero,Finset.sum_const_zero] at hh
  change 0= -I.β*rowGain I.drift u s*mindActivity s i*
    (∑ j,Q k j*mindRelation s i j)+rowGain I.drift u s*fullRowForce I.drift u q s i*
      (∑ j,Q k j*I.presence (mindTrace s j)) at hh
  unfold projectRow
  have hp : rowGain I.drift u s *
      (I.β*mindActivity s i*(∑ j,Q k j*mindRelation s i j)-
        fullRowForce I.drift u q s i*(∑ j,Q k j*I.presence (mindTrace s j)))=0 := by
    nlinarith only [hh]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hM.ne')

omit [Fintype T] in
/-- Correct prediction is compatible with strict contraction. H: the
complete transverse presence vanishes, even if receiver error is zero.
C: the full projected drift is exactly minus the actual receiving dose
times the retained row, with its squared-norm contraction identity.
No scalar gain, trace or value is frozen by this calculation. -/
@[clause "23.10" 44]
theorem result_23_10_44_L645 [Fintype D]
    (hC : ∀ k,projectRow Q (fun j ↦ I.presence (mindTrace s j)) k=0) :
    (∀ k,projectRow Q (fun j ↦ assembledDrift I.drift u q s (.inl (i,j))) k=
      -I.β*rowGain I.drift u s*mindActivity s i*projectRow Q (mindRelation s i) k) ∧
    2*(∑ k,projectRow Q (mindRelation s i) k*
      projectRow Q (fun j ↦ assembledDrift I.drift u q s (.inl (i,j))) k)=
      -2*I.β*rowGain I.drift u s*mindActivity s i*
        (∑ k,(projectRow Q (mindRelation s i) k)^2) := by
  have hh (k : D) :
      projectRow Q (fun j ↦ assembledDrift I.drift u q s (.inl (i,j))) k=
        -I.β*rowGain I.drift u s*mindActivity s i*projectRow Q (mindRelation s i) k := by
    have hp := projected_writer I.drift u q s Q i k
    change _= -I.β*rowGain I.drift u s*mindActivity s i*projectRow Q (mindRelation s i) k+
      rowGain I.drift u s*fullRowForce I.drift u q s i*
        projectRow Q (fun j ↦ I.presence (mindTrace s j)) k at hp
    simpa only [hC,mul_zero,add_zero] using hp
  refine ⟨hh,?_⟩
  simp_rw [hh]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype T] in
/-- The positive-activity, zero-transverse-presence balance forces the
projected row to vanish. Every projected coordinate is retained; no noisy
stationary distribution is replaced by this deterministic coefficient zero. -/
@[clause "23.10" 46]
theorem result_23_10_46_L645 (hβ : 0 < I.β) (hx : 0 < mindActivity s i)
    (hM : 0 < rowGain I.drift u s)
    (hbal : ∀ j,assembledDrift I.drift u q s (.inl (i,j))=0)
    (hC : ∀ k,projectRow Q (fun j ↦ I.presence (mindTrace s j)) k=0) :
    ∀ k,projectRow Q (mindRelation s i) k=0 := by
  intro k
  have hh := result_23_10_42_L645 I u q s Q i hM hbal k
  rw [hC k,mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_pos hβ hx).ne'

end
end MindFormal.A641Awareness
