import MindFormal.Tools.A699Shared.GridQuorumMeasure
import Mathlib.Algebra.BigOperators.Fin
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq

/-- Finite running reflection, including the initial value. Taking the
supremum of the negative parts is subtraction of the minimum with zero. -/
def finiteGridActivity {n : ℕ} (ν : ℝ) (t : Fin (n + 1) → ℝ)
    (u : Fin (n + 1) → ℝ) (l : Fin (n + 1)) : ℝ :=
  Real.exp (-ν * t l) * (u l +
    ((Finset.univ.sup fun k : Fin (n + 1) ↦ Real.toNNReal (-u (min k l)) : ℝ≥0) : ℝ))

def finiteGridQuorum {I : Type*} {n : ℕ} (ν : ℝ) (t : Fin (n + 1) → ℝ)
    (u : I → Fin (n + 1) → ℝ) (b : I → ℝ) (m : ℕ) : Prop :=
  ∃ l, ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s, b i ≤ finiteGridActivity ν t (u i) l

theorem finiteGridActivity_continuous {n : ℕ} (ν : ℝ) (t : Fin (n + 1) → ℝ)
    (l : Fin (n + 1)) : Continuous (fun u ↦ finiteGridActivity ν t u l) := by
  apply Continuous.const_mul
  apply Continuous.add (continuous_apply l)
  apply NNReal.continuous_coe.comp
  apply Continuous.finset_sup_apply
  intro k _
  exact continuous_real_toNNReal.comp (continuous_apply (min k l)).neg

theorem finiteGridQuorum_measurable {I : Type*} [Finite I] {n : ℕ}
    (ν : ℝ) (t : Fin (n + 1) → ℝ) (b : I → ℝ) (m : ℕ) :
    MeasurableSet {u : I → Fin (n + 1) → ℝ | finiteGridQuorum ν t u b m} := by
  let := Fintype.ofFinite I
  have he : {u : I → Fin (n + 1) → ℝ | finiteGridQuorum ν t u b m} =
      ⋃ l, ⋃ s : {s : Finset I // s.card = m},
        ⋂ i ∈ s.val, {u | b i ≤ finiteGridActivity ν t (u i) l} := by
    ext u
    simp only [mem_ofPred_eq, finiteGridQuorum, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨l, s, hsm, hs⟩
      exact ⟨l, ⟨s, hsm⟩, hs⟩
    · rintro ⟨l, s, hs⟩
      exact ⟨l, s.val, s.property, hs⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro l
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le measurable_const
    ((finiteGridActivity_continuous ν t l).measurable.comp (measurable_pi_apply i))

theorem sampledActivity_finite {H : ℝ} {n : ℕ} (ν : ℝ)
    (t : Fin (n + 1) → HorizonTime H) (ht : Monotone t)
    (f : C(HorizonTime H, ℝ)) (l : Fin (n + 1)) :
    sampledActivity ν (Finset.univ.image t) f (t l) =
      finiteGridActivity ν (fun k ↦ t k) (fun k ↦ f (t k)) l := by
  unfold sampledActivity sampledFloorRegulator finiteGridActivity
  rw [Finset.sup_image]
  congr 3
  apply Finset.sup_congr rfl
  intro k _
  dsimp only [Function.comp_def]
  rw [ht.map_min]

theorem sampledQuorum_finite {I : Type*} {H : ℝ} {n : ℕ} (ν : ℝ)
    (t : Fin (n + 1) → HorizonTime H) (ht : Monotone t)
    (f : I → C(HorizonTime H, ℝ)) (b : I → ℝ) (m : ℕ) :
    sampledQuorum ν (Finset.univ.image t) f b m ↔
      finiteGridQuorum ν (fun k ↦ t k) (fun i k ↦ f i (t k)) b m := by
  constructor
  · rintro ⟨u, hu, s, hsm, hs⟩
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨l, s, hsm, fun i hi ↦ (sampledActivity_finite ν t ht (f i) l) ▸ hs i hi⟩
  · rintro ⟨l, s, hsm, hs⟩
    exact ⟨t l, Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩,
      s, hsm, fun i hi ↦ (sampledActivity_finite ν t ht (f i) l).symm ▸ hs i hi⟩

theorem partialSum_continuous {n : ℕ} (l : Fin (n + 1)) :
    Continuous (fun z : Fin n → ℝ ↦ Fin.partialSum z l) := by
  induction l using Fin.inductionOn with
  | zero =>
    simpa only [Fin.partialSum_zero] using
      (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ (0 : ℝ)))
  | succ k ih =>
    simp_rw [Fin.partialSum_succ]
    exact ih.add (continuous_apply k)

def gridPrimitive {n : ℕ} (a : Fin (n + 1) → ℝ) (z : Fin n → ℝ)
    (l : Fin (n + 1)) : ℝ := a l + Fin.partialSum z l

theorem gridPrimitive_measurable {I : Type*} {n : ℕ} (a : I → Fin (n + 1) → ℝ) :
    Measurable (fun z : I → Fin n → ℝ ↦ fun i ↦ gridPrimitive (a i) (z i)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro l
  exact measurable_const.add ((partialSum_continuous l).measurable.comp (measurable_pi_apply i))

theorem partialSum_increments {n : ℕ} (u : Fin (n + 1) → ℝ) (l : Fin (n + 1)) :
    Fin.partialSum (fun k : Fin n ↦ u k.succ - u k.castSucc) l = u l - u 0 := by
  induction l using Fin.inductionOn with
  | zero => simp
  | succ k ih => rw [Fin.partialSum_succ, ih]; ring

end
end MindFormal.A699Shared
