import MindFormal.Run.A630TwoRaces.Paths
import MindFormal.Run.PhysicalNativeReads
set_option linter.style.header false

/-! Closed upper qualification sets, including flat reads and qualification
at zero. Absence of a finite requirement is represented explicitly. -/
namespace MindFormal.A630TwoRaces
noncomputable section
open Set
open scoped Topology
attribute [local instance] Classical.propDecidable

def qualificationSet (f : C(NNReal, ℝ)) (bar : ℝ) : Set ℝ :=
  {x | 0 ≤ x ∧ bar ≤ f x.toNNReal}

def readRequirement (f : C(NNReal, ℝ)) (bar : ℝ) : Option ℝ :=
  if (qualificationSet f bar).Nonempty then some (sInf (qualificationSet f bar)) else none

theorem requirement_iff (f : C(NNReal, ℝ)) (hm : Monotone f) (bar : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    bar ≤ f x.toNNReal ↔ ∃ h, readRequirement f bar = some h ∧ h ≤ x := by
  have hc : IsClosed (qualificationSet f bar) :=
    isClosed_Ici.inter (isClosed_le continuous_const
      (f.continuous.comp continuous_real_toNNReal))
  have hb : BddBelow (qualificationSet f bar) := ⟨0, fun _ h ↦ h.1⟩
  by_cases hn : (qualificationSet f bar).Nonempty
  · have hmem := hc.csInf_mem hn hb
    rw [readRequirement, ite_eq_left hn]
    constructor
    · intro h
      exact ⟨_, rfl, csInf_le hb ⟨hx, h⟩⟩
    · rintro ⟨h, he, hh⟩
      cases Option.some.inj he
      exact hmem.2.trans (hm (Real.toNNReal_mono hh))
  · rw [readRequirement, ite_eq_right hn]
    constructor
    · intro h; exact False.elim (hn ⟨x, hx, h⟩)
    · rintro ⟨h, he, _⟩; cases he

def readAtValue {n : ℕ} {T : Type*} (f : C(NativeReadState n T, ℝ))
    (v : Fin n → T → ℝ) : C(NNReal, ℝ) :=
  ⟨fun x ↦ f ⟨(x, v), x.coe_nonneg⟩, by
    apply f.continuous.comp
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk continuous_const⟩

def focusRequirement (α : ℝ) (need : Option ℝ) : Option ℝ := need.map (max α)

theorem focus_requirement_iff (f : C(NNReal, ℝ)) (hm : Monotone f) (α bar : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    (α ≤ x ∧ bar ≤ f x.toNNReal) ↔
      ∃ h, focusRequirement α (readRequirement f bar) = some h ∧ h ≤ x := by
  rw [requirement_iff f hm bar hx]
  cases he : readRequirement f bar with
  | none => simp [focusRequirement]
  | some h => simp [focusRequirement, and_comm]

theorem reference_nonnegative {ν T z t : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T)
    (hz : 0 ≤ z) (ht : 0 ≤ t) : 0 ≤ referenceActivity ν T z t := by
  have he : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h := add_nonneg (mul_nonneg hT (sub_nonneg.mpr he))
    (mul_nonneg hz (Real.exp_pos (-ν * t)).le)
  dsimp [referenceActivity]
  nlinarith

theorem held_read_time {N : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (T z : Fin N → ℝ) (hT : ∀ i, 0 ≤ T i) (hz : ∀ i, 0 ≤ z i)
    (read : Fin N → C(NNReal, ℝ)) (hm : ∀ i, Monotone (read i))
    (bar : ℝ) (menu : Finset (Fin N)) :
    heldFirstTime ν T z (fun i ↦ readRequirement (read i) bar) menu ≤ (t : WithTop ℝ) ↔
      ∃ i ∈ menu, ∃ s ∈ Icc 0 t, bar ≤ read i (referenceActivity ν (T i) (z i) s).toNNReal := by
  rw [heldFirstTime_iff hν ht]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  apply exists_congr
  intro s
  apply and_congr_right
  intro hs
  exact (requirement_iff (read i) (hm i) bar
    (reference_nonnegative hν.le (hT i) (hz i) hs.1)).symm

theorem held_focus_time {N : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (T z : Fin N → ℝ) (hT : ∀ i, 0 ≤ T i) (hz : ∀ i, 0 ≤ z i)
    (read : Fin N → C(NNReal, ℝ)) (hm : ∀ i, Monotone (read i)) (α bar : ℝ) :
    heldFirstTime ν T z (fun i ↦ focusRequirement α (readRequirement (read i) bar))
      Finset.univ ≤ (t : WithTop ℝ) ↔
      ∃ i, ∃ s ∈ Icc 0 t, α ≤ referenceActivity ν (T i) (z i) s ∧
        bar ≤ read i (referenceActivity ν (T i) (z i) s).toNNReal := by
  rw [heldFirstTime_iff hν ht]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  apply exists_congr
  intro s
  apply and_congr_right
  intro hs
  exact (focus_requirement_iff (read i) (hm i) α bar
    (reference_nonnegative hν.le (hT i) (hz i) hs.1)).symm

end
end MindFormal.A630TwoRaces
