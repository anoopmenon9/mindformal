import MindFormal.Example.AstraCarried.ShortAperture
import MindFormal.Example.AstraCarried.IdealActivity

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
variable {N : ℕ}

/-- The moving-feature aperture gives actual activity margins by the
exact I equation. A strict target gap persists to a strict deadline
activity gap; a zero target with a blank start stays zero throughout. -/
theorem short_read_activity (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (good bad : Finset (Fin N)) {req : ℝ} (hreq : 0 ≤ req)
    (hgood : ∀ i ∈ good, req < heldTarget W U a i)
    (hbad : ∀ i ∈ bad, heldSurplus W U a i < 0)
    (hzero : ∀ i ∈ good ∪ bad, a i = 0) :
    ∃ H : ℝ, 0 < H ∧ ∀ t ∈ Icc 0 H,
      (∀ i ∈ good, (req+heldTarget W U a i)/2 * (1-Real.exp (-(P.ν : ℝ)*t)) ≤
        idealActivity P W U hU a ha t i) ∧
      (∀ i ∈ bad, idealActivity P W U hU a ha t i = 0) := by
  obtain ⟨H,hH,hT⟩ := short_target_aperture P W U hU a ha good bad req hgood hbad
  let C := Calendar.constant U hU
  let z : PhysicalState N 1 Unit Unit :=
    ⟨seedState W a 0,seedState_physical W a 0 ha (fun _ ↦ le_rfl)⟩
  let R := C.reference P z
  have hx0 (i : Fin N) : mindActivity (R.state 0) i = a i := by
    rw [physicalGlobal_state_zero]
    rfl
  refine ⟨H,hH,?_⟩
  intro t ht
  have hν : R.data.activity.ν = (P.ν : ℝ) := coefficients_nu N P 1
  constructor
  · intro i hi
    let lo := (req+heldTarget W U a i)/2
    have hlo : 0 ≤ lo := by dsimp [lo]; linarith [hgood i hi]
    have hlo1 : lo ≤ 1 := by
      have htarget := normalizedTarget_bounds (17/1000) (1/10)
        (fun j ↦ max (U j+∑ k, W (j,k)*a k) 0) i
        (by norm_num) (by norm_num) (by norm_num) (fun j ↦ le_max_right _ _)
      change 0 ≤ heldTarget W U a i ∧ heldTarget W U a i < 1-1/10 at htarget
      dsimp [lo]
      linarith [hgood i hi]
    have hh := R.activity_from_bounds i (a := 0) le_rfl ht.1 hlo (by norm_num : (0 : ℝ) ≤ 1)
      hlo1 (le_rfl : (0 : ℝ) ≤ 0) (fun s hs ↦
        ⟨((hT 0 (fun _ ↦ le_rfl) s ⟨hs.1.le,hs.2.trans ht.2⟩).1 i hi).le,
          (R.target_bounds i s).2.le.trans (sub_le_self 1 R.data.activity.g_pos.le)⟩)
      (by intro s _; change |(0 : ℝ)-0| ≤ 0; norm_num)
    rw [hx0,hzero i (Finset.mem_union_left _ hi),hν] at hh
    simpa [referenceActivity,lo,mul_sub,idealActivity,R,C,z] using hh.1
  · intro i hi
    have hh := R.activity_from_bounds i (a := 0) le_rfl ht.1 le_rfl le_rfl le_rfl
      (le_rfl : (0 : ℝ) ≤ 0) (fun s hs ↦ by
        rw [(hT 0 (fun _ ↦ le_rfl) s ⟨hs.1.le,hs.2.trans ht.2⟩).2 i hi]
        exact ⟨le_rfl,le_rfl⟩)
      (by intro s _; change |(0 : ℝ)-0| ≤ 0; norm_num)
    rw [hx0,hzero i (Finset.mem_union_right _ hi),hν] at hh
    simp only [referenceActivity,sub_zero,mul_zero,add_zero,zero_mul] at hh
    simpa only [idealActivity] using le_antisymm hh.2 hh.1

end
end MindFormal.AstraCarried
