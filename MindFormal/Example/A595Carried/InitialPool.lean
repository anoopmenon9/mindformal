import MindFormal.Example.A595Carried.EnteredPage

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set PageFamily
open scoped BigOperators

/-- All rows, including the diagonal, are compared with their entering
values. The bound keeps the live pulse, residue and every value element. -/
theorem entered_raw_error {N : ℕ} (P : Parameters N)
    (z z₀ : MindState (Fin N) 2 Unit Unit) (u q : Fin N → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hz : PhysicalMindState z)
    (hx : ∀ i,mindActivity z i ≤ 1) (hr : ∀ i,mindTrace z i () ≤ 1)
    (hw : ∀ i j,|mindRelation z i j-mindRelation z₀ i j| ≤ δ)
    (hu : 0 ≤ u) (hq : ∀ i,q i ∈ ({0,1} : Set ℝ)) (i : Fin N) :
    |corridorRaw (canonicalPresenceData (mind P).drift) u q z i-
      (u i+∑ j,mindRelation z₀ i j*mindActivity z j)| ≤ N*δ+4*P.a := by
  have hd := drive_bounds P.a_pos.le (hu i) (hq i) (mindValue z i)
  have he : |drive P.a (u i) (q i) (mindValue z i)-u i| ≤ 3*P.a :=
    abs_le.mpr ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have hres : |P.a*mindTrace z i ()| ≤ P.a := by
    rw [abs_of_nonneg (mul_nonneg P.a_pos.le (hz.2 i ()))]
    nlinarith [hr i,P.a_pos]
  have hp : |∑ j,(mindRelation z i j-mindRelation z₀ i j)*mindActivity z j| ≤ N*δ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin N,δ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul,abs_of_nonneg (hz.1 j)]
        exact (mul_le_mul_of_nonneg_right (hw i j) (hz.1 j)).trans
          (by nlinarith [hx j])
      _ = _ := by simp
  change |drive P.a (u i) (q i) (mindValue z i)+P.a*mindTrace z i ()+
    (∑ j,mindRelation z i j*mindActivity z j)-
      (u i+∑ j,mindRelation z₀ i j*mindActivity z j)| ≤ _
  have hid : drive P.a (u i) (q i) (mindValue z i)+P.a*mindTrace z i ()+
    (∑ j,mindRelation z i j*mindActivity z j)-
      (u i+∑ j,mindRelation z₀ i j*mindActivity z j)=
    (drive P.a (u i) (q i) (mindValue z i)-u i)+P.a*mindTrace z i ()+
      ∑ j,(mindRelation z i j-mindRelation z₀ i j)*mindActivity z j := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add he hres)) hp).trans_eq (by ring))

theorem entered_pool_error {N : ℕ} (P : Parameters N)
    (z z₀ : MindState (Fin N) 2 Unit Unit) (u q : Fin N → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hz : PhysicalMindState z)
    (hx : ∀ i,mindActivity z i ≤ 1) (hr : ∀ i,mindTrace z i () ≤ 1)
    (hw : ∀ i j,|mindRelation z i j-mindRelation z₀ i j| ≤ δ)
    (hu : 0 ≤ u) (hq : ∀ i,q i ∈ ({0,1} : Set ℝ))
    (hW₀ : ∀ i j,0 ≤ mindRelation z₀ i j) (i : Fin N) :
    |assembledInputs (canonicalPresenceData (mind P).drift) u q z i-
      (u i+∑ j,mindRelation z₀ i j*mindActivity z j)| ≤ N*δ+4*P.a := by
  have hn : 0 ≤ u i+∑ j,mindRelation z₀ i j*mindActivity z j :=
    add_nonneg (hu i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW₀ i j) (hz.1 j))
  have h := abs_max_sub_max_le_abs
    (corridorRaw (canonicalPresenceData (mind P).drift) u q z i)
    (u i+∑ j,mindRelation z₀ i j*mindActivity z j) 0
  rw [max_eq_left hn] at h
  exact h.trans (entered_raw_error P z z₀ u q hδ hz hx hr hw hu hq i)

end
end MindFormal.A595Carried
