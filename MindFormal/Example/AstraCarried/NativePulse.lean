import MindFormal.Example.AstraCarried.Reference
import MindFormal.Example.AstraCarried.PulsePool

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N : ℕ}

theorem reference_target (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    (C.reference P z).target i t = normalizedTarget (17 / 1000) (1 / 10)
      (fun j ↦ max (C.input t j + ∑ k, mindRelation z.val j k *
        mindActivity ((C.reference P z).state t) k) 0) i := by
  unfold PhysicalGlobalData.target
  rw [reference_input C P z ht, reference_focus]
  change normalizedTarget (coefficients N P 1).activity.σ (coefficients N P 1).activity.g
    (assembledInputs (coefficients N P 1) (C.input t) 0 ((C.reference P z).state t)) i = _
  rw [coefficients_sigma, coefficients_g]
  congr 1
  funext j
  simp only [assembledInputs, rawInput, CoholdingExample.coefficients_transform,
    CoholdingExample.coefficients_drive, CoholdingExample.coefficients_residue,
    Pi.zero_apply, zero_div, add_zero, reference_bank C P z ht]

/-- The held-bank reference still moves every feature and its entire
normalized pool. A primitive pulse on S creates the cue, with no clamp. -/
theorem reference_pulse (C : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (hz : ∀ i, mindActivity z.val i = 0)
    (S : Finset (Fin N)) {H U K lo hi : ℝ} (_hH : 0 ≤ H) (hK : 0 ≤ K)
    (hW : ∀ i j, |mindRelation z.val i j| ≤ K)
    (hU : N * K ≤ U) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hlh : lo ≤ hi)
    (hlow : (lo + 1 / 10) * (17 / 1000 + S.card * U + N * (N * K)) ≤ U - N * K)
    (hupp : U + N * K ≤ (hi + 1 / 10) * (S.card * (U - N * K)))
    (hzero : N * K ≤ (1 / 10) * (S.card * (U - N * K)))
    (hC : ∀ t ∈ Ioc 0 H, C.input t = fun i ↦ if i ∈ S then U else 0) :
    (∀ t ∈ Icc 0 H, ∀ i ∈ S,
      mindActivity ((C.reference P z).state t) i ∈
        Icc (referenceActivity P.ν lo 0 t) (referenceActivity P.ν hi 0 t)) ∧
    (∀ t ∈ Icc 0 H, ∀ i ∉ S, mindActivity ((C.reference P z).state t) i = 0) := by
  let R := C.reference P z
  have hR0 (i : Fin N) : mindActivity (R.state 0) i = 0 := by
    rw [physicalGlobal_state_zero]
    exact hz i
  have htargets (t : ℝ) (ht : t ∈ Ioc 0 H) :
      (∀ i ∈ S, R.target i t ∈ Icc lo hi) ∧ (∀ i ∉ S, R.target i t = 0) := by
    let r := fun i ↦ ∑ j, mindRelation z.val i j * mindActivity (R.state t) j
    have hr (i : Fin N) : |r i| ≤ N * K := by
      have hx (j : Fin N) : |mindActivity (R.state t) j| ≤ 1 := by
        rw [abs_of_nonneg (((physicalGlobal_coordinate_fields R).2 t ht.1.le).1 j)]
        exact reference_activity_le_one C P z (fun j ↦ by rw [hz]; norm_num) ht.1.le j
      calc
        _ ≤ ∑ j, |mindRelation z.val i j * mindActivity (R.state t) j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, K := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hW i j) (hx j) (abs_nonneg _) hK).trans_eq (mul_one K)
        _ = _ := by simp
    have hh := pulseTarget_bounds S (by norm_num : (0 : ℝ) < 17 / 1000)
      (by norm_num : (0 : ℝ) ≤ 1 / 10) (by positivity : (0 : ℝ) ≤ N * K)
      hU hlo hhi (by simpa using hlow) hupp hzero r hr
    have he (i : Fin N) : R.target i t =
        normalizedTarget (17 / 1000) (1 / 10) (pulseInputs S U r) i := by
      rw [reference_target C P z ht.1.le, hC t ht]
      rfl
    simpa only [he] using hh
  have henclose (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
      (hT : ∀ s ∈ Ioc 0 t, a ≤ R.target i s ∧ R.target i s ≤ b) :
      referenceActivity P.ν a 0 t ≤ mindActivity (R.state t) i ∧
        mindActivity (R.state t) i ≤ referenceActivity P.ν b 0 t := by
    have hh := R.activity_from_bounds i (a := 0) le_rfl ht.1 ha hb hab le_rfl hT
      (by intro s _; change |(0 : ℝ) - 0| ≤ 0; norm_num)
    rw [hR0] at hh
    have hν : R.data.activity.ν = (P.ν : ℝ) := coefficients_nu N P 1
    simpa only [sub_zero, mul_zero, add_zero, hν] using hh
  constructor
  · intro t ht i hiS
    exact henclose t ht i lo hi hlo hhi hlh
      (fun s hs ↦ (htargets s ⟨hs.1, hs.2.trans ht.2⟩).1 i hiS)
  · intro t ht i hiS
    have hh := henclose t ht i 0 0 le_rfl le_rfl le_rfl (fun s hs ↦ by
      rw [(htargets s ⟨hs.1, hs.2.trans ht.2⟩).2 i hiS]
      exact ⟨le_rfl, le_rfl⟩)
    simpa [referenceActivity] using le_antisymm hh.2 hh.1

end
end MindFormal.AstraCarried
