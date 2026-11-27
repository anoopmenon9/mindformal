import MindFormal.Example.A699Shared.SeedReadEnvelope
import MindFormal.Example.AstraCarried.BatteryReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal
variable {N : ℕ}

def binarySeedRead (accepted high : Bool) (recipient first : Fin N) : ReadSpec N where
  hit := if accepted then {recipient} else ∅
  miss := if accepted then ∅ else {recipient}
  retain := if high then {first} else ∅
  holdFrom := 0

theorem choose_seed_deficit (P : Parameters) {ρ : ℝ} (hρ : 0 < ρ)
    (H : ℝ≥0) (hH : 0 < H) :
    ∃ D : ℝ, 0 < D ∧ D < 1/1000 ∧ D < ρ/2 ∧
      4*D ≤ (1/100 : ℝ)*(1-Real.exp (-(P.ν : ℝ)*H)) := by
  have hν : (0 : ℝ) < P.ν := by exact_mod_cast P.ν_pos
  have hex : 0 < 1-Real.exp (-(P.ν : ℝ)*H) := by
    have h := Real.exp_lt_one_iff.mpr (show -(P.ν : ℝ)*H < 0 by
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hν) hH)
    linarith
  let g : ℝ := (1/100)*(1-Real.exp (-(P.ν : ℝ)*H))
  have hg : 0 < g := mul_pos (by norm_num) hex
  let D := min (ρ/4) (min (1/2000) (g/8))
  have hD : 0 < D := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hρD : D ≤ ρ/4 := min_le_left _ _
  have hsmall : D ≤ 1/2000 := (min_le_right _ _).trans (min_le_left _ _)
  have hgap : D ≤ g/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨D,hD,by linarith,by linarith,?_⟩
  change 4*D ≤ g
  linarith

/-- Complete seeded help/harm reference margins. The recipient starts
strictly below awareness in both experiments; the high first whole is
retained simultaneously. Every feature follows the moving normalized
pool, and the reference is transferred to the native full writer by
`acquired_priced_seed_battery`. -/
theorem binary_seed_read_margin (P : Parameters) (W : RelationBank N)
    (a r : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i)
    (H : ℝ≥0) (accepted high : Bool) (recipient first : Fin N)
    {D : ℝ} (hD : 0 < D) (hDsmall : D < 1 / 1000)
    (hgap : 4 * D ≤ (1 / 100 : ℝ) * (1 - Real.exp (-(P.ν : ℝ) * H)))
    (hstart : a recipient = 1 / 50 - D) (hfirst : high = true → 3 / 100 ≤ a first)
    (henv : ∀ t ∈ Icc (0 : ℝ) H,
      let C := Calendar.constant (0 : Fin N → ℝ) (fun _ ↦ le_rfl)
      let z : PhysicalState N 1 Unit Unit := ⟨seedState W a r,seedState_physical W a r ha hr⟩
      (accepted=true → 3/100 ≤ (C.reference P z).target recipient t) ∧
      (accepted=false → (C.reference P z).target recipient t ≤ 1/55) ∧
      (high=true → 3/100 ≤ (C.reference P z).target first t)) :
    (binarySeedRead accepted high recipient first).margin H (1/50) (D/2)
      (referencePath (Calendar.constant 0 (fun _ ↦ le_rfl)) P
        ⟨seedState W a r,seedState_physical W a r ha hr⟩ H) := by
  let C := Calendar.constant (0 : Fin N → ℝ) (fun _ ↦ le_rfl)
  let z : PhysicalState N 1 Unit Unit := ⟨seedState W a r,seedState_physical W a r ha hr⟩
  let R := C.reference P z
  let x := idealActivity P W 0 (fun _ ↦ le_rfl) a ha
  have hν : (0 : ℝ) ≤ P.ν := by exact_mod_cast P.ν_pos.le
  have hxeq (t : HorizonTime (H : ℝ)) : mindActivity (referencePath C P z H t) = x t := by
    rw [referencePath_eval,reference_activity_trace_global P W 0 (fun _ ↦ le_rfl) a ha r hr t.2.1]
    rfl
  have hT (i : Fin N) (t : ℝ) : R.target i t ∈ Icc (0 : ℝ) 1 :=
    ⟨(R.target_bounds i t).1, (R.target_bounds i t).2.le.trans (sub_le_self _
      R.data.activity.g_pos.le)⟩
  have lower (i : Fin N) (hen : ∀ t ∈ Icc (0 : ℝ) H, 3/100 ≤ R.target i t)
      (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) : referenceActivity P.ν (3/100) (a i) t ≤ x t i :=
    (seed_reference_envelope P W 0 (fun _ ↦ le_rfl) a r ha hr H i
      (by norm_num : (0 : ℝ) ≤ 3/100) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
      (fun s hs ↦ ⟨hen s hs,(hT i s).2⟩) t ht).1
  refine ⟨?_,?_,?_⟩
  · intro i hi
    cases accepted with
    | false => simp [binarySeedRead] at hi
    | true =>
      simp only [binarySeedRead,ite_true,Finset.mem_singleton] at hi
      subst i
      rw [hxeq]
      have hl := lower recipient (fun t ht ↦ (henv t ht).1 rfl) H ⟨H.coe_nonneg,le_rfl⟩
      rw [hstart] at hl
      have hc := referenceActivity_crossing hν H.coe_nonneg hD.le
        (α := (1/50 : ℝ)) (u := (3/100 : ℝ)) (by norm_num at hgap ⊢; exact hgap)
      linarith
  · intro t i hi
    cases accepted with
    | true => simp [binarySeedRead] at hi
    | false =>
      simp only [binarySeedRead,Bool.false_eq_true,ite_false,Finset.mem_singleton] at hi
      subst i
      rw [hxeq]
      have hu := (seed_reference_envelope P W 0 (fun _ ↦ le_rfl) a r ha hr H recipient
        (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/55) (by norm_num)
        (fun s hs ↦ ⟨(hT recipient s).1,(henv s hs).2.1 rfl⟩) t t.2).2
      rw [hstart] at hu
      have hc := referenceActivity_ceiling hν t.2.1
        (le_rfl : (1/50 : ℝ)-D ≤ 1/50-D) (show (1/55 : ℝ) ≤ 1/50-D by linarith)
      linarith
  · intro t _ i hi
    cases high with
    | false => simp [binarySeedRead] at hi
    | true =>
      simp only [binarySeedRead,ite_true,Finset.mem_singleton] at hi
      subst i
      rw [hxeq]
      have hl := lower first (fun s hs ↦ (henv s hs).2.2 rfl) t t.2
      have hc := referenceActivity_floor hν t.2.1 (hfirst rfl) (le_rfl : (3/100 : ℝ) ≤ 3/100)
      linarith

end
end MindFormal.A699Shared
