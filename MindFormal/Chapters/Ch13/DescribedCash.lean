import MindFormal.Chapters.Ch13.ProspectCurves
import MindFormal.Chapters.Ch13.DescribedReference
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set
open scoped BigOperators

def completeComparator (F residual : ℝ → ℝ) (sign amount : ℝ) : ℝ :=
  F amount - sign * residual amount

def prospectRead (F : ℝ → ℝ) (weight high low : ℝ) : ℝ :=
  F low + weight * (F high - F low)

theorem rational_inverse {A P D amount level : ℝ}
    (hpool : P + D * amount ≠ 0) (hlevel : A - D * level ≠ 0)
    (hroot : Prospect.branch A P D amount = level) :
    amount = P * level / (A - D * level) := by
  have hh : A * amount = level * (P + D * amount) := (div_eq_iff hpool).mp hroot
  apply (eq_div_iff hlevel).mpr
  nlinarith

theorem rational_shift_positive {A P D amount : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hD : 0 < D) (hm : 0 ≤ amount) :
    0 < A - D * Prospect.branch A P D amount := by
  have hd : 0 < P + D * amount := by positivity
  have he : A - D * Prospect.branch A P D amount = A * P / (P + D * amount) := by
    dsimp [Prospect.branch]
    field_simp
    ring
  rw [he]
  exact div_pos (mul_pos hA hP) hd

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]

/-- FF1.2 on the actual complete-field code. The rational curve is derived
from the whole pool, settled presence, code read and all other contributions.
The constant residual is retained; represented-range membership proves both
admissibility of the explicit amount and positivity of its denominator. -/
theorem cash_constant_reference (I : EquationInstance N n T Λ J)
    (projection : T → Fin n → ℝ) (u q : ℝ → Fin N → ℝ)
    (bank : ℝ → MindState (Fin N) n T Λ) (code : Fin N) (amounts : Set ℝ)
    (P D d γ baseline sign d0 weight high low : ℝ) (residual : ℝ → ℝ)
    (hP : 0 < P) (hD : 0 < D) (hA : 0 < γ * (d - I.activity.g * D))
    (h_nonneg : ∀ m ∈ amounts, 0 ≤ m)
    (h_active : ∀ m ∈ amounts, 0 ≤ (d - I.activity.g * D) * m)
    (h_fields : ∀ m ∈ amounts,
      (assembledInputs I.drift (u m) (q m) (bank m)) code = I.activity.g * P + d * m ∧
      pool I.activity.σ (assembledInputs I.drift (u m) (q m) (bank m)) = P + D * m)
    (h_presence : ∀ m ∈ amounts, I.presence (mindTrace (bank m) code) =
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift (u m) (q m) (bank m)) code)
    (h_reads : ∀ m ∈ amounts, (∑ a, ∑ b, projection a b * mindValue (bank m) code b a) = γ)
    (h_other : ∀ m ∈ amounts, (∑ j ∈ Finset.univ.erase code,
      I.presence (mindTrace (bank m) j) * ∑ a, ∑ b, projection a b * mindValue (bank m) j b a) = baseline)
    (h_residual : ∀ m ∈ amounts, residual m = d0)
    (h_range : prospectRead (fun m ↦ Prospect.projectedForecast I projection (bank m) - baseline)
        weight high low + sign * d0 ∈
      (fun m ↦ Prospect.projectedForecast I projection (bank m) - baseline) '' amounts) :
    let F := fun m ↦ Prospect.projectedForecast I projection (bank m) - baseline
    let Q := prospectRead F weight high low
    let A := γ * (d - I.activity.g * D)
    let mstar := P * (Q + sign * d0) / (A - D * (Q + sign * d0))
    0 < A - D * (Q + sign * d0) ∧ mstar ∈ amounts ∧
      (∀ m ∈ amounts, completeComparator F residual sign m = Q ↔ m = mstar) ∧
      sign * mstar = sign * (P * (Q + sign * d0) / (A - D * (Q + sign * d0))) := by
  intro F Q A mstar
  have hF (m : ℝ) (hm : m ∈ amounts) : F m = Prospect.branch A P D m := by
    exact Prospect.complete_field_branch I projection (u m) (q m) (bank m) code P D d γ baseline m
      (by nlinarith [mul_nonneg hD.le (h_nonneg m hm)]) (h_active m hm)
      (h_fields m hm) (h_presence m hm) (h_reads m hm) (h_other m hm)
  obtain ⟨root, hr, he⟩ := h_range
  change F root = Q + sign * d0 at he
  have hd : 0 < A - D * (Q + sign * d0) := by
    rw [← he, hF root hr]
    exact rational_shift_positive hA hP hD (h_nonneg root hr)
  have root_eq : root = mstar := by
    apply rational_inverse (by nlinarith [mul_nonneg hD.le (h_nonneg root hr)] : P + D * root ≠ 0) hd.ne'
    exact (hF root hr).symm.trans he
  refine ⟨hd, root_eq ▸ hr, ?_, rfl⟩
  intro m hm
  constructor
  · intro hc
    have hf : Prospect.branch A P D m = Q + sign * d0 := by
      rw [← hF m hm]
      dsimp [completeComparator] at hc
      rw [h_residual m hm] at hc
      linarith
    exact rational_inverse (by nlinarith [mul_nonneg hD.le (h_nonneg m hm)] : P + D * m ≠ 0) hd.ne' hf
  · intro hmstar
    have hmroot : m = root := hmstar.trans root_eq.symm
    rw [hmroot]
    dsimp [completeComparator]
    rw [he, h_residual root hr]
    ring

/-- FF1.2's zero-low-outcome, zero-residual reduction at the same rational
coefficients. The amount is between the two outcomes for every weight in
[0,1], including both endpoint weights. -/
theorem cash_zero_low {A P D h w : ℝ} (hA : 0 < A) (hP : 0 < P)
    (hD : 0 < D) (hh : 0 ≤ h) (hw : w ∈ Icc (0 : ℝ) 1) :
    P * (w * Prospect.branch A P D h) / (A - D * (w * Prospect.branch A P D h)) =
      P * w * h / (P + D * h * (1 - w)) ∧
    P * w * h / (P + D * h * (1 - w)) ∈ Icc (0 : ℝ) h := by
  have hw0 : 0 ≤ w := hw.1
  have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  have hd : 0 < P + D * h := by positivity
  have hd' : 0 < P + D * h * (1 - w) := by positivity
  have hshift : 0 < A - D * (w * Prospect.branch A P D h) := by
    have he : A - D * (w * Prospect.branch A P D h) = A * (P + D * h * (1 - w)) / (P + D * h) := by
      dsimp [Prospect.branch]
      field_simp
      ring
    rw [he]; positivity
  constructor
  · dsimp [Prospect.branch]
    dsimp [Prospect.branch] at hshift
    apply (div_eq_div_iff hshift.ne' hd'.ne').mpr
    field_simp [hd.ne']
    ring
  · refine ⟨div_nonneg (by positivity) hd'.le, (div_le_iff₀ hd').mpr ?_⟩
    have hp : 0 ≤ P * h * (1 - w) := by positivity
    have hs : 0 ≤ D * h ^ 2 * (1 - w) := by positivity
    nlinarith

/-- Strictly positive rational fields preserve the amount order on the
entire nonnegative represented range. -/
theorem rational_order {A P D x y : ℝ} (hA : 0 < A) (hP : 0 < P) (hD : 0 < D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Prospect.branch A P D x ≤ Prospect.branch A P D y ↔ x ≤ y := by
  have hdx : 0 < P + D * x := by positivity
  have hdy : 0 < P + D * y := by positivity
  have hAP : 0 < A * P := mul_pos hA hP
  dsimp [Prospect.branch]
  rw [div_le_div_iff₀ hdx hdy]
  constructor
  · intro hc
    have he : A * P * x ≤ A * P * y := by nlinarith only [hc]
    exact le_of_mul_le_mul_left he hAP
  · intro hc
    have he := mul_le_mul_of_nonneg_left hc hAP.le
    nlinarith only [he]

/-- All of FF1.2 at the actual complete-field code, including nonzero
lesser outcomes, constant residual shifts, signed conversion, the zero
residual amount bracket and the zero-outcome closed-form reduction. -/
theorem cash_reference (I : EquationInstance N n T Λ J)
    (projection : T → Fin n → ℝ) (u q : ℝ → Fin N → ℝ)
    (bank : ℝ → MindState (Fin N) n T Λ) (code : Fin N) (amounts : Set ℝ)
    (P D d γ baseline sign d0 weight high low : ℝ) (residual : ℝ → ℝ)
    (hP : 0 < P) (hD : 0 < D) (hA : 0 < γ * (d - I.activity.g * D))
    (h_nonneg : ∀ m ∈ amounts, 0 ≤ m)
    (h_active : ∀ m ∈ amounts, 0 ≤ (d - I.activity.g * D) * m)
    (h_fields : ∀ m ∈ amounts,
      (assembledInputs I.drift (u m) (q m) (bank m)) code = I.activity.g * P + d * m ∧
      pool I.activity.σ (assembledInputs I.drift (u m) (q m) (bank m)) = P + D * m)
    (h_presence : ∀ m ∈ amounts, I.presence (mindTrace (bank m) code) =
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift (u m) (q m) (bank m)) code)
    (h_reads : ∀ m ∈ amounts, (∑ a, ∑ b, projection a b * mindValue (bank m) code b a) = γ)
    (h_other : ∀ m ∈ amounts, (∑ j ∈ Finset.univ.erase code,
      I.presence (mindTrace (bank m) j) * ∑ a, ∑ b, projection a b * mindValue (bank m) j b a) = baseline)
    (h_residual : ∀ m ∈ amounts, residual m = d0)
    (h_range : prospectRead (fun m ↦ Prospect.projectedForecast I projection (bank m) - baseline)
        weight high low + sign * d0 ∈
      (fun m ↦ Prospect.projectedForecast I projection (bank m) - baseline) '' amounts) :
    let F := fun m ↦ Prospect.projectedForecast I projection (bank m) - baseline
    let Q := prospectRead F weight high low
    let A := γ * (d - I.activity.g * D)
    let mstar := P * (Q + sign * d0) / (A - D * (Q + sign * d0))
    0 < A - D * (Q + sign * d0) ∧ mstar ∈ amounts ∧
      (∀ m ∈ amounts, completeComparator F residual sign m = Q ↔ m = mstar) ∧
      sign * mstar = sign * (P * (Q + sign * d0) / (A - D * (Q + sign * d0))) ∧
      (low ∈ amounts → high ∈ amounts → low ≤ high → d0 = 0 →
        weight ∈ Icc (0 : ℝ) 1 → mstar ∈ Icc low high ∧
          (low = 0 → mstar = P * weight * high / (P + D * high * (1 - weight)))) := by
  intro F Q A mstar
  have base := cash_constant_reference I projection u q bank code amounts P D d γ baseline sign d0
    weight high low residual hP hD hA h_nonneg h_active h_fields h_presence h_reads h_other
    h_residual h_range
  change 0 < A - D * (Q + sign * d0) ∧ mstar ∈ amounts ∧
    (∀ m ∈ amounts, completeComparator F residual sign m = Q ↔ m = mstar) ∧
    sign * mstar = sign * (P * (Q + sign * d0) / (A - D * (Q + sign * d0))) at base
  refine ⟨base.1, base.2.1, base.2.2.1, base.2.2.2, ?_⟩
  intro hlo hhi horder hd0 hw
  have hF (m : ℝ) (hm : m ∈ amounts) : F m = Prospect.branch A P D m :=
    Prospect.complete_field_branch I projection (u m) (q m) (bank m) code P D d γ baseline m
      (by nlinarith [mul_nonneg hD.le (h_nonneg m hm)]) (h_active m hm)
      (h_fields m hm) (h_presence m hm) (h_reads m hm) (h_other m hm)
  have hroot := (base.2.2.1 mstar base.2.1).mpr rfl
  have he : Prospect.branch A P D mstar = Q := by
    dsimp [completeComparator] at hroot
    rw [h_residual mstar base.2.1, hd0, mul_zero, sub_zero, hF mstar base.2.1] at hroot
    exact hroot
  have hmon {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) := rational_order hA hP hD hx hy
  have hlh : Prospect.branch A P D low ≤ Prospect.branch A P D high :=
    (hmon (h_nonneg low hlo) (h_nonneg high hhi)).2 horder
  have hQl : Prospect.branch A P D low ≤ Q := by
    dsimp [Q, prospectRead]
    rw [hF low hlo, hF high hhi]
    nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hlh)]
  have hQh : Q ≤ Prospect.branch A P D high := by
    dsimp [Q, prospectRead]
    rw [hF low hlo, hF high hhi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hlh)]
  refine ⟨⟨(hmon (h_nonneg low hlo) (h_nonneg mstar base.2.1)).1 (hQl.trans_eq he.symm),
    (hmon (h_nonneg mstar base.2.1) (h_nonneg high hhi)).1 (he.trans_le hQh)⟩, ?_⟩
  intro hz
  have hQ : Q = weight * Prospect.branch A P D high := by
    dsimp [Q, prospectRead]
    rw [hF low hlo, hF high hhi, hz]
    simp [Prospect.branch]
  change P * (Q + sign * d0) / (A - D * (Q + sign * d0)) = _
  rw [hd0, mul_zero, add_zero, hQ]
  exact (cash_zero_low hA hP hD (h_nonneg high hhi) hw).1

omit [Fintype T] [Fintype Λ] in
/-- FF1.1's complete comparator, including an amount-dependent contrast,
is what the actual independently calibrated local option reads compare. -/
theorem cash_local_comparator (I : EquationInstance N n T Λ J) (port : Fin 2 ↪o Fin N)
    (bank : ℝ → MindState (Fin N) n T Λ) (F dP dS : ℝ → ℝ)
    (Q sign offset χ : ℝ)
    (h_local : ∀ m i x, 0 ≤ x → physicalReadReal I.reads.output x (mindValue (bank m) (port i)) =
      x + offset + χ * (if i = 0 then sign * Q + dP m else sign * F m + dS m)) :
    ∀ m x, 0 ≤ x →
      physicalReadReal I.reads.output x (mindValue (bank m) (port 0)) -
        physicalReadReal I.reads.output x (mindValue (bank m) (port 1)) =
      χ * (sign * (Q - F m) + (dP m - dS m)) := by
  intro m x hx
  rw [h_local m 0 x hx, h_local m 1 x hx]
  norm_num
  ring

/-- FF1.3's monotone inverse and FF1.4's certified enclosure use the whole
amount-dependent comparator. The interval alternative needs no monotonicity
inside the enclosure and permits multiple roots. -/
theorem complete_inverse_interval (F residual : ℝ → ℝ) (sign Q : ℝ) (amounts : Set ℝ) :
    (StrictMonoOn (completeComparator F residual sign) amounts →
      Q ∈ completeComparator F residual sign '' amounts →
      ∃ root ∈ amounts, completeComparator F residual sign root = Q ∧
        ∀ m ∈ amounts,
          (completeComparator F residual sign m = Q ↔ m = root) ∧
          (root < m ↔ Q < completeComparator F residual sign m) ∧
          (m < root ↔ completeComparator F residual sign m < Q)) ∧
    (∀ e lo hi, 0 ≤ e →
      (∀ m ∈ amounts, m < lo → completeComparator F residual sign m < Q - e) →
      (∀ m ∈ amounts, hi < m → Q + e < completeComparator F residual sign m) →
      ∀ m ∈ amounts, |completeComparator F residual sign m - Q| ≤ e → m ∈ Icc lo hi) := by
  constructor
  · intro hmono hQ
    obtain ⟨root, hr, he⟩ := hQ
    refine ⟨root, hr, he, fun m hm ↦ ⟨?_, ?_, ?_⟩⟩
    · constructor
      · intro h
        exact hmono.injOn hm hr (h.trans he.symm)
      · rintro rfl; exact he
    · rw [← he]
      exact (hmono.lt_iff_lt hr hm).symm
    · rw [← he]
      exact (hmono.lt_iff_lt hm hr).symm
  · intro e lo hi _ hlo hhi m hm he
    have habs := abs_le.mp he
    constructor
    · by_contra hn
      have hh := hlo m hm (lt_of_not_ge hn)
      linarith
    · by_contra hn
      have hh := hhi m hm (lt_of_not_ge hn)
      linarith

end
end MindFormal.DescribedChoice
