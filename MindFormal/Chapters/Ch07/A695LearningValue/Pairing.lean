import MindFormal.Chapters.Ch07

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]
  {I : EquationInstance N n T Λ J} {c0 i0 : Fin N} {P : PairingSchedule}

private theorem zero_volterra {t : ℝ} (ht : 0 ≤ t) (f k : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 t)) (hk : IntervalIntegrable k volume 0 t)
    (h0 : f 0 = 0) (he : ∀ s ∈ Icc 0 t, f s = f 0 + ∫ u in (0 : ℝ)..s, -(k u * f u)) :
    f t = 0 := by
  have h := segment_linear ht f k (fun _ ↦ 0) hf hk intervalIntegrable_const (by
    simpa only [zero_sub] using he)
  simpa only [h0, mul_zero, intervalIntegral.integral_zero, add_zero] using h

/-- In RC7's prescribed comparison, the two trained columns of each trained row
coincide at every nonnegative time, including the interiors of pairings and gaps. -/
theorem pairing_columns (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ}
    (gain_held : ∀ z, I.gain z = M) (drive_held : ∀ u q v, I.drive u q v = u + q)
    (presence : ∀ r, I.presence r = r l0) {a : Fin N} (ha : a = c0 ∨ a = i0)
    {t : ℝ} (ht : 0 ≤ t) :
    mindRelation (C.path t) a c0 = mindRelation (C.path t) a i0 := by
  have h0 (b : Fin N) : mindRelation (C.path 0) a b = 0 := by
    apply C.link_start
    rcases ha with rfl | rfl <;> simp
  have h := zero_volterra ht
    (fun s ↦ mindRelation (C.path s) a c0 - mindRelation (C.path s) a i0)
    (fun s ↦ M * I.β * P.level s)
    (((C.relation_continuous a c0).sub (C.relation_continuous a i0)).mono
      (fun s hs ↦ hs.1))
    ((P.level_intervalIntegrable 0 t).const_mul (M * I.β))
    (by simp only [h0, sub_self]) (by
      intro s hs
      have h1 := C.relation s hs.1 a c0
      have h2 := C.relation s hs.1 a i0
      have hint := intervalIntegral.integral_sub
        (C.relation_integrable s hs.1 a c0) (C.relation_integrable s hs.1 a i0)
      have hd : (∫ u in (0 : ℝ)..s,
          assembledDrift I.drift (C.input u) (C.mode u) (C.path u) (.inl (a, c0))) -
          (∫ u in (0 : ℝ)..s,
          assembledDrift I.drift (C.input u) (C.mode u) (C.path u) (.inl (a, i0))) =
          ∫ u in (0 : ℝ)..s, -(M * I.β * P.level u *
            (mindRelation (C.path u) a c0 - mindRelation (C.path u) a i0)) := by
        rw [← hint]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hs.1] at hu
        rw [C.relation_drift gain_held drive_held presence,
          C.relation_drift gain_held drive_held presence,
          C.trained_trace_eq l0 hu.1, pairActivity_trained P ha]
        ring
      linear_combination h1 - h2 + hd)
  exact sub_eq_zero.mp h

/-- Both II writers preserve equality of all four trained links throughout the
comparison. No equality of their interior values is supplied as a premise. -/
theorem pairing_four_equal (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ}
    (hci : c0 ≠ i0) (gain_held : ∀ z, I.gain z = M)
    (drive_held : ∀ u q v, I.drive u q v = u + q)
    (presence : ∀ r, I.presence r = r l0) {t : ℝ} (ht : 0 ≤ t) :
    ∀ a b, (a = c0 ∨ a = i0) → (b = c0 ∨ b = i0) →
      mindRelation (C.path t) a b = mindRelation (C.path t) c0 c0 := by
  have cols : ∀ {a : Fin N}, (a = c0 ∨ a = i0) → ∀ {s : ℝ}, 0 ≤ s →
      mindRelation (C.path s) a c0 = mindRelation (C.path s) a i0 :=
    by
      intro a ha s hs
      exact pairing_columns C gain_held drive_held presence ha hs
  have hzero (a : Fin N) (ha : a = c0 ∨ a = i0) :
      mindRelation (C.path 0) a c0 = 0 := by
    apply C.link_start
    rcases ha with rfl | rfl <;> simp
  have hk : IntervalIntegrable
      (fun s ↦ M * ((2 * (1 - I.β)) * mindTrace (C.path s) c0 l0 + I.β) * P.level s)
      volume 0 t := by
    apply (P.level_intervalIntegrable 0 t).continuousOn_mul
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul
      ((continuousOn_const.mul ((C.trace_continuous c0 l0).mono fun s hs ↦ hs.1)).add
        continuousOn_const)
  have hrow := zero_volterra ht
    (fun s ↦ mindRelation (C.path s) c0 c0 - mindRelation (C.path s) i0 c0)
    (fun s ↦ M * (2 * (1 - I.β) * mindTrace (C.path s) c0 l0 + I.β) * P.level s)
    (((C.relation_continuous c0 c0).sub (C.relation_continuous i0 c0)).mono
      fun s hs ↦ hs.1) hk
    (by simp only [hzero c0 (Or.inl rfl), hzero i0 (Or.inr rfl), sub_self]) (by
      intro s hs
      have h1 := C.relation s hs.1 c0 c0
      have h2 := C.relation s hs.1 i0 c0
      have hint := intervalIntegral.integral_sub
        (C.relation_integrable s hs.1 c0 c0) (C.relation_integrable s hs.1 i0 c0)
      have hd : (∫ u in (0 : ℝ)..s,
          assembledDrift I.drift (C.input u) (C.mode u) (C.path u) (.inl (c0, c0))) -
          (∫ u in (0 : ℝ)..s,
          assembledDrift I.drift (C.input u) (C.mode u) (C.path u) (.inl (i0, c0))) =
          ∫ u in (0 : ℝ)..s, -(M * (2 * (1 - I.β) * mindTrace (C.path u) c0 l0 + I.β) *
            P.level u * (mindRelation (C.path u) c0 c0 - mindRelation (C.path u) i0 c0)) := by
        rw [← hint]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hs.1] at hu
        rw [C.relation_drift gain_held drive_held presence,
          C.relation_drift gain_held drive_held presence, sum_pairActivity hci,
          sum_pairActivity hci, ← cols (Or.inl rfl) hu.1, ← cols (Or.inr rfl) hu.1]
        by_cases hp : P.Paired u
        · simp only [pairInput, pairActivity, PairingSchedule.level, hp, hci,
            hci.symm, true_or, or_true, and_true, ite_true]
          ring
        · simp [pairInput, pairActivity, PairingSchedule.level, hp]
      linear_combination h1 - h2 + hd)
  have hr := sub_eq_zero.mp hrow
  intro a b ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact (cols (Or.inl rfl) ht).symm
  · exact hr.symm
  · exact (cols (Or.inr rfl) ht).symm.trans hr.symm


/-- P: RC7.1–RC7.2, the held steady-pattern comparison. H: precisely the
admitted instance, prescribed activities/calendar, constant gain, drive u+q,
linear presence and blank trained links specified there. C: the carried D4
trace recurrence, both-writer affine pair maps and their convergent series,
the final composed link, and equality of all four links at EVERY time.
This is a deterministic prescribed comparison, not a native mean claim. -/
@[clause "12.27" 1]
theorem result_12_27_1_L698 [Fintype T] [Fintype J] (A : InstanceAdmission I)
    (hci : c0 ≠ i0) (C : PairingComparison I c0 i0 P) {M : ℝ} {l0 : Λ}
    (gain_held : ∀ z, I.gain z = M)
    (value_held : ∀ u q v, I.drive u q v = u + q)
    (hc : ∀ r, I.presence r = r l0) :
    (
    let lam := I.rate l0
    let γp := Real.exp (-lam * P.L)
    let γg := Real.exp (-lam * P.gap)
    let Gp := 2 * M * (1 - I.β) * P.x
    let Gb := M * I.β * P.x
    let Gin := M * ((1 - I.β) * P.e + I.β * P.x)
    let G := fun h ↦ pairG lam Gp Gb P.x P.L (pairRin P.x γp γg h)
    let Jv := fun h ↦ pairJ lam Gp Gb Gin P.x P.L (pairRin P.x γp γg h)
    (∀ k, k < P.count →
      (∀ b, (b = c0 ∨ b = i0) → mindTrace (C.path (P.start k)) b l0 = pairRin P.x γp γg k ∧
        mindTrace (C.path (P.start k + P.L)) b l0 = pairRend P.x γp γg k) ∧
      (∀ a b, (a = c0 ∨ a = i0) → (b = c0 ∨ b = i0) →
        mindRelation (C.path (P.start k)) a b = pairCompose G Jv k ∧
        mindRelation (C.path (P.start k + P.L)) a b = pairCompose G Jv (k + 1))) ∧
    (∀ a b, (a = c0 ∨ a = i0) → (b = c0 ∨ b = i0) →
      mindRelation (C.path P.prep) a b = pairCompose G Jv P.count) ∧
    (∀ m, pairCompose G Jv (m + 1) = G m * pairCompose G Jv m + Jv m) ∧
    (∀ k, HasSum (fun h : ℕ ↦ Real.exp (Gp * (pairRin P.x γp γg k - P.x) / lam) *
      ((-(Gp * (pairRin P.x γp γg k - P.x) / lam)) ^ h / h.factorial) *
        expQuotient (Gp * P.x + Gb - h * lam) P.L)
      (pairPhi lam Gp Gb P.x P.L (pairRin P.x γp γg k)))) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ a b, (a = c0 ∨ a = i0) → (b = c0 ∨ b = i0) →
      mindRelation (C.path t) a b = mindRelation (C.path t) c0 c0) := by
  exact ⟨result_12_27_clause_1 A hci C gain_held value_held hc,
    fun _ ht ↦ pairing_four_equal C hci gain_held value_held hc ht⟩

end
end MindFormal.A695LearningValue
