import MindFormal.Example.PageBankArithmetic
import MindFormal.Run.RestartedBounds
set_option linter.style.header false

/-! PG1.14 on the bank's original own-noise state, with all coordinates retained. -/
namespace MindFormal.PageBank
noncomputable section
open Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0) (W : ConstructedWorld (PageFamily.mind (parameters s hs)) G) (ω : Ω)

local notation "run" => StateExperiment.supportHistory (experimentWorld P s hs G hG H W) ω

/-- The bank retains the shared family's constructed zero start. -/
theorem start_zero : (run).state 0 = 0 := by
  rw [physicalGlobal_state_zero]
  rfl

private theorem target_bound (i : Fin 3) (r : ℝ) :
    0 ≤ (run).target i r ∧ (run).target i r < 9 / 10 := by
  have h := (run).target_bounds i r
  change 0 ≤ (run).target i r ∧ (run).target i r < 1 - (1 / 10 : ℝ) at h
  exact ⟨h.1, by linarith [h.2]⟩

/-- The uniform activity ceiling on a block uses the actual target and the
original increment from its actual start; its length need not be fixed. -/
theorem block_activity {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hx : ∀ i, mindActivity ((run).state a) i ≤ 91 / 100)
    (hξ : ∀ r ∈ Icc a t, ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i)) -
        (run).driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000) (i : Fin 3) :
    mindActivity ((run).state t) i ≤ 912 / 1000 := by
  have hb := ((run).activity_from_bounds i ha hat (lo := 0) (hi := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r _ ↦ ⟨(target_bound P s hs G hG H W ω i r).1,
      (target_bound P s hs G hG H W ω i r).2.le⟩)
    (fun r hr ↦ hξ r hr i)).2
  have he : Real.exp (-(100 : ℝ) * (t - a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hp := Real.exp_pos (-(100 : ℝ) * (t - a))
  change _ ≤ (9 / 10 : ℝ) + (mindActivity ((run).state a) i - 9 / 10) *
    Real.exp (-(100 : ℝ) * (t - a)) + 2 * (1 / 1000) at hb
  nlinarith [hx i, mul_le_mul_of_nonneg_right (hx i) hp.le]

/-- At the next action release the activity has returned below .903. -/
theorem block_activity_terminal {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, mindActivity ((run).state a) i ≤ 91 / 100)
    (hξ : ∀ r ∈ Icc a (a + 1 / 5), ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i)) -
        (run).driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000) (i : Fin 3) :
    mindActivity ((run).state (a + 1 / 5)) i < 903 / 1000 := by
  have hb := ((run).activity_from_bounds i ha (by linarith : a ≤ a + 1 / 5)
    (lo := 0) (hi := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r _ ↦ ⟨(target_bound P s hs G hG H W ω i r).1,
      (target_bound P s hs G hG H W ω i r).2.le⟩)
    (fun r hr ↦ hξ r hr i)).2
  change _ ≤ (9 / 10 : ℝ) + (mindActivity ((run).state a) i - 9 / 10) *
    Real.exp (-(100 : ℝ) * ((a + 1 / 5) - a)) + 2 * (1 / 1000) at hb
  rw [show -(100 : ℝ) * ((a + 1 / 5) - a) = -20 by ring] at hb
  have he := mul_le_mul_of_nonneg_right (hx i) (Real.exp_pos (-20)).le
  linarith [activity_terminal_number]

/-- D4 keeps the block's traces at most one, including a trace equal to one
at entry. No trace noise or reset is introduced. -/
theorem block_trace {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hx : ∀ i, mindActivity ((run).state a) i ≤ 91 / 100)
    (hr : ∀ i, mindTrace ((run).state a) i () ≤ 1)
    (hξ : ∀ r ∈ Icc a t, ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i)) -
        (run).driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000) (i : Fin 3) :
    mindTrace ((run).state t) i () ≤ 1 := by
  apply (run).trace_le_from ha hat (X := 912 / 1000) (by norm_num)
    (fun j _ ↦ hr j)
  intro r hrr j
  exact block_activity P s hs G hG H W ω ha hrr.1 hx
    (fun u hu k ↦ hξ u ⟨hu.1, hu.2.trans hrr.2⟩ k) j

/-- From zero the header activity stays strictly below .902 wherever its
original activity innovations stay within .001. -/
theorem header_activity {t : ℝ} (ht : 0 ≤ t)
    (hξ : ∀ r ∈ Icc 0 t, ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000) (i : Fin 3) :
    mindActivity ((run).state t) i < 902 / 1000 := by
  have hb := ((run).activity_from_bounds i le_rfl ht (lo := 0) (hi := 9 / 10)
    (b := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r _ ↦ ⟨(target_bound P s hs G hG H W ω i r).1,
      (target_bound P s hs G hG H W ω i r).2.le⟩)
    (fun r hr ↦ by simpa [(run).driver_zero] using hξ r hr i)).2
  rw [start_zero P s hs G hG H W ω] at hb
  have hν : (run).data.activity.ν = 100 := rfl
  simp only [referenceActivity, hν, mindActivity, Pi.zero_apply] at hb
  change (run).state t (.inr (.inl i)) < 902 / 1000
  linarith [Real.exp_pos (-(100 : ℝ) * (t - 0))]

/-- Both actual native score errors are globally below .002, irrespective
of all six signed values and their positive noise. -/
theorem native_score_error (t : ℝ) (i : Fin 3) :
    |(run).reads.attention (physicalReadState i ((run).realPath t)) -
      mindActivity ((run).state t) i| < 1 / 500 ∧
    |(run).reads.output (physicalReadState i ((run).realPath t)) -
      mindActivity ((run).state t) i| < 1 / 500 := by
  have h := PageFamily.score_error (by norm_num : (0 : ℝ) < 1 / 1000)
    (mindActivity ((run).state t) i, mindValue ((run).state t) i)
  constructor <;> convert h using 1 <;> first | rfl | norm_num

/-- The header's zero-start traces remain strictly below one. -/
theorem header_trace {t : ℝ} (ht : 0 ≤ t)
    (hξ : ∀ r ∈ Icc 0 t, ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000) (i : Fin 3) :
    mindTrace ((run).state t) i () < 1 := by
  have hh := (run).trace_le ht (X := 902 / 1000) (Xr := 902 / 1000) le_rfl
    (by intro j l; rw [start_zero P s hs G hG H W ω]; norm_num [mindTrace])
    (fun r hr j ↦ (header_activity P s hs G hG H W ω hr.1
      (fun u hu k ↦ hξ u ⟨hu.1, hu.2.trans hr.2⟩ k) j).le) i ()
  linarith

/-- On a block with the prescribed input maximum, all nine original relation
rows obey PG1.14c for every R≥5. Activity is bounded above by the proved comparison;
the full nonconstant gain and both writers remain in the coefficient bound. -/
theorem block_relations {a t R : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t - a ≤ 1 / 5) (hR : 5 ≤ R)
    (hx : ∀ i, mindActivity ((run).state a) i ≤ 91 / 100)
    (hW : ∀ i j, |mindRelation ((run).state a) i j| ≤ R)
    (hu : ∀ r ∈ Ioc a t, ∀ i, (run).input r i ≤ 10 * (100 * (1 + R)))
    (hξx : ∀ r ∈ Icc a t, ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i)) -
        (run).driver a.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc a t, ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j)) -
        (run).driver a.toNNReal (.inl (i, j))| ≤ 1 / 1000) (i j : Fin 3) :
    |mindRelation ((run).state t) i j| < (103 / 100) * R := by
  let F : ℝ := (100 * (1 + R)) / 1000 + 99003 / 10000000
  have hF : 0 ≤ F := by dsimp [F]; linarith
  have hc : (0 : ℝ) < 51 / 5000 := by norm_num
  have hh := (run).nonfloor_linear_from
    (fun ij : Fin 3 × Fin 3 ↦ Sum.inl ij) (fun _ ↦ rfl) ha hat
    (W := R) (b := 1 / 1000) (c := 51 / 5000) (F := F)
    (by linarith) (by norm_num) hF hc (fun ij ↦ hW ij.1 ij.2)
    (fun r hr ij ↦ hξW r hr ij.1 ij.2) (by
      intro r hr ij
      have hb := relation_drift_bound hs ((run).state r) ((run).input r) ((run).pulse r)
        ((run).realPath r).property
        (fun k ↦ (block_activity P s hs G hG H W ω ha hr.1.le hx
          (fun u huu l ↦ hξx u ⟨huu.1, huu.2.trans hr.2⟩ l) k).trans (by norm_num))
        (fun k l ↦ norm_le_pi_norm
          (fun kl : Fin 3 × Fin 3 ↦ (run).state r (.inl kl)) (k, l))
        (fun k ↦ ⟨(run).input_nonneg r k, hu r hr k⟩)
        ((run).pulse_mem r) ij.1 ij.2
      convert hb using 1 <;> first | rfl | (simp only [F]; ring)) (i, j)
  have he : Real.exp ((51 / 5000) * (t - a)) ≤ Real.exp (51 / 25000) :=
    Real.exp_le_exp.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ R + 1 / 1000 + F / (51 / 5000) by positivity)
  have hcap : (R + 1 / 1000) * Real.exp ((51 / 5000) * (t - a)) +
      F * (Real.exp ((51 / 5000) * (t - a)) - 1) / (51 / 5000) ≤ relationEnvelope R := by
    dsimp [relationEnvelope, F] at hm ⊢
    nlinarith only [hm]
  exact hh.trans_lt (hcap.trans_lt (relationEnvelope_lt hR))

/-- From zero, while the original received input is at most 600 and the
twelve innovations are within .001, every relation stays below .007 through .01. -/
theorem header_relations {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ 1 / 100)
    (hu : ∀ r ∈ Ioc 0 t, ∀ i, (run).input r i ≤ 600)
    (hξx : ∀ r ∈ Icc 0 t, ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ r ∈ Icc 0 t, ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j))| ≤ 1 / 1000) (i j : Fin 3) :
    |mindRelation ((run).state t) i j| < 7 / 1000 := by
  let F : ℝ := 600 / 10000 + 99003 / 10000000
  have hh := (run).nonfloor_linear_from
    (fun ij : Fin 3 × Fin 3 ↦ Sum.inl ij) (fun _ ↦ rfl) le_rfl ht
    (W := 0) (b := 1 / 1000) (c := 51 / 5000) (F := F)
    le_rfl (by norm_num) (by norm_num [F]) (by norm_num)
    (by intro ij; rw [start_zero P s hs G hG H W ω]; simp)
    (fun r hr ij ↦ by simpa [(run).driver_zero] using hξW r hr ij.1 ij.2) (by
      intro r hr ij
      have hb := relation_drift_bound hs ((run).state r) ((run).input r) ((run).pulse r)
        ((run).realPath r).property
        (fun k ↦ (header_activity P s hs G hG H W ω hr.1.le
          (fun u huu l ↦ hξx u ⟨huu.1, huu.2.trans hr.2⟩ l) k).le.trans (by norm_num))
        (fun k l ↦ norm_le_pi_norm
          (fun kl : Fin 3 × Fin 3 ↦ (run).state r (.inl kl)) (k, l))
        (fun k ↦ ⟨(run).input_nonneg r k, hu r hr k⟩)
        ((run).pulse_mem r) ij.1 ij.2
      convert hb using 1 <;> first | rfl | (simp only [F]; ring)) (i, j)
  have he : Real.exp ((51 / 5000) * (t - 0)) ≤ Real.exp (51 / 500000) :=
    Real.exp_le_exp.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 1 / 1000 + F / (51 / 5000) by norm_num [F])
  have hcap : (0 + 1 / 1000) * Real.exp ((51 / 5000) * (t - 0)) +
      F * (Real.exp ((51 / 5000) * (t - 0)) - 1) / (51 / 5000) ≤
        (1 / 1000) * Real.exp (51 / 500000) +
          F * (Real.exp (51 / 500000) - 1) / (51 / 5000) := by
    nlinarith only [hm]
  exact hh.trans_lt (hcap.trans_lt header_relation_number)

end
end MindFormal.PageBank
