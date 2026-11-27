import MindFormal.Example.A617PaperConsumers.BankCommands

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal

def quietK : ℝ := 1 / 10 ^ 45
def quietX : ℝ := 1 / 10 ^ 42

theorem row_prediction_bound (z : MindState (Fin 32) 2 (Fin 2) Unit)
    (hz : PhysicalMindState z) {K : ℝ} (hK : 0 ≤ K)
    (hx : ∀ j, mindActivity z j ≤ 1) (i : Fin 32)
    (hw : ∀ j, |mindRelation z i j| ≤ K) :
    |∑ j, mindRelation z i j * mindActivity z j| ≤ 32 * K := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin 32, K := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (hz.1 j)]
      exact (mul_le_mul (hw j) (hx j) (hz.1 j) hK).trans_eq (mul_one K)
    _ = _ := by simp

theorem quiet_drift_bound (noise : ℝ)
    (z : MindState (Fin 32) 2 (Fin 2) Unit) (u q : Fin 32 → ℝ)
    (hz : PhysicalMindState z) (hx : ∀ j, mindActivity z j ≤ 1)
    (hr : ∀ j, mindTrace z j () ≤ 1) (i : Fin 32)
    (hwi : ∀ j, |mindRelation z i j| ≤ quietK)
    (hui : 0 ≤ u i ∧ u i ≤ ε) (hxi : mindActivity z i ≤ quietX)
    (hq : q i ∈ ({0, 1} : Set ℝ)) (j : Fin 32) :
    |assembledDrift (canonicalPresenceData (mind noise).drift) u q z (.inl (i, j))| ≤
      2 * m * ((1 / 2) * (3 * ε + 32 * quietK) + (1 / 2) * quietX * (1 + quietK)) := by
  let d := canonicalPresenceData (mind noise).drift
  have hp := row_prediction_bound z hz (by norm_num [quietK]) hx i hwi
  have hd := drive_bounds ε_pos.le hui.1 hq (mindValue z i)
  have hdabs : |drive ε (u i) (q i) (mindValue z i)| ≤ 3 * ε :=
    abs_le.mpr ⟨by linarith only [hd.1, hui.1, ε_pos], by linarith only [hd.2, hui.2]⟩
  have hc : |mindTrace z j ()| ≤ 1 := by
    rw [abs_of_nonneg (hz.2 j ())]; exact hr j
  have hfirst : |(1 / 2 : ℝ) * mindTrace z j () *
      (drive ε (u i) (q i) (mindValue z i) - ∑ k, mindRelation z i k * mindActivity z k)| ≤
        (1 / 2 : ℝ) * (3 * ε + 32 * quietK) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 / 2))
      ((abs_sub _ _).trans (add_le_add hdabs hp)) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ (1 / 2) * 1)).trans_eq (by ring)
  have hsecond : |(1 / 2 : ℝ) * mindActivity z i * (mindTrace z j () - mindRelation z i j)| ≤
      (1 / 2 : ℝ) * quietX * (1 + quietK) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (hz.1 i)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hxi (by norm_num : (0 : ℝ) ≤ 1 / 2))
      ((abs_sub _ _).trans (add_le_add hc (hwi j))) (abs_nonneg _)
      (by norm_num [quietX])
  have hgain := gain_bounds m_pos ε_pos.le (fun a b ↦ |assembledResidual d u z a b|)
  have hm : |gain m ε (fun a b ↦ |assembledResidual d u z a b|)| ≤ 2 * m := by
    rw [abs_of_pos (m_pos.trans_le hgain.1)]
    exact hgain.2.trans (by norm_num [m, ε])
  have hβ : d.β = (1 / 2 : ℝ) := by
    norm_num [d, canonicalPresenceData, mind, base, RationalMind.toInstance, EquationInstance.drift]
  have hC : d.presence = fun r ↦ r () := by
    funext r
    simp [d, canonicalPresenceData, mind, base, RationalMind.toInstance, EquationInstance.drift]
  change |assembledDrift d u q z (.inl (i, j))| ≤ _
  simp only [assembledDrift, Sum.elim_inl, hβ, hC]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  change |((1 / 2) * mindTrace z j () *
    (drive ε (u i) (q i) (mindValue z i) - ∑ k, mindRelation z i k * mindActivity z k) +
    (1 / 2) * mindActivity z i * (mindTrace z j () - mindRelation z i j)) *
    gain m ε (fun a b ↦ |assembledResidual d u z a b|)| ≤ _
  rw [abs_mul]
  exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hm
    (abs_nonneg _) (by norm_num [quietX, quietK, ε])).trans_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld noise hs B hB H W) ω

theorem quiet_activity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 25) (i : Fin 32)
    (hu : ∀ r ∈ Icc (0 : ℝ) t, (G).input r i ≤ ε)
    (hx : ∀ r ∈ Icc (0 : ℝ) t, ∀ j, mindActivity ((G).state r) j ≤ 1)
    (hrow : ∀ r ∈ Icc (0 : ℝ) t, ∀ j, |mindRelation ((G).state r) i j| ≤ quietK)
    (hξ : ∀ r ∈ Icc (0 : ℝ) t, ∀ j,
      |(G).driver r.toNNReal (.inr (.inl j))| ≤ noiseBudget) :
    mindActivity ((G).state t) i ≤ quietX := by
  have htarget r (hr : r ∈ Ioc (0 : ℝ) t) : (G).target i r ≤ 3 * ε + 32 * quietK := by
    rw [target_as_normalized noise hs B hB H W ω]
    apply (normalizedTarget_le_self _ (fun j ↦ (G).data.transform.nonneg _) i).trans
    change (G).J r i ≤ _
    rw [raw_formula noise hs B hB H W ω]
    apply max_le
    · have hp := (abs_le.mp (row_prediction_bound ((G).state r)
        ((G).realPath r).property (by norm_num [quietK]) (hx r ⟨hr.1.le, hr.2⟩) i
        (hrow r ⟨hr.1.le, hr.2⟩))).2
      have hd := (drive_bounds ε_pos.le ((G).input_nonneg r i)
        ((G).pulse_mem r i) (mindValue ((G).state r) i)).2
      linarith only [hp, hd, hu r ⟨hr.1.le, hr.2⟩]
    · norm_num [ε, quietK]
  have hb := ((G).activity_from_bounds i le_rfl ht.1 (lo := 0)
    (hi := 3 * ε + 32 * quietK) (b := noiseBudget)
    le_rfl (by norm_num [ε, quietK]) (by norm_num [ε, quietK])
    (by norm_num [noiseBudget])
    (fun r hr ↦ ⟨((G).target_bounds i r).1, htarget r hr⟩)
    (fun r hr ↦ by simpa only [(G).driver_zero, Real.toNNReal_zero,
      Pi.zero_apply, sub_zero] using hξ r hr i)).2
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  rw [hstart] at hb
  simp only [referenceActivity, mindActivity, Pi.zero_apply, zero_sub] at hb
  change mindActivity ((G).state t) i ≤
    3 * ε + 32 * quietK + (-(3 * ε + 32 * quietK)) * Real.exp (-(G).data.activity.ν * (t - 0)) +
      2 * noiseBudget at hb
  rw [neg_mul] at hb
  have hprod : 0 ≤ (3 * ε + 32 * quietK) * Real.exp (-(G).data.activity.ν * (t - 0)) :=
    mul_nonneg (by norm_num [ε, quietK]) (Real.exp_pos _).le
  have hn : 3 * ε + 32 * quietK + 2 * noiseBudget < quietX := by norm_num [ε, quietK, noiseBudget,
      quietX]
  exact (show mindActivity ((G).state t) i ≤ 3 * ε + 32 * quietK + 2 * noiseBudget by
    linarith only [hb, hprod]).trans hn.le

/-- An unpresented new filler stays below awareness by a closed row bound.
Every predictor, self-link and both relation writers remain in the dynamics. -/
theorem quiet_row {T : ℝ≥0} (hT : T ≤ 25) (i : Fin 32)
    (hu : ∀ r ∈ Icc (0 : ℝ) T, (G).input r i ≤ ε)
    (hx : ∀ r ∈ Icc (0 : ℝ) T, ∀ j, mindActivity ((G).state r) j ≤ 1)
    (hr : ∀ r ∈ Icc (0 : ℝ) T, ∀ j, mindTrace ((G).state r) j () ≤ 1)
    (hξ : ∀ r ∈ Icc (0 : ℝ) T, ∀ j,
      |(G).driver r.toNNReal (.inr (.inl j))| ≤ noiseBudget)
    (hw : ∀ r ∈ Icc (0 : ℝ) T, ∀ j,
      |(G).driver r.toNNReal (.inl (i, j))| ≤ noiseBudget) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (∀ j, |mindRelation ((G).state t) i j| < quietK) ∧
      mindActivity ((G).state t) i ≤ quietX := by
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  let F : ℝ := 2 * m * ((1 / 2) * (3 * ε + 32 * quietK) + (1 / 2) * quietX * (1 + quietK))
  have hF : 0 ≤ F := by norm_num [F, m, ε, quietK, quietX]
  have hstrict : ∀ t ≤ T,
      (∀ r : ℝ≥0, r ≤ t → ∀ j, |mindRelation ((G).state r) i j| ≤ quietK) →
      ∀ s : ℝ≥0, s ≤ t → ∀ j, |mindRelation ((G).state s) i j| < quietK := by
    intro t ht hcap s hs' j
    have hsT := hs'.trans ht
    have hs25 : (s : ℝ) ≤ 25 := by exact_mod_cast hsT.trans hT
    have hsub {r : ℝ} (hrs : r ∈ Icc (0 : ℝ) s) : r ∈ Icc (0 : ℝ) T :=
      ⟨hrs.1, hrs.2.trans (show (s : ℝ) ≤ T by exact_mod_cast hsT)⟩
    have hrow r (hrs : r ∈ Icc (0 : ℝ) s) k :
        |mindRelation ((G).state r) i k| ≤ quietK := by
      have hh := hcap r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hrs.2).trans hs') k
      simpa only [Real.coe_toNNReal r hrs.1] using hh
    have hxsmall r (hrs : r ∈ Icc (0 : ℝ) s) : mindActivity ((G).state r) i ≤ quietX :=
      quiet_activity noise hs B hB H W ω ⟨hrs.1, hrs.2.trans hs25⟩ i
        (fun u hu' ↦ hu u (hsub ⟨hu'.1, hu'.2.trans hrs.2⟩))
        (fun u hu' ↦ hx u (hsub ⟨hu'.1, hu'.2.trans hrs.2⟩))
        (fun u hu' ↦ hrow u ⟨hu'.1, hu'.2.trans hrs.2⟩)
        (fun u hu' ↦ hξ u (hsub ⟨hu'.1, hu'.2.trans hrs.2⟩))
    have hb := (G).nonfloor_linear_from (fun k : Fin 32 ↦ Sum.inl (i, k))
      (fun _ ↦ rfl) (a := 0) (t := s) (W := 0) (b := noiseBudget) (F := F) (c := m)
      le_rfl s.coe_nonneg le_rfl (by norm_num [noiseBudget]) hF m_pos
      (fun _ ↦ by rw [hstart]; simp)
      (fun r hrs k ↦ by simpa only [(G).driver_zero, Real.toNNReal_zero,
        Pi.zero_apply, sub_zero] using hw r (hsub hrs) k) (by
        intro r hrs k
        have hh := quiet_drift_bound noise ((G).state r) ((G).input r) ((G).pulse r)
          ((G).realPath r).property (hx r (hsub ⟨hrs.1.le, hrs.2⟩))
          (hr r (hsub ⟨hrs.1.le, hrs.2⟩)) i (hrow r ⟨hrs.1.le, hrs.2⟩)
          ⟨(G).input_nonneg r i, hu r (hsub ⟨hrs.1.le, hrs.2⟩)⟩
          (hxsmall r ⟨hrs.1.le, hrs.2⟩) ((G).pulse_mem r i) k
        exact hh.trans (le_add_of_nonneg_right (mul_nonneg m_pos.le (norm_nonneg _)))) j
    have he : Real.exp (m * ((s : ℝ) - 0)) ≤ 1 / (1 - 25 * m) := by
      have he' : Real.exp (m * ((s : ℝ) - 0)) ≤ Real.exp (25 * m) :=
        Real.exp_le_exp.mpr (by
          simpa only [sub_zero, mul_comm] using mul_le_mul_of_nonneg_left hs25 m_pos.le)
      exact he'.trans (Real.exp_bound_div_one_sub_of_interval
        (by norm_num [m]) (by norm_num [m]))
    have hcoef : (0 : ℝ) ≤ noiseBudget + F / m :=
      add_nonneg (by norm_num [noiseBudget]) (div_nonneg hF m_pos.le)
    have hh := mul_le_mul_of_nonneg_left he hcoef
    have hn : (noiseBudget + F / m) * (1 / (1 - 25 * m)) - F / m < quietK := by
      norm_num [F, noiseBudget, m, ε, quietK, quietX]
    change |mindRelation ((G).state s) i j| ≤ _ at hb
    simp only [zero_add] at hb
    rw [show noiseBudget * Real.exp (m * ((s : ℝ) - 0)) +
      F * (Real.exp (m * ((s : ℝ) - 0)) - 1) / m =
      (noiseBudget + F / m) * Real.exp (m * ((s : ℝ) - 0)) - F / m by ring] at hb
    exact hb.trans_lt (by linarith only [hh, hn])
  have hcap := continuous_prefix_barrier
    (fun r j ↦ |mindRelation ((G).state r) i j|) (fun _ ↦ quietK)
    (fun j ↦ by
      change Continuous fun r : ℝ≥0 ↦ |(G).state r (.inl (i, j))|
      fun_prop)
    (fun j ↦ by
      simp only [NNReal.coe_zero, hstart, mindRelation, Pi.zero_apply, abs_zero]
      norm_num [quietK]) hstrict
  have hrow t (ht : t ∈ Icc (0 : ℝ) T) j : |mindRelation ((G).state t) i j| < quietK := by
    have hh := hcap t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) j
    simpa only [Real.coe_toNNReal t ht.1] using hh
  intro t ht
  exact ⟨hrow t ht, quiet_activity noise hs B hB H W ω
    ⟨ht.1, ht.2.trans (by exact_mod_cast hT)⟩ i
    (fun r hrs ↦ hu r ⟨hrs.1, hrs.2.trans ht.2⟩)
    (fun r hrs ↦ hx r ⟨hrs.1, hrs.2.trans ht.2⟩)
    (fun r hrs j ↦ (hrow r ⟨hrs.1, hrs.2.trans ht.2⟩ j).le)
    (fun r hrs ↦ hξ r ⟨hrs.1, hrs.2.trans ht.2⟩)⟩

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
