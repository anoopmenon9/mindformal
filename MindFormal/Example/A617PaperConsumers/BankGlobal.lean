import MindFormal.Example.A617PaperConsumers.BankMatrixEnclosure
import MindFormal.Run.RestartedBounds
import MindFormal.Run.A595Carried.Blank
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal

theorem relation_drift_bound (s : ℝ)
    (z : MindState (Fin 32) 2 (Fin 2) Unit) (u q : Fin 32 → ℝ) {U W : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
    (hr : ∀ i, mindTrace z i () ≤ 1) (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ U) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i j : Fin 32) :
    |assembledDrift (canonicalPresenceData (mind s).drift) u q z (.inl (i, j))| ≤
      (2 * m) * ((1 / 2) * (U + 2 * ε + 32 * W) + (1 / 2) * (1 + W)) := by
  have hm0 := m_pos.le
  have he0 := ε_pos.le
  let d := canonicalPresenceData (mind s).drift
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW i j)
  have hU0 : 0 ≤ U := (hu i).1.trans (hu i).2
  have hβ : d.β = (1 / 2 : ℝ) := by
    norm_num [d, mind, base, RationalMind.toInstance, EquationInstance.drift, canonicalPresenceData]
  have hC : |d.presence (mindTrace z j)| ≤ 1 := by
    simpa [d, mind, base, RationalMind.toInstance, EquationInstance.drift, canonicalPresenceData]
      using (abs_le.mpr ⟨by linarith [hz.2 j ()], hr j⟩ : |mindTrace z j ()| ≤ 1)
  have hp := prediction_bound z (fun j ↦ by rw [abs_of_nonneg (hz.1 j)]; exact hx j) hW i
  have hd := drive_bounds ε_pos.le (hu i).1 (hq i) (mindValue z i)
  have he : |d.drive (u i) (q i) (mindValue z i)| ≤ U + 2 * ε := by
    change |drive ε (u i) (q i) (mindValue z i)| ≤ _
    exact abs_le.mpr ⟨by linarith [hd.1, (hu i).1], by linarith [hd.2, (hu i).2]⟩
  have hgain := gain_bounds m_pos ε_pos.le
    (fun a b ↦ |assembledResidual d u z a b|)
  have hM : |d.gain (fun a b ↦ |assembledResidual d u z a b|)| ≤ (2 * m) := by
    change |gain m ε _| ≤ _
    rw [abs_of_pos (m_pos.trans_le hgain.1)]
    exact hgain.2.trans (by norm_num [m, ε])
  have hfirst : |(1 - d.β) * d.presence (mindTrace z j) *
      (d.drive (u i) (q i) (mindValue z i) - ∑ l, mindRelation z i l * mindActivity z l)| ≤
      (1 / 2 : ℝ) * (U + 2 * ε + 32 * W) := by
    rw [hβ]
    rw [abs_mul, abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2))
      ((abs_sub _ _).trans (add_le_add he hp)) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ (1 - 1 / 2) * 1)
    convert hh using 1 <;> ring
  have hsecond : |d.β * mindActivity z i * (d.presence (mindTrace z j) - mindRelation z i j)| ≤
      (1 / 2 : ℝ) * (1 + W) := by
    rw [hβ]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (hz.1 i)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left (hx i) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      ((abs_sub _ _).trans (add_le_add hC (hW i j))) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ (1 / 2) * 1)
    simpa only [mul_one] using hh
  change |(_ + _) * d.gain _| ≤ _
  rw [abs_mul]
  have hh := mul_le_mul ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hM
    (abs_nonneg _) (by positivity)
  exact hh.trans_eq (by ring)


variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hnoise_pos : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld noise hnoise_pos B hB H W) ω

theorem global_caps
    (hu : ∀ t ∈ Icc (0 : ℝ) 25, ∀ i, (G).input t i ≤ 1 + ε)
    (hx : ∀ t ∈ Icc (0 : ℝ) 25, ∀ i,
      |(G).driver t.toNNReal (.inr (.inl i))| ≤ noiseBudget)
    (hw : ∀ t ∈ Icc (0 : ℝ) 25, ∀ i j,
      |(G).driver t.toNNReal (.inl (i, j))| ≤ noiseBudget) :
    ∀ t ∈ Icc (0 : ℝ) 25,
      (∀ i, mindActivity ((G).state t) i ≤ 1) ∧
      (∀ i, mindTrace ((G).state t) i () ≤ 1) ∧
      (∀ i j, |mindRelation ((G).state t) i j| < relationCap) := by
  have hcaps := role_activity_trace_caps noise hnoise_pos B hB H W ω
    (t := 25) (b := noiseBudget) (X := 1)
    (by norm_num [noiseBudget]) (by norm_num [g, noiseBudget]) hx
  have hd : (G).data = canonicalPresenceData (mind noise).drift := rfl
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  intro t ht
  refine ⟨fun i ↦ (hcaps t ht i).1.2, fun i ↦ (hcaps t ht i).2.2, ?_⟩
  intro i j
  let F : ℝ := 2 * m * (1 + 2 * ε)
  let c : ℝ := 33 * m
  have hF : 0 ≤ F := by dsimp [F]; have := m_pos; have := ε_pos; positivity
  have hc : 0 < c := by dsimp [c]; exact mul_pos (by norm_num) m_pos
  have he := (G).nonfloor_linear_from (fun p : Fin 32 × Fin 32 ↦ Sum.inl p)
    (fun _ ↦ rfl) (a := 0) (t := t) (W := 0) (b := noiseBudget)
    (F := F) (c := c) le_rfl ht.1 le_rfl (by norm_num [noiseBudget]) hF hc
    (fun p ↦ by rw [hstart]; simp)
    (fun r hr p ↦ by
      simpa only [(G).driver_zero, Pi.zero_apply, sub_zero, Real.toNNReal_zero]
        using hw r ⟨hr.1, hr.2.trans ht.2⟩ p.1 p.2) (by
      intro r hr p
      let w : ℝ := ‖fun kl : Fin 32 × Fin 32 ↦ (G).state r (.inl kl)‖
      have hb := relation_drift_bound noise ((G).state r) ((G).input r) ((G).pulse r)
        ((G).realPath r).property (fun k ↦ (hcaps r ⟨hr.1.le, hr.2.trans ht.2⟩ k).1.2)
        (fun k ↦ (hcaps r ⟨hr.1.le, hr.2.trans ht.2⟩ k).2.2)
        (fun k l ↦ norm_le_pi_norm (fun kl : Fin 32 × Fin 32 ↦ (G).state r (.inl kl)) (k, l))
        (fun k ↦ ⟨(G).input_nonneg r k, hu r ⟨hr.1.le, hr.2.trans ht.2⟩ k⟩)
        ((G).pulse_mem r) p.1 p.2
      rw [hd]
      exact hb.trans (by dsimp [F, c]; nlinarith [m_pos, ε_pos])) (i, j)
  have hct : 0 ≤ c * t ∧ c * t ≤ 825 * m := by
    dsimp [c]
    constructor
    · exact mul_nonneg hc.le ht.1
    · nlinarith [mul_le_mul_of_nonneg_left ht.2 m_pos.le]
  have hexp : Real.exp (c * t) ≤ 1 / (1 - 825 * m) := by
    apply (Real.exp_le_exp.mpr hct.2).trans
    exact Real.exp_bound_div_one_sub_of_interval (by norm_num [m]) (by norm_num [m])
  have hnb : 0 ≤ noiseBudget := by norm_num [noiseBudget]
  have hh := mul_le_mul_of_nonneg_left hexp (show 0 ≤ noiseBudget + F / c by positivity)
  have hn : noiseBudget / (1 - 825 * m) + F * ((1 / (1 - 825 * m)) - 1) / c < relationCap := by
    norm_num [noiseBudget, F, c, m, ε, relationCap]
  change |mindRelation ((G).state t) i j| ≤ _ at he
  simp only [sub_zero, zero_add] at he
  have hc0 : c ≠ 0 := hc.ne'
  rw [show noiseBudget * Real.exp (c * t) + F * (Real.exp (c * t) - 1) / c =
    (noiseBudget + F / c) * Real.exp (c * t) - F / c by ring] at he
  have hfinal : (noiseBudget + F / c) * (1 / (1 - 825 * m)) - F / c < relationCap := by
    convert hn using 1
    ring
  exact he.trans_lt (by nlinarith only [hh, hfinal])

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
