import MindFormal.Example.A617PaperConsumers.BankQueryEnclosure
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal

theorem normalizedTarget_le_self (J : Fin 32 → ℝ) (hJ : 0 ≤ J) (i : Fin 32) :
    normalizedTarget 1 g J i ≤ J i := by
  have hs : 0 ≤ ∑ j, J j := Finset.sum_nonneg fun j _ ↦ hJ j
  have hp : 0 < pool 1 J := by dsimp [pool]; linarith
  have hd : J i / pool 1 J ≤ J i := by
    rw [div_le_iff₀ hp]
    dsimp [pool]
    nlinarith [mul_nonneg (hJ i) hs]
  exact max_le (by linarith [show 0 ≤ g by norm_num [g]]) (hJ i)

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hnoise_pos : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld noise hnoise_pos B hB H W) ω

theorem target_as_normalized (t : ℝ) (i : Fin 32) :
    (G).target i t = normalizedTarget 1 g ((G).J t) i := by
  unfold PhysicalGlobalData.target
  rw [(physical_constants noise hnoise_pos B hB H W ω).2.1,
    (physical_constants noise hnoise_pos B hB H W ω).2.2.1]
  rfl

theorem driver_increment {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 25)
    (ht : t ∈ Icc (0 : ℝ) 25)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget) (i : Fin 32) :
    |(G).driver t.toNNReal (.inr (.inl i)) -
      (G).driver a.toNNReal (.inr (.inl i))| ≤ 2 * noiseBudget := by
  exact (abs_sub _ _).trans ((add_le_add (hx t ht i) (hx a ha i)).trans_eq (by ring))

/-- The unit blank after the last demonstration removes the entire entering
activity. This feedback estimate includes every learned relation and every
native focus, without assuming a quiet or reset clock. -/
theorem blank_ready
    (hstart : ∀ i, mindActivity ((G).state 23) i ≤ 1)
    (hu : ∀ t ∈ Ioc (23 : ℝ) 24, ∀ i, (G).input t i ≤ ε)
    (hx : ∀ t ∈ Icc (0 : ℝ) 25, ∀ i,
      |(G).driver t.toNNReal (.inr (.inl i))| ≤ noiseBudget)
    (hcap : ∀ t ∈ Icc (23 : ℝ) 24, ∀ i j,
      |mindRelation ((G).state t) i j| ≤ relationCap) :
    ∀ i, mindActivity ((G).state ready) i < 1 / 10 ^ 40 := by
  have hb := A595Carried.activity_feedback_blank G (a := 23) (t := 24)
    (X := 1) (k := 32 * relationCap) (c := 3 * ε) (b := 2 * noiseBudget)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [relationCap])
    (by norm_num [relationCap]) (by norm_num [ε]) (by norm_num [noiseBudget])
    hstart (fun r hr i ↦ driver_increment noise hnoise_pos B hB H W ω
      (by norm_num) ⟨by linarith [hr.1], by linarith [hr.2]⟩ hx i) (by
      intro r hr Y hY i
      have hY0 : 0 ≤ Y := (((G).realPath r).property.1 0).trans (hY 0)
      have hh := input_perturbation noise ((G).state r) ((G).input r) 0 ((G).pulse r)
        ((G).realPath r).property hY (hcap r ⟨hr.1.le, hr.2⟩)
        ((G).input_nonneg r) (fun _ ↦ le_rfl) (fun j ↦ by
          simpa only [Pi.zero_apply, sub_zero, abs_of_nonneg ((G).input_nonneg r j)]
            using hu r hr j) ((G).pulse_mem r) i
      have hj : (G).J r i ≤ roleRawError Y relationCap := by
        change |(G).J r i - 0| ≤ _ at hh
        exact (le_abs_self _).trans (by simpa using hh)
      rw [target_as_normalized noise hnoise_pos B hB H W ω]
      exact (normalizedTarget_le_self _ (fun j ↦ (G).data.transform.nonneg _) i).trans
        hj)
  rw [(physical_constants noise hnoise_pos B hB H W ω).1] at hb
  have he : Real.exp (-ν * (1 - 32 * relationCap) * (24 - 23)) ≤
      1 / (1 + ν * (1 - 32 * relationCap)) := by
    rw [show - ν * (1 - 32 * relationCap) * (24 - 23) = -(ν * (1 - 32 * relationCap)) by ring,
      Real.exp_neg]
    have hh : 1 + ν * (1 - 32 * relationCap) ≤ Real.exp (ν * (1 - 32 * relationCap)) := by
      linarith only [Real.add_one_le_exp (ν * (1 - 32 * relationCap))]
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num [ν, relationCap] : 0 < 1 + ν * (1 - 32 * relationCap)) hh
  have hn : 1 / (1 + ν * (1 - 32 * relationCap)) +
      (3 * ε + 4 * (2 * noiseBudget)) / (1 - 32 * relationCap) < (1 / 10 ^ 40 : ℝ) := by
    norm_num [ν, relationCap, ε, noiseBudget]
  intro i
  have hi := hb i
  norm_num only [one_mul] at hi
  exact hi.trans_lt (by linarith only [he, hn])

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
