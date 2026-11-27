import MindFormal.Chapters.Ch20.OmissionTests.L84.PairedPreparation

set_option linter.style.header false

/-! The finite common query retains both full relation writers. Its
short duration is paid from the primitive activity rate, rather than
replacing the carried bank by a fixed matrix. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem exam_link_three_sharp : examLink 3 < 1150 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 867 / 400) 8
  have hlo : (200 / 23 : ℝ) < Real.exp (867 / 400) := by
    norm_num [Finset.sum_range_succ] at he
    linarith
  have hi := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 200 / 23) hlo
  norm_num [examLink,exposureLink,exposureRate,exposureBeta,exposureLevel,
    Real.exp_neg,←one_div] at ⊢
  linarith

def queryDuration (ν : ℚ) : ℝ := 100 / (ν : ℝ)

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem query_duration_positive (hν : 0 < ν) : 0 < queryDuration ν := by
  dsimp [queryDuration]
  exact div_pos (by norm_num) (by exact_mod_cast hν)

theorem query_writer_closed (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (B : Fin 6 → Fin 6 → ℝ) (hB : ∀ i j, |B i j| ≤ 10000)
    (hstart : ∀ i j, |mindRelation (G.state 4) i j - B i j| ≤ 1 / 50)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) {b : ℝ} (hb : b ≤ 1 / 10 ^ 60)
    (hphys : ∀ t ∈ Icc (4 : ℝ) (4 + queryDuration ν),
      (∀ i, 0 ≤ G.x t i ∧ G.x t i ≤ 2) ∧
      (∀ i, 0 ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ 2))
    (hinput : ∀ t ∈ Icc (4 : ℝ) (4 + queryDuration ν), G.input t = omissionQuery)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) (4 + queryDuration ν), ∀ j,
      |G.driver t.toNNReal j| ≤ b) :
    ∀ t ∈ Icc (4 : ℝ) (4 + queryDuration ν), ∀ i j,
      |mindRelation (G.state t) i j - B i j| ≤ 3 / 100 := by
  classical
  have hD := query_duration_positive hν
  have hsmall : queryDuration ν ≤ 1 / 10 ^ 55 := by
    rw [queryDuration,div_le_iff₀ (by exact_mod_cast hν : (0 : ℝ) < (ν : ℝ))]
    nlinarith
  let y : C(HorizonTime (queryDuration ν), (Fin 6 × Fin 6) → ℝ) :=
    ⟨fun s ij ↦ mindRelation (G.state (s + 4)) ij.1 ij.2 - B ij.1 ij.2,by
      apply continuous_pi
      intro ij
      unfold mindRelation
      fun_prop⟩
  have hzero : ‖y ⟨0,le_rfl,hD.le⟩‖ < 1 := by
    apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
    intro ij
    change |mindRelation (G.state (0 + 4)) ij.1 ij.2 - B ij.1 ij.2| < 1
    rw [zero_add]
    exact (hstart ij.1 ij.2).trans_lt (by norm_num)
  have bound (r : HorizonTime (queryDuration ν)) (hr : ∀ s, s ≤ r → ‖y s‖ ≤ 1)
      (i j : Fin 6) :
      |mindRelation (G.state (r + 4)) i j - B i j| ≤
        (10 ^ 15 : ℝ) * queryDuration ν + 2 * b + 1 / 50 := by
    have hW (u : ℝ) (hu : u ∈ Icc (4 : ℝ) (r + 4)) (k l : Fin 6) :
        |mindRelation (G.state u) k l| ≤ 10001 := by
      let s : HorizonTime (queryDuration ν) :=
        ⟨u - 4,by linarith [hu.1],by linarith [hu.2,r.property.2]⟩
      have hs : s ≤ r := by change u - 4 ≤ (r : ℝ); linarith [hu.2]
      have hd := (norm_le_pi_norm (y s) (k,l)).trans (hr s hs)
      have hd' : |mindRelation (G.state u) k l - B k l| ≤ 1 := by
        simpa [y,s,Real.norm_eq_abs] using hd
      have ha := abs_add_le (mindRelation (G.state u) k l - B k l) (B k l)
      rw [sub_add_cancel] at ha
      linarith [hB k l]
    have hm := G.coord_bound_from (.inl (i,j)) rfl (by norm_num : (0 : ℝ) ≤ 4)
      (show (4 : ℝ) ≤ r + 4 by linarith [r.property.1])
      (K := 10 ^ 15) (fun u hu ↦ by
        have huH : u ∈ Icc (4 : ℝ) (4 + queryDuration ν) :=
          ⟨hu.1.le,by linarith [hu.2,r.property.2]⟩
        rw [hdata,hinput u huH]
        exact quench_writer_bound hν hlam noise _ (hW u ⟨hu.1.le,hu.2.le⟩)
          (hphys u huH).1 (hphys u huH).2 _ _
          (by intro k; fin_cases k <;> norm_num [omissionQuery]) (G.pulse_mem u) i j)
    have hnr := hnoise (r + 4) ⟨by linarith [r.property.1],by linarith [r.property.2]⟩
      (.inl (i,j))
    have hn4 := hnoise 4 ⟨by norm_num,by linarith [hD]⟩ (.inl (i,j))
    have hnd : |G.driver ((r : ℝ) + 4).toNNReal (.inl (i,j))-
        G.driver (4 : ℝ).toNNReal (.inl (i,j))| ≤ 2 * b := by
      linarith [abs_sub (G.driver ((r : ℝ) + 4).toNNReal (.inl (i,j)))
        (G.driver (4 : ℝ).toNNReal (.inl (i,j)))]
    change |mindRelation (G.state (r + 4)) i j - mindRelation (G.state 4) i j| ≤ _ at hm
    have ha := abs_add_le
      (mindRelation (G.state (r + 4)) i j - mindRelation (G.state 4) i j)
      (mindRelation (G.state 4) i j - B i j)
    rw [sub_add_sub_cancel] at ha
    nlinarith [hstart i j,r.property.2]
  have hall (r : HorizonTime (queryDuration ν)) : ‖y r‖ < 1 := by
    by_contra hn
    obtain ⟨r0,_,he,hbefore⟩ := continuousPath_first_exit hD.le y hzero
      ⟨r,not_lt.mp hn⟩
    have hs : ‖y r0‖ < 1 := by
      apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
      intro ij
      have hd := bound r0 hbefore ij.1 ij.2
      change |mindRelation (G.state (r0 + 4)) ij.1 ij.2 - B ij.1 ij.2| < 1
      nlinarith
    linarith
  intro t ht i j
  let r : HorizonTime (queryDuration ν) :=
    ⟨t - 4,by linarith [ht.1],by linarith [ht.2]⟩
  have hd := bound r (fun s _ ↦ (hall s).le) i j
  have he : (r : ℝ) + 4 = t := by dsimp [r]; ring
  rw [he] at hd
  nlinarith

end
end MindFormal.OmissionTests.L84
