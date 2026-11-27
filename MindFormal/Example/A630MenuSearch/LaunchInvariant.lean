import MindFormal.Example.A630MenuSearch.LaunchTargets
set_option linter.style.header false

namespace MindFormal.A630MenuSearch.Launch
noncomputable section
open Set
open scoped BigOperators
variable {noise : ℝ} {two : Bool} (P : Path noise two)

theorem Path.zero_bounds (i : Fin 7) {t lo hi : ℝ} (ht : t ∈ Icc (0 : ℝ) 8)
    (hl : 0 ≤ lo) (hh : 0 ≤ hi) (hlh : lo ≤ hi)
    (hT : ∀ s ∈ Ioc (0 : ℝ) t, lo ≤ P.G.target i s ∧ P.G.target i s ≤ hi) :
    referenceActivity 1 lo (mindActivity (P.G.state 0) i) t-2*allowance ≤
        mindActivity (P.G.state t) i ∧
      mindActivity (P.G.state t) i ≤
        referenceActivity 1 hi (mindActivity (P.G.state 0) i) t+2*allowance := by
  have h := P.G.activity_from_bounds i (a := 0) le_rfl ht.1 hl hh hlh
    (b := allowance) (by norm_num [allowance]) hT (fun s hs ↦ by
      simpa only [Real.toNNReal_zero, P.G.driver_zero, Pi.zero_apply, sub_zero] using
        P.driver s ⟨hs.1, hs.2.trans ht.2⟩ (.inr (.inl i)))
  simpa only [P.nu, sub_zero] using h

theorem Path.total_bounds {t lo hi : ℝ} (ht : t ∈ Icc (0 : ℝ) 8)
    (hl : 0 ≤ lo) (hh : 0 ≤ hi) (hlh : lo ≤ hi)
    (hT : ∀ s ∈ Ioc (0 : ℝ) t, ∀ i : Fin 7, i.val < 5 →
      lo ≤ P.G.target i s ∧ P.G.target i s ≤ hi) :
    5*lo+(newTotal (P.G.state 0)-5*lo)*Real.exp (-t)-10*allowance ≤
        newTotal (P.G.state t) ∧
      newTotal (P.G.state t) ≤
        5*hi+(newTotal (P.G.state 0)-5*hi)*Real.exp (-t)+10*allowance := by
  have h (k : Fin 5) := P.zero_bounds (Fin.castLE (by decide) k) ht hl hh hlh
    (fun s hs ↦ hT s hs _ k.isLt)
  constructor
  · have hc := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ (h k).1)
    convert hc using 1
    all_goals dsimp only [newTotal, referenceActivity]
    all_goals simp only [one_mul, neg_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    all_goals ring
  · have hc := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ (h k).2)
    convert hc using 1
    all_goals dsimp only [newTotal, referenceActivity]
    all_goals simp only [one_mul, neg_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    all_goals ring

theorem Path.old_invariant : ∀ t ∈ Icc (0 : ℝ) 8, ∀ i : Fin 7, 5 ≤ i.val →
    mindActivity (P.G.state t) i < 379 / 1000 := by
  let f : ℝ → ℝ := fun t ↦ max (mindActivity (P.G.state t) 5)
    (mindActivity (P.G.state t) 6)
  have hf : Continuous f := by dsimp [f, mindActivity]; fun_prop
  have h0 : f 0 < 379 / 1000 := by rw [show f 0 = 53 / 140 by
    dsimp only [f]; rw [P.start_eq]; norm_num [initial_x]]; norm_num
  have hb : ∀ t ∈ Icc (0 : ℝ) 8, f t < 379 / 1000 := by
    apply scalar_barrier (by norm_num) hf h0
    intro t ht _ hpre
    have hR (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : oldTotal (P.G.state s) ≤ 758 / 1000 := by
      have h := hpre s hs
      change max _ _ ≤ _ at h
      have hh := max_le_iff.mp h
      dsimp only [oldTotal]
      linarith
    have hu (i : Fin 7) (hi : 5 ≤ i.val) : mindActivity (P.G.state t) i < 379 / 1000 := by
      have hc := (P.zero_bounds i ht (lo := 0) (hi := 3787 / 10000)
        (by norm_num) (by norm_num) (by norm_num) (fun s hs ↦
          ⟨(P.G.target_bounds i s).1,
            P.old_target ⟨hs.1.le, hs.2.trans ht.2⟩ (hR s ⟨hs.1.le, hs.2⟩) i hi⟩)).2
      have hs : mindActivity (P.G.state 0) i = 53 / 140 := by
        rw [P.start_eq, initial_x, ite_eq_right (not_lt.mpr hi)]
      rw [hs] at hc
      dsimp only [referenceActivity] at hc
      norm_num [allowance] at hc
      nlinarith [Real.exp_pos (-t)]
    exact max_lt (hu 5 (by norm_num)) (hu 6 (by norm_num))
  intro t ht i hi
  have h := hb t ht
  change max _ _ < _ at h
  have hid : i = 5 ∨ i = 6 := by omega
  rcases hid with rfl | rfl
  · exact (le_max_left _ _).trans_lt h
  · exact (le_max_right _ _).trans_lt h

theorem Path.old_total (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 8) :
    oldTotal (P.G.state t) ≤ 758 / 1000 := by
  have h5 := P.old_invariant t ht 5 (by norm_num)
  have h6 := P.old_invariant t ht 6 (by norm_num)
  dsimp only [oldTotal]
  linarith

theorem Path.one_invariant (P : Path noise false) :
    ∀ t ∈ Icc (0 : ℝ) 8, newTotal (P.G.state t) < 201 / 10000 := by
  have hc : Continuous (fun t ↦ newTotal (P.G.state t)) := by
    dsimp [newTotal, mindActivity]; fun_prop
  have h0 : newTotal (P.G.state 0) = 1 / 50 := by rw [P.start_eq, initial_new]; rfl
  apply scalar_barrier (by norm_num) hc (by rw [h0]; norm_num)
  intro t ht _ hpre
  have h := (P.total_bounds ht (lo := 0) (hi := 1 / 300)
    (by norm_num) (by norm_num) (by norm_num) (fun s hs i hi ↦
      ⟨(P.G.target_bounds i s).1,
        P.new_target_low ⟨hs.1.le, hs.2.trans ht.2⟩
          (hpre s ⟨hs.1.le, hs.2⟩) i hi⟩)).2
  rw [h0] at h
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  norm_num [allowance] at h
  linarith

theorem Path.two_invariant (P : Path noise true) :
    ∀ t ∈ Icc (0 : ℝ) 8, 399 / 10000 < newTotal (P.G.state t) := by
  have hc : Continuous (fun t ↦ -newTotal (P.G.state t)) := by
    dsimp [newTotal, mindActivity]; fun_prop
  have h0 : newTotal (P.G.state 0) = 1 / 25 := by rw [P.start_eq, initial_new]; rfl
  have hb : ∀ t ∈ Icc (0 : ℝ) 8, -newTotal (P.G.state t) < -(399 / 10000 : ℝ) := by
    apply scalar_barrier (by norm_num) hc (by rw [h0]; norm_num)
    intro t ht _ hpre
    have h := (P.total_bounds ht (lo := 41 / 2000) (hi := 1)
      (by norm_num) (by norm_num) (by norm_num) (fun s hs i hi ↦
        ⟨P.new_target_high ⟨hs.1.le, hs.2.trans ht.2⟩
          (by linarith [hpre s ⟨hs.1.le, hs.2⟩])
          (P.old_total s ⟨hs.1.le, hs.2.trans ht.2⟩) i hi,
          (P.G.target_bounds i s).2.le.trans (by linarith [P.G.data.activity.g_pos])⟩)).1
    rw [h0] at h
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    norm_num [allowance] at h
    linarith
  intro t ht
  linarith [hb t ht]

end
end MindFormal.A630MenuSearch.Launch
