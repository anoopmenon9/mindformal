import MindFormal.Example.A630TwoRaces.ChainFamily
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators

variable (a : ℚ) (ha : 0 < a) (noise : ℝ)

theorem chain_relation_bound {s : MindState (Fin 3) 2 Unit Unit}
    (hs : RaceBox chainInitial.val s) (u q : Fin 3 → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2 / 5) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    (i j : Fin 3) :
    |assembledDrift (chainMind a ha noise).drift u q s (.inl (i,j))| ≤
      76 / 5 * (a : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hx : |mindActivity s i| ≤ 1 := by
    rw [abs_of_nonneg (hs.1 i).1]; exact (hs.1 i).2
  have hr : |mindTrace s j ()| ≤ 1 := by
    rw [abs_of_nonneg (hs.2.1 j ()).1]; exact (hs.2.1 j ()).2
  have hw : |mindRelation s i j| ≤ 7 := by
    have h := abs_sub_le (mindRelation s i j) (mindRelation chainInitial.val i j) 0
    simp only [sub_zero] at h
    exact h.trans ((add_le_add (hs.2.2.1 i j) (chain_initial_relation i j)).trans
      (by norm_num))
  have hpred := race_prediction_bound chain_initial_relation hs i
  have hq' : 0 ≤ q i ∧ q i ≤ 1 := by
    rcases hq i with h | h <;> simp_all
  have he : |u i + q i| ≤ 7 / 5 := by
    rw [abs_of_nonneg (add_nonneg (hu i).1 hq'.1)]
    linarith [(hu i).2,hq'.2]
  have hfirst : |(1 / 2 : ℝ) * mindTrace s j () *
      (u i + q i - ∑ l, mindRelation s i l * mindActivity s l)| ≤ 56 / 5 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
      ((abs_sub _ _).trans (add_le_add he hpred)) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2 * 1)
    norm_num at hh
    exact hh
  have hsecond : |(1 / 2 : ℝ) * mindActivity s i *
      (mindTrace s j () - mindRelation s i j)| ≤ 4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num))
      ((abs_sub _ _).trans (add_le_add hr hw)) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2 * 1)
    norm_num at hh
    exact hh
  change |((1 - (chainMind a ha noise).β) *
      (chainMind a ha noise).presence (mindTrace s j) *
      ((chainMind a ha noise).drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l) +
      (chainMind a ha noise).β * mindActivity s i *
        ((chainMind a ha noise).presence (mindTrace s j) - mindRelation s i j)) *
      (chainMind a ha noise).gain
        (fun z b ↦ |assembledResidual (chainMind a ha noise).drift u s z b|)| ≤ _
  rw [chain_beta,chain_drive,chain_presence,chain_gain,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,abs_mul,abs_of_pos ha']
  calc
    _ ≤ (56 / 5 + 4) * (a : ℝ) :=
      mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
        (add_le_add hfirst hsecond)) ha'.le
    _ = _ := by ring

theorem chain_presence_rate {s : MindState (Fin 3) 2 Unit Unit}
    (hs : RaceBox chainInitial.val s) (i : Fin 3) :
    assembledPresenceRate (chainMind a ha noise).drift s i =
      mindActivity s i - mindTrace s i () := by
  have hd : (chainMind a ha noise).drift.presenceDerivative (mindTrace s i) () = 1 := by
    change ((chainData a).drift (chainData_admissible ha)).presenceDerivative
      (mindTrace s i) () = 1
    simpa only [chainData,raceData,A595Carried.Nonidentification.data,Rat.cast_one] using
      (chainData a).presenceDerivative_eq (chainData_admissible ha)
        (mindTrace s i) (fun l ↦ (hs.2.1 i l).1) ()
  unfold assembledPresenceRate
  simp only [Finset.univ_unique,Finset.sum_singleton]
  change (chainMind a ha noise).drift.presenceDerivative (mindTrace s i) () *
    (chainMind a ha noise).rate () * (mindActivity s i - mindTrace s i ()) = _
  rw [hd,chain_rate]
  ring

theorem chain_reward (u : Fin 3 → ℝ) (hu : u 2 = 0) (b : Fin 2) :
    (chainMind a ha noise).drift.reward u b = 0 := by
  change (∑ i : {i : Fin 3 // i ∈ (chainData a).primary},
    ((chainData a).delivery b i.val : ℝ) * u i.val) = _
  rw [← Finset.sum_subtype (chainData a).primary (fun _ ↦ Iff.rfl)
    (fun i : Fin 3 ↦ ((chainData a).delivery b i : ℝ) * u i)]
  fin_cases b <;> norm_num [chainData,raceData,hu]

theorem chain_value_bound {s : MindState (Fin 3) 2 Unit Unit}
    (hs : RaceBox chainInitial.val s) (u q : Fin 3 → ℝ) (hu : u 2 = 0)
    (i : Fin 3) (b : Fin 2) (t : Unit) :
    |assembledDrift (chainMind a ha noise).drift u q s
      (.inr (.inr (.inl (i,b,t))))| ≤ 6 * (a : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hv (j : Fin 3) : |mindValue s j b t| ≤ 1 := by
    simpa [chainInitial,mindValue] using hs.2.2.2 j b t
  have hres : |assembledResidual (chainMind a ha noise).drift u s t b| ≤ 6 := by
    unfold assembledResidual
    rw [chain_reward a ha noise u hu b,zero_add]
    calc
      _ ≤ ∑ j, |(assembledPresenceRate (chainMind a ha noise).drift s j -
          (chainMind a ha noise).presence (mindTrace s j) /
            (chainMind a ha noise).τ t) * mindValue s j b t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [chain_presence_rate a ha noise hs,chain_presence,chain_tau,div_one,abs_mul]
        exact (mul_le_mul (abs_le.mpr
          ⟨by linarith [(hs.1 j).1,(hs.2.1 j ()).2],
            by linarith [(hs.1 j).2,(hs.2.1 j ()).1]⟩) (hv j)
          (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num)
      _ = 6 := by norm_num
  change |(chainMind a ha noise).presence (mindTrace s i) *
    (chainMind a ha noise).η b * (chainMind a ha noise).response
      (assembledResidual (chainMind a ha noise).drift u s t) b| ≤ _
  rw [chain_presence,chain_eta,chain_response,abs_mul,abs_mul,
    abs_of_nonneg (hs.2.1 i ()).1,abs_of_pos ha']
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_right (hs.2.1 i ()).2 ha'.le) hres
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end MindFormal.A630TwoRaces
