import MindFormal.Example.ChanceControls.Primitives
set_option linter.style.header false

/-! Full II/III/D4 bounds before closing the own-noise box. All input
channels and every binary pulse are quantified, including failed histories. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set
open scoped BigOperators

def inputSet : Set (Content → ℝ) := {u | ∀ i, 0 ≤ u i ∧ u i ≤ 1}

theorem box_arrays {z : Preparation} {s : MindState Content 2 Unit Unit}
    (hs : InCorridorBox (start z).val 1 1 radiusW radiusW s) :
    PhysicalMindState s ∧ (∀ i, |mindActivity s i| ≤ 1) ∧
    (∀ i, |mindTrace s i ()| ≤ 1) ∧
    (∀ i j, |mindRelation s i j| ≤ 1) ∧ (∀ i b, |mindValue s i b ()| ≤ radiusW) := by
  refine ⟨⟨fun i ↦ (hs.1 i).1, fun i l ↦ (hs.2.1 i l).1⟩,
    fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i b ↦ ?_⟩
  · rw [abs_of_nonneg (hs.1 i).1]
    exact (hs.1 i).2
  · rw [abs_of_nonneg (hs.2.1 i ()).1]
    exact (hs.2.1 i ()).2
  · have hw : |mindRelation (start z).val i j| ≤ 1/2 := by
      rw [(start_arrays z).2.1]
      split_ifs
      · rw [abs_of_nonneg (chi_bounds z).1]
        exact (chi_bounds z).2
      · norm_num
    calc
      _ ≤ |mindRelation s i j - mindRelation (start z).val i j| +
          |mindRelation (start z).val i j| := by
        simpa only [sub_add_cancel] using
          abs_add_le (mindRelation s i j - mindRelation (start z).val i j)
            (mindRelation (start z).val i j)
      _ ≤ radiusW + 1/2 := add_le_add (hs.2.2.1 i j) hw
      _ ≤ 1 := by norm_num [radiusW]
  · simpa only [(start_arrays z).2.2.1, sub_zero] using hs.2.2.2 i b ()

theorem presence_gradient (r : Unit → ℝ) (hr : 0 ≤ r) (l : Unit) :
    mind.drift.presenceDerivative r l = 1 := by
  change (data.drift data_admissible).presenceDerivative r l = 1
  simpa [data] using data.presenceDerivative_eq data_admissible r hr l

theorem presence_rate (s : MindState Content 2 Unit Unit) (hs : PhysicalMindState s)
    (i : Content) : assembledPresenceRate mind.drift s i =
      mindActivity s i - mindTrace s i () := by
  simp only [assembledPresenceRate, Fintype.sum_unique,
    presence_gradient _ (fun l ↦ hs.2 i l)]
  norm_num [mind, data, RationalMind.toInstance, EquationInstance.drift]

theorem eta_bound (b : Fin 2) : |mind.η b| ≤ 2*small := by
  fin_cases b <;> norm_num [mind, data, RationalMind.toInstance, small, smallQ]

theorem reward_bound (u : Content → ℝ) (hu : u ∈ inputSet) (b : Fin 2) :
    |mind.drift.reward u b| ≤ 2 := by
  change |∑ i : {i : Content // i ∈ data.primary},
    (data.delivery b i.val : ℝ)*u i.val| ≤ 2
  calc
    _ ≤ ∑ i : {i : Content // i ∈ data.primary},
        |(data.delivery b i.val : ℝ)*u i.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : {i : Content // i ∈ data.primary}, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [data]
      split_ifs <;> simp only [Rat.cast_zero, Rat.cast_one, zero_mul, one_mul, abs_zero]
      · rw [abs_of_nonneg (hu i.val).1]
        exact (hu i.val).2
      · norm_num
    _ = 2 := by norm_num [data]

theorem relation_cap {z : Preparation} {s : MindState Content 2 Unit Unit}
    (hs : InCorridorBox (start z).val 1 1 radiusW radiusW s)
    (u q : Content → ℝ) (hu : u ∈ inputSet) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    (i j : Content) : |assembledDrift mind.drift u q s (.inl (i,j))| ≤ coefficientBound := by
  obtain ⟨_, hx, hr, hw, _⟩ := box_arrays hs
  have hq' (l : Content) : |q l| ≤ 1 := by
    rcases hq l with h | h <;> simp_all
  have hd : |mind.drive (u i) (q i) (mindValue s i)| ≤ 2 := by
    rw [drive_eq]
    calc
      _ ≤ |u i| + |small*q i| := abs_add_le _ _
      _ ≤ 1 + small*1 := by
        rw [abs_mul, abs_of_nonneg small_pos.le]
        exact add_le_add (by rw [abs_of_nonneg (hu i).1]; exact (hu i).2)
          (mul_le_mul_of_nonneg_left (hq' i) small_pos.le)
      _ ≤ 2 := by norm_num [small, smallQ]
  have hp : |∑ l, mindRelation s i l*mindActivity s l| ≤ 8 := by
    calc
      _ ≤ ∑ l, |mindRelation s i l*mindActivity s l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Content, (1 : ℝ)*1 := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hw i l) (hx l) (abs_nonneg _) (by norm_num)
      _ = 8 := by norm_num [Content]
  have hdif : |mind.drive (u i) (q i) (mindValue s i) -
      ∑ l, mindRelation s i l*mindActivity s l| ≤ 10 :=
    (abs_sub _ _).trans (by linarith)
  have hsecond : |mindTrace s j () - mindRelation s i j| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hr j, hw i j])
  have hg := gain_bound (fun a b ↦ |assembledResidual mind.drift u s a b|)
    (fun _ _ ↦ abs_nonneg _)
  change |((1-mind.β)*mind.presence (mindTrace s j)*
      (mind.drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l*mindActivity s l) +
      mind.β*mindActivity s i*(mind.presence (mindTrace s j) - mindRelation s i j))*
        mind.gain _| ≤ _
  have hβ : mind.β = 1/2 := by norm_num [mind, data, RationalMind.toInstance]
  rw [presence_eq, abs_mul, hβ]
  have hpre : |(1-(1/2 : ℝ))*mindTrace s j ()*
      (mind.drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l*mindActivity s l) +
      (1/2)*mindActivity s i*(mindTrace s j () - mindRelation s i j)| ≤ 6 := by
    calc
      _ ≤ |(1-(1/2 : ℝ))*mindTrace s j ()*
          (mind.drive (u i) (q i) (mindValue s i) -
            ∑ l, mindRelation s i l*mindActivity s l)| +
          |(1/2)*mindActivity s i*(mindTrace s j () - mindRelation s i j)| := abs_add_le _ _
      _ ≤ (1/2 : ℝ)*1*10 + (1/2)*1*2 := by
        simp only [abs_mul, show |1-(1/2 : ℝ)| = 1/2 by norm_num,
          show |(1/2 : ℝ)| = 1/2 by norm_num]
        gcongr
        · exact hr j
        · exact hx i
      _ = 6 := by norm_num
  exact (mul_le_mul hpre hg (abs_nonneg _) (by norm_num)).trans
    (by norm_num [coefficientBound, small, smallQ])

theorem value_cap {z : Preparation} {s : MindState Content 2 Unit Unit}
    (hs : InCorridorBox (start z).val 1 1 radiusW radiusW s)
    (u : Content → ℝ) (hu : u ∈ inputSet) (q : Content → ℝ)
    (i : Content) (b : Fin 2) :
    |assembledDrift mind.drift u q s (.inr (.inr (.inl (i,b,()))))| ≤ coefficientBound := by
  obtain ⟨hphys, hx, hr, _, hv⟩ := box_arrays hs
  have hv1 (j : Content) : |mindValue s j b ()| ≤ 1 :=
    (hv j b).trans (by norm_num [radiusW])
  have hc (j : Content) : |assembledPresenceRate mind.drift s j -
      mind.presence (mindTrace s j)/mind.τ ()| ≤ 3 := by
    rw [presence_rate s hphys, presence_eq]
    have hτ : mind.τ () = 1 := by norm_num [mind, data, RationalMind.toInstance]
    rw [hτ]
    norm_num only [div_one]
    exact (abs_sub _ _).trans (by
      have ha := (abs_sub (mindActivity s j) (mindTrace s j ())).trans
        (add_le_add (hx j) (hr j))
      linarith [hr j])
  have hδ : |assembledResidual mind.drift u s () b| ≤ 26 := by
    calc
      _ ≤ |mind.drift.reward u b| + ∑ j,
          |(assembledPresenceRate mind.drift s j -
            mind.presence (mindTrace s j)/mind.τ ())*mindValue s j b ()| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ 2 + ∑ _ : Content, (3 : ℝ)*1 := by
        apply add_le_add (reward_bound u hu b)
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hc j) (hv1 j) (abs_nonneg _) (by norm_num)
      _ = 26 := by norm_num [Content]
  change |mind.presence (mindTrace s i)*mind.η b*mind.response _ b| ≤ _
  rw [presence_eq, response_eq, abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul (hr i) (eta_bound b) (abs_nonneg _) (by norm_num))
    hδ (abs_nonneg _) (by norm_num [small, smallQ])).trans
      (by norm_num [coefficientBound, small, smallQ])

end
end MindFormal.ChanceControls.Native
