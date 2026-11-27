import MindFormal.Example.ReadWitnessOutput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ReadWitness
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- Finite checks that the first computed enclosure fits a proposed rectangle.
The late-cell lower bound uses only exp(-1) < 1/2. -/
def RangeChecked (σ g : ℚ) (load err : Fin 4 → ℚ)
    (lo hi : ℕ → Fin 4 → ℚ) : Prop :=
  ∀ k : Fin 2, ∀ i,
    0 ≤ targetQ σ g load i ∧ 0 ≤ errorQ σ load err i ∧
    targetQ σ g load i + errorQ σ load err i + 2/1000000000 ≤ hi k i ∧
    (if k = 0 then lo k i ≤ 0 else
      lo k i ≤ max (targetQ σ g load i / 2 - errorQ σ load err i - 2/1000000000) 0)

instance (σ g : ℚ) (load err : Fin 4 → ℚ) (lo hi : ℕ → Fin 4 → ℚ) :
    Decidable (RangeChecked σ g load err lo hi) := by unfold RangeChecked; infer_instance

variable {σ g α : ℚ} {W : Fin 4 → Fin 4 → ℚ} {v : Fin 4 → Fin 2 → ℚ} {race : Bool}
variable (hD : (data σ g α W v race).Admissible)
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
variable (u : Fin 4 → ℚ) (hu : ∀ i, 0 ≤ u i)
variable (hg : (1 / 100000000 : ℚ) ≤ g) (hc : DriftChecked σ g α W v race u)
variable (load err : Fin 4 → ℚ) (hl : ∀ i, 0 ≤ load i)
variable (checked : SupportChecked σ g α W v race u 0 1 load err)

/-- The proposed range is a consequence of the earlier computed comparison
for an arbitrary coefficient-box state. It is never supplied along the run. -/
theorem range_encloses (lo hi : ℕ → Fin 4 → ℚ) (hr : RangeChecked σ g load err lo hi)
    {k : ℕ} (hk : k < 2) {t : ℝ} (ht : t ∈ Ioo (cut k) (cut (k + 1)))
    (s : MindState (Fin 4) 2 Unit Unit)
    (hs : ∀ i, 0 ≤ mindActivity s i)
    (hx : ∀ i, |mindActivity s i -
        (comparison hD G hG u hu hg hc load err hl checked).reference i t| ≤
      (comparison hD G hG u hu hg hc load err hl checked).activityError i t) :
    ∀ i, (lo k i : ℝ) ≤ mindActivity s i ∧ mindActivity s i ≤ (hi k i : ℝ) := by
  have htH : t ∈ Icc (0 : ℝ) 10 :=
    ⟨(show cut 0 = 0 by norm_num [cut]) ▸ (cut_ordered (Nat.zero_le k)).trans ht.1.le,
      ht.2.le.trans (by simpa [cut] using cut_ordered (show k + 1 ≤ 2 by omega))⟩
  intro i
  have hc' := hr ⟨k,hk⟩ i
  have hT : (0 : ℝ) ≤ (targetQ σ g load i : ℝ) := by exact_mod_cast hc'.1
  have he : (0 : ℝ) ≤ (errorQ σ load err i : ℝ) := by exact_mod_cast hc'.2.1
  have hhi : ((targetQ σ g load i + errorQ σ load err i + 2/1000000000 : ℚ) : ℝ) ≤
      (hi k i : ℝ) := Rat.cast_le.mpr hc'.2.2.1
  push_cast at hhi
  have herr := error_le hD G hG u hu hg hc load err hl checked htH i
    (by rw [← error_cast]; exact he)
  rw [← error_cast] at herr
  have ha := abs_le.mp (hx i)
  rw [reference_eq hD G hG u hu hg hc load err hl checked htH i,← target_cast] at ha
  have hexp := (Real.exp_pos (-t)).le
  constructor
  · by_cases hk0 : k = 0
    · have hlo : lo k i ≤ 0 := by simpa [hk0] using hc'.2.2.2
      exact (by exact_mod_cast hlo : (lo k i : ℝ) ≤ 0).trans (hs i)
    · have hk1 : k = 1 := by omega
      have ht1 : 1 ≤ t := by simpa [hk1,cut] using ht.1.le
      have hxhalf : Real.exp (-t) ≤ 1/2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans
          (show Real.exp (-1) ≤ (1/2 : ℝ) by linarith [Real.exp_neg_one_lt_d9])
      have hlo : lo k i ≤ max
          (targetQ σ g load i / 2 - errorQ σ load err i - 2/1000000000) 0 := by
        simpa [hk1] using hc'.2.2.2
      rcases le_max_iff.mp hlo with hlo | hlo
      · have hlo' : (lo k i : ℝ) ≤
          ((targetQ σ g load i / 2 - errorQ σ load err i - 2/1000000000 : ℚ) : ℝ) :=
          Rat.cast_le.mpr hlo
        push_cast at hlo'
        nlinarith [ha.1]
      · exact (by exact_mod_cast hlo : (lo k i : ℝ) ≤ 0).trans (hs i)
  · nlinarith [ha.2]

/-- One data-checked refinement gives one event carrying the entire activity
and output comparisons on the original own noise. Cell rectangles are derived
inside the general refinement theorem, rather than supplied on the run.
The checks include all focus modes and all histories of the act-responsive
world. The only probabilistic input is the primitive completed ground. -/
theorem refined_event (lo hi δ : ℕ → Fin 4 → ℚ)
    (hr : RangeChecked σ g load err lo hi)
    (hs : ∀ k : Fin 2, SupportChecked σ g α W v race u (lo k) (hi k) load (δ k)) :
    let C := comparison hD G hG u hu hg hc load err hl checked
    let R := output hD G hG u hu hg hc load err hl checked
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (box hD G hG u hu hg hc).errorProbability ≤ G.μ.real good ∧
      ∀ ω ∈ good, (experiment hD G hG u hu).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) 10, ∀ i,
          |((experiment hD G hG u hu).supportHistory ω).x t i - C.reference i t| ≤
            C.refinedError (fun k j ↦ (δ k j : ℝ)) i t ∧
          |((experiment hD G hG u hu).supportHistory ω).reads.scores false
              (((experiment hD G hG u hu).supportHistory ω).realPath t) i - R.score t i| ≤
            R.refinedError (fun k j ↦ (δ k j : ℝ)) t i := by
  dsimp only
  let C := comparison hD G hG u hu hg hc load err hl checked
  let R := output hD G hG u hu hg hc load err hl checked
  let d : ℕ → ℕ → Fin 4 → ℝ := fun p k i ↦ if p = 0 then (err i : ℝ) else (δ k i : ℝ)
  let range := fun (_ k : ℕ) (_ : PhysicalState 4 2 Unit Unit) ↦
    {s : MindState (Fin 4) 2 Unit Unit | ∀ i,
      (lo k i : ℝ) ≤ mindActivity s i ∧ mindActivity s i ≤ (hi k i : ℝ)}
  have encloses : ∀ p < 1, ∀ k < C.cells, ∀ t ∈ Ioo (C.cut k) (C.cut (k + 1)),
      ∀ s0 ∈ (box hD G hG u hu hg hc).starts, ∀ s,
      InCorridorBox s0.val 1 1 (1/1000000) (1/1000000) s →
      (∀ i, |mindActivity s i - C.reference i t| ≤ C.refinedError (d p) i t) →
      s ∈ range p k s0 := by
    rintro p hp k hk t ht s0 rfl s hb hx
    have hp0 : p = 0 := by omega
    subst p
    exact range_encloses hD G hG u hu hg hc load err hl checked lo hi hr hk ht s
      (fun i ↦ (hb.1 i).1) hx
  obtain ⟨good,hm,_,hp,he⟩ := R.refinement_event 1 d range rfl
    (fun p hp k hk t ht s0 h0 s hb _ _ hx ↦ encloses p hp k hk t ht s0 h0 s hb hx)
    (by
      rintro p hp k hk s0 rfl s hb hx z q _ hz _ hq i
      have hp0 : p = 0 := by omega
      subst p
      exact support_bound hD u (lo k) (hi k) load (δ k) (hs ⟨k,hk⟩) s hb hx z q hz hq i)
    (by norm_num [experiment])
  refine ⟨good,hm,hp,fun ω hω ↦ ⟨(he ω hω).1,?_⟩⟩
  intro t ht i
  exact (he ω hω).2.1 1 le_rfl t ht i

end
end MindFormal.ReadWitness
