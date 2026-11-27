import MindFormal.Chapters.Ch14.ClassicalUniqueness
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.LotteryRepresentation
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The supplied strict consequence comparisons, known utility anchors,
and available best/worst consequences remain restrictions on the same
utility vector throughout the test. `none` means no such bound is known. -/
def restrictions {C : Type*} (known : C → C → Prop) (anchors : Set (C × ℝ))
    (best worst : Option C) (u : C → ℝ) : Prop :=
  (∀ c d, known c d → u d < u c) ∧
  (∀ c z, (c,z) ∈ anchors → u c = z) ∧
  (∀ b, best = some b → ∀ c, u c ≤ u b) ∧
  (∀ w, worst = some w → ∀ c, u w ≤ u c)

/-- RP1.10: evaluating the maximizing rule on the fixed objective-lottery
design is equivalent to its linear weak and earlier-priority strict
inequalities. The declared outside consequence is a pure lottery, and
every known consequence restriction is retained on both sides. -/
theorem objective_test {C K T : Type*} [Fintype C] [LinearOrder K]
    (lottery : T → K → C → ℝ) (menu : T → Finset K) (outside : K)
    (outsideConsequence : C) (chosen : T → K)
    (valid : ∀ t, chosen t ∈ insert outside (menu t))
    (design : ∀ t i, FiniteDecision.Probability (lottery t i))
    (outsideDesign : ∀ t, lottery t outside = RevealedChoice.pureLottery outsideConsequence)
    (known : C → C → Prop) (anchors : Set (C × ℝ)) (best worst : Option C) :
    (∃ u : C → ℝ, restrictions known anchors best worst u ∧
      (∀ t i, FiniteDecision.Probability (lottery t i)) ∧
      (∀ t, FiniteDecision.mean (lottery t outside) u = u outsideConsequence) ∧
      ∀ t, letI : Nonempty {i // i ∈ insert outside (menu t)} := ⟨⟨_,valid t⟩⟩
        Quantal.winner (fun i : {i // i ∈ insert outside (menu t)} ↦
          FiniteDecision.mean (lottery t i.val) u) = ⟨chosen t, valid t⟩) ↔
    (∃ u : C → ℝ, restrictions known anchors best worst u ∧
      ∀ t, (∀ j ∈ insert outside (menu t),
        FiniteDecision.mean (lottery t j) u ≤ FiniteDecision.mean (lottery t (chosen t)) u) ∧
      (∀ j ∈ insert outside (menu t), j < chosen t →
        FiniteDecision.mean (lottery t j) u < FiniteDecision.mean (lottery t (chosen t)) u)) := by
  constructor
  · rintro ⟨u,hr,_,_,hw⟩
    exact ⟨u,hr,fun t ↦ (FiniteOrder.winner_iff (insert outside (menu t))
      (chosen t) (valid t) (fun i : K ↦ FiniteDecision.mean (lottery t i) u)).mp (hw t)⟩
  · rintro ⟨u,hr,hw⟩
    refine ⟨u,hr,design,?_,fun t ↦ (FiniteOrder.winner_iff (insert outside (menu t))
      (chosen t) (valid t) (fun i : K ↦ FiniteDecision.mean (lottery t i) u)).mpr (hw t)⟩
    intro t
    rw [outsideDesign t,RevealedChoice.mean_pure]

/-- RP1.10's same constrained equivalence for one common subjective
probability vector, rather than an objective option-wise design. The
strict consequence and available-anchor restrictions are unchanged. -/
theorem subjective_test {S C : Type*} [Fintype S] {M K : ℕ}
    (acts : Fin M → Fin K → S → C) (chosen : Fin M → Fin K)
    (known : C → C → Prop) (anchors : Set (C × ℝ)) (best worst : Option C) :
    (∃ (p : S → ℝ) (u : C → ℝ), FiniteDecision.Probability p ∧
      restrictions known anchors best worst u ∧
      ∀ m, (Choice.subjective_search acts p u m).event = some (0,chosen m)) ↔
    (∃ (p : S → ℝ) (u : C → ℝ), FiniteDecision.Probability p ∧
      restrictions known anchors best worst u ∧
      ∀ m j, (∑ s, p s * u (acts m j s)) ≤ ∑ s, p s * u (acts m (chosen m) s) ∧
        ((∑ s, p s * u (acts m j s)) = ∑ s, p s * u (acts m (chosen m) s) → chosen m ≤ j)) := by
  exact exists_congr fun p ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ Choice.subjective_table_test acts p u chosen
      (Choice.subjective_search acts p u)

/-- The subjective RP1.10 test with the declared menu, outside consequence
and priority. One common state probability is retained on both sides,
as are all consequence restrictions. Outside expectation is derived. -/
theorem subjective_outside_test {S C T K : Type*} [Fintype S] [LinearOrder K]
    (acts : T → K → S → C) (menu : T → Finset K) (outside : K)
    (outsideConsequence : C) (chosen : T → K)
    (valid : ∀ t, chosen t ∈ insert outside (menu t))
    (outsideAct : ∀ t s, acts t outside s = outsideConsequence)
    (known : C → C → Prop) (anchors : Set (C × ℝ)) (best worst : Option C) :
    (∃ (p : S → ℝ) (u : C → ℝ), FiniteDecision.Probability p ∧
      restrictions known anchors best worst u ∧
      (∀ t, (∑ s, p s * u (acts t outside s)) = u outsideConsequence) ∧
      ∀ t, letI : Nonempty {i // i ∈ insert outside (menu t)} := ⟨⟨_,valid t⟩⟩
        Quantal.winner (fun i : {i // i ∈ insert outside (menu t)} ↦
          ∑ s, p s * u (acts t i.val s)) = ⟨chosen t,valid t⟩) ↔
    (∃ (p : S → ℝ) (u : C → ℝ), FiniteDecision.Probability p ∧
      restrictions known anchors best worst u ∧
      ∀ t, (∀ j ∈ insert outside (menu t),
        (∑ s, p s * u (acts t j s)) ≤ ∑ s, p s * u (acts t (chosen t) s)) ∧
        (∀ j ∈ insert outside (menu t), j < chosen t →
          (∑ s, p s * u (acts t j s)) < ∑ s, p s * u (acts t (chosen t) s))) := by
  constructor
  · rintro ⟨p,u,hp,hr,_,hw⟩
    exact ⟨p,u,hp,hr,fun t ↦ (FiniteOrder.winner_iff (insert outside (menu t))
      (chosen t) (valid t) (fun i : K ↦ ∑ s, p s * u (acts t i s))).mp (hw t)⟩
  · rintro ⟨p,u,hp,hr,hw⟩
    refine ⟨p,u,hp,hr,?_,fun t ↦ (FiniteOrder.winner_iff (insert outside (menu t))
      (chosen t) (valid t) (fun i : K ↦ ∑ s, p s * u (acts t i s))).mpr (hw t)⟩
    intro t
    simp only [outsideAct,← Finset.sum_mul,hp.2,one_mul]

theorem mean_affine {C : Type*} [Fintype C] (u p : C → ℝ)
    (hp : FiniteDecision.Probability p) (a b : ℝ) :
    FiniteDecision.mean p (fun c ↦ a*u c+b) = a*FiniteDecision.mean p u+b := by
  simp only [FiniteDecision.mean,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp.2]
  rw [one_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Every positive affine change preserves every lottery comparison,
providing the converse freedom on the complete domain as well. -/
theorem affine_preserves {C : Type*} [Fintype C] (u p q : C → ℝ)
    (hp : FiniteDecision.Probability p) (hq : FiniteDecision.Probability q)
    (a b : ℝ) (ha : 0 < a) :
    FiniteDecision.mean p (fun c ↦ a*u c+b) ≤
      FiniteDecision.mean q (fun c ↦ a*u c+b) ↔
      FiniteDecision.mean p u ≤ FiniteDecision.mean q u := by
  rw [mean_affine u p hp a b,mean_affine u q hq a b,add_le_add_iff_right]
  exact mul_le_mul_iff_right₀ ha

/-- Every consequence's best/worst lottery calibration is derived from
the first representation on the complete objective-lottery domain. The
calibration is not supplied as a separate indifference premise. -/
theorem anchor_calibration {C : Type*} [Fintype C] (u : C → ℝ)
    (pref : (C → ℝ) → (C → ℝ) → Prop) (best worst : C)
    (reprU : ∀ p, FiniteDecision.Probability p → ∀ q, FiniteDecision.Probability q →
      (pref p q ↔ FiniteDecision.mean p u ≤ FiniteDecision.mean q u))
    (bounds : ∀ c, u worst ≤ u c ∧ u c ≤ u best) (gap : u worst < u best) :
    ∃ p : C → ℝ, (∀ c, p c ∈ Icc (0 : ℝ) 1) ∧ ∀ c,
      pref (RevealedChoice.pureLottery c) (RevealedChoice.anchorLottery best worst (p c)) ∧
      pref (RevealedChoice.anchorLottery best worst (p c)) (RevealedChoice.pureLottery c) := by
  let p := fun c ↦ (u c - u worst) / (u best - u worst)
  have hp (c) : p c ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr (bounds c).1) (sub_pos.mpr gap).le,
      (div_le_one (sub_pos.mpr gap)).mpr (by linarith [(bounds c).2])⟩
  refine ⟨p,hp,fun c ↦ ?_⟩
  have he : u c = p c * u best + (1-p c) * u worst := by
    dsimp [p]
    field_simp [(sub_pos.mpr gap).ne']
    ring
  constructor
  · apply (reprU _ (RevealedChoice.pure_probability c) _
      (RevealedChoice.anchor_probability best worst (p c) (hp c))).mpr
    simpa only [RevealedChoice.mean_pure,RevealedChoice.mean_anchor] using he.le
  · apply (reprU _ (RevealedChoice.anchor_probability best worst (p c) (hp c)) _
      (RevealedChoice.pure_probability c)).mpr
    simpa only [RevealedChoice.mean_pure,RevealedChoice.mean_anchor] using he.ge

/-- 08.28: two expected-utility representations of the same complete
lottery preference have exactly positive-affine utility freedom. Finite
consequence extrema are chosen from nonconstancy, and the per-consequence
anchor calibration is proved above from the complete domain. -/
theorem affine_uniqueness {C : Type*} [Fintype C] (u v : C → ℝ)
    (pref : (C → ℝ) → (C → ℝ) → Prop)
    (reprU : ∀ p, FiniteDecision.Probability p → ∀ q, FiniteDecision.Probability q →
      (pref p q ↔ FiniteDecision.mean p u ≤ FiniteDecision.mean q u))
    (reprV : ∀ p, FiniteDecision.Probability p → ∀ q, FiniteDecision.Probability q →
      (pref p q ↔ FiniteDecision.mean p v ≤ FiniteDecision.mean q v))
    (nonconstant : ∃ c d, u c < u d) :
    ∃ a b : ℝ, 0 < a ∧ ∀ c, v c = a * u c + b := by
  obtain ⟨c,d,hcd⟩ := nonconstant
  have hn : (Finset.univ : Finset C).Nonempty := ⟨c,Finset.mem_univ c⟩
  obtain ⟨best,_,hb⟩ := Finset.exists_max_image Finset.univ u hn
  obtain ⟨worst,_,hw⟩ := Finset.exists_min_image Finset.univ u hn
  have bounds (i) : u worst ≤ u i ∧ u i ≤ u best :=
    ⟨hw i (Finset.mem_univ i),hb i (Finset.mem_univ i)⟩
  have gap : u worst < u best := (bounds c).1.trans_lt (hcd.trans_le (bounds d).2)
  obtain ⟨p,hp,hi⟩ := anchor_calibration u pref best worst reprU bounds gap
  apply RevealedChoice.vnm_uniqueness u v pref best worst reprU reprV _ p hp hi
  intro h
  have hle := (reprU _ (RevealedChoice.pure_probability best) _
    (RevealedChoice.pure_probability worst)).mp h
  exact (not_le_of_gt gap) (by simpa only [RevealedChoice.mean_pure] using hle)

/-- Positive affine transformations are exactly the freedom in a
nonconstant complete objective-lottery ordering. This contains both the
derived anchor calibration necessity and the comparison converse. -/
theorem affine_characterization {C : Type*} [Fintype C] (u v : C → ℝ)
    (nonconstant : ∃ c d, u c < u d) :
    (∀ p, FiniteDecision.Probability p → ∀ q, FiniteDecision.Probability q →
      (FiniteDecision.mean p u ≤ FiniteDecision.mean q u ↔
        FiniteDecision.mean p v ≤ FiniteDecision.mean q v)) ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ c, v c = a*u c+b := by
  constructor
  · intro h
    exact affine_uniqueness u v (fun p q ↦ FiniteDecision.mean p u ≤ FiniteDecision.mean q u)
      (fun _ _ _ _ ↦ Iff.rfl) h nonconstant
  · rintro ⟨a,b,ha,hv⟩ p hp q hq
    have he : v = fun c ↦ a*u c+b := funext hv
    rw [he]
    exact (affine_preserves u p q hp hq a b ha).symm

end
end MindFormal.LotteryRepresentation
