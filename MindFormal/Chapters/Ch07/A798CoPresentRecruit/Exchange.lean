import MindFormal.Example.A699Shared.QuietPermutation

set_option linter.style.header false

/-! 10.16's symmetric obstruction. Under any calendar that presents unused
candidates equally, the complete native law of the CT1 mind from its plain
start is unchanged by exchanging two candidates (every relation index, value
and original source exchanged together, learning continuing throughout), so
no candidate is privileged as the unique recruit. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried A699Shared ContentPermutation
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The candidates a read names in one complete window. -/
def recruitedSet (K : Finset (Fin N))
    (R : C(HorizonTime H, MindState (Fin N) 1 Unit Unit) → Fin N → Prop)
    (w : C(HorizonTime H, MindState (Fin N) 1 Unit Unit)) : Set (Fin N) :=
  {h | h ∈ K ∧ R w h}

theorem swap_preimage_recruited {K : Finset (Fin N)} {a b : Fin N} (ha : a ∈ K) (hb : b ∈ K)
    (R : C(HorizonTime H, MindState (Fin N) 1 Unit Unit) → Fin N → Prop)
    (w : C(HorizonTime H, MindState (Fin N) 1 Unit Unit)) :
    {h | h ∈ K ∧ R w (Equiv.swap a b h)} = Equiv.swap a b ⁻¹' recruitedSet K R w := by
  ext h
  simp only [recruitedSet, mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨hK, hR⟩
    refine ⟨?_, hR⟩
    rcases eq_or_ne h a with rfl | hha
    · simpa using hb
    rcases eq_or_ne h b with rfl | hhb
    · simpa using ha
    rwa [Equiv.swap_apply_of_ne_of_ne hha hhb]
  · rintro ⟨hK, hR⟩
    refine ⟨?_, hR⟩
    rcases eq_or_ne h a with rfl | hha
    · exact ha
    rcases eq_or_ne h b with rfl | hhb
    · exact hb
    rwa [Equiv.swap_apply_of_ne_of_ne hha hhb] at hK

/-- Exchangeable unused candidates: under any calendar that presents the
candidates equally and any read that relabels with them, each candidate is
equally likely to be the unique recruit, the events are disjoint, and each has
chance at most one over their number. -/
theorem exchangeable_recruit (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (C : Calendar N) (K : Finset (Fin N))
    (hsym : ∀ t ∈ Icc (0 : ℝ) H, ∀ a ∈ K, ∀ b ∈ K, C.input t a = C.input t b)
    (R : C(HorizonTime H, MindState (Fin N) 1 Unit Unit) → Fin N → Prop)
    (hR : ∀ a ∈ K, ∀ b ∈ K, ∀ w h,
      R (permutePhysicalPath (Equiv.swap a b) w) h ↔ R w (Equiv.swap a b h))
    (hmeas : ∀ a, MeasurableSet {w | recruitedSet K R w = {a}}) :
    let W := stateWindow (C.experiment (by omega) P e he G hG H) 0 H
    (∀ a ∈ K, ∀ b ∈ K, G.μ.real {ω | recruitedSet K R (W ω) = {a}} =
        G.μ.real {ω | recruitedSet K R (W ω) = {b}}) ∧
      (∀ a b, a ≠ b → Disjoint {ω | recruitedSet K R (W ω) = {a}}
        {ω | recruitedSet K R (W ω) = {b}}) ∧
      ∀ a ∈ K, G.μ.real {ω | recruitedSet K R (W ω) = {a}} ≤ 1 / K.card := by
  intro W
  let := G.probability
  have hWm : Measurable W := stateWindow_measurable _ 0 H
  have heq : ∀ a ∈ K, ∀ b ∈ K, G.μ.real {ω | recruitedSet K R (W ω) = {a}} =
      G.μ.real {ω | recruitedSet K R (W ω) = {b}} := by
    intro a ha b hb
    let p := Equiv.swap a b
    have hu : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, C.input t i = C.input t (p i) := by
      intro t ht i
      rcases eq_or_ne i a with rfl | hia
      · rw [Equiv.swap_apply_left]; exact hsym t ht i ha b hb
      rcases eq_or_ne i b with rfl | hib
      · rw [Equiv.swap_apply_right]; exact hsym t ht i hb a ha
      rw [Equiv.swap_apply_of_ne_of_ne hia hib]
    have hid := native_calendar_permutation C C P p he G hG H hu
    have hm := hid.measure_mem_eq (hmeas a)
    have hset : (fun ω ↦ permutePhysicalPath p
        (stateWindow (C.experiment (by omega) P e he G hG H) 0 H ω)) ⁻¹'
          {w | recruitedSet K R w = {a}} = {ω | recruitedSet K R (W ω) = {b}} := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq]
      have hrs : recruitedSet K R (permutePhysicalPath p (W ω)) =
          p ⁻¹' recruitedSet K R (W ω) := by
        rw [← swap_preimage_recruited ha hb R (W ω)]
        ext h
        exact and_congr_right (fun _ ↦ hR a ha b hb (W ω) h)
      change recruitedSet K R (permutePhysicalPath p (W ω)) = {a} ↔ _
      rw [hrs, Set.preimage_eq_iff_eq_image p.bijective, Set.image_singleton,
        Equiv.swap_apply_left]
    rw [hset] at hm
    change G.μ {ω | recruitedSet K R (W ω) = {b}} = G.μ (W ⁻¹' {w | recruitedSet K R w = {a}})
      at hm
    simp only [Measure.real]
    rw [hm]
    rfl
  have hdisj : ∀ a b, a ≠ b → Disjoint {ω | recruitedSet K R (W ω) = {a}}
      {ω | recruitedSet K R (W ω) = {b}} := by
    intro a b hab
    rw [Set.disjoint_left]
    intro ω ha hb
    simp only [mem_ofPred_eq] at ha hb
    exact hab (Set.singleton_eq_singleton_iff.mp (ha.symm.trans hb))
  refine ⟨heq, hdisj, fun a ha ↦ ?_⟩
  have hsum := measureReal_biUnion_finset (μ := G.μ) (s := K)
    (f := fun c ↦ {ω | recruitedSet K R (W ω) = {c}})
    (fun c _ d _ hcd ↦ hdisj c d hcd) (fun c _ ↦ hWm (hmeas c))
  have hall : ∑ c ∈ K, G.μ.real {ω | recruitedSet K R (W ω) = {c}} =
      K.card * G.μ.real {ω | recruitedSet K R (W ω) = {a}} := by
    rw [Finset.sum_congr rfl (fun c hc ↦ heq c hc a ha), Finset.sum_const, nsmul_eq_mul]
  have hle : G.μ.real (⋃ c ∈ K, {ω | recruitedSet K R (W ω) = {c}}) ≤ 1 :=
    measureReal_le_one
  have hcard : (0 : ℝ) < K.card := by exact_mod_cast Finset.card_pos.mpr ⟨a, ha⟩
  rw [le_div_iff₀ hcard, mul_comm]
  rw [hsum, hall] at hle
  exact hle

/-- A recruited candidate: at the end of the window it has a link of at least
l to and from every member. -/
def linkRead (H : ℝ≥0) (M : Finset (Fin N)) (l : ℝ)
    (w : C(HorizonTime H, MindState (Fin N) 1 Unit Unit)) (h : Fin N) : Prop :=
  ∀ j ∈ M, l ≤ mindRelation (w ⟨H, H.coe_nonneg, le_rfl⟩) h j ∧
    l ≤ mindRelation (w ⟨H, H.coe_nonneg, le_rfl⟩) j h

theorem linkRead_swap (H : ℝ≥0) {M K : Finset (Fin N)} (hMK : Disjoint M K) (l : ℝ)
    {a b : Fin N} (ha : a ∈ K) (hb : b ∈ K)
    (w : C(HorizonTime H, MindState (Fin N) 1 Unit Unit)) (h : Fin N) :
    linkRead H M l (permutePhysicalPath (Equiv.swap a b) w) h ↔
      linkRead H M l w (Equiv.swap a b h) := by
  have hfix : ∀ j ∈ M, Equiv.swap a b j = j := fun j hj ↦
    Equiv.swap_apply_of_ne_of_ne (fun e ↦ Finset.disjoint_left.mp hMK hj (e ▸ ha))
      (fun e ↦ Finset.disjoint_left.mp hMK hj (e ▸ hb))
  unfold linkRead
  apply forall₂_congr
  intro j hj
  change l ≤ mindRelation (w _) (Equiv.swap a b h) (Equiv.swap a b j) ∧
      l ≤ mindRelation (w _) (Equiv.swap a b j) (Equiv.swap a b h) ↔ _
  rw [hfix j hj]

theorem linkRead_measurable (H : ℝ≥0) (M : Finset (Fin N)) (l : ℝ) (h : Fin N) :
    MeasurableSet {w : C(HorizonTime H, MindState (Fin N) 1 Unit Unit) | linkRead H M l w h} := by
  have hev : Measurable (fun w : C(HorizonTime H, MindState (Fin N) 1 Unit Unit) ↦
      w ⟨H, H.coe_nonneg, le_rfl⟩) :=
    ContinuousMap.measurable_iff_eval.mp measurable_id _
  have hc (c : CoordinateIndex (Fin N) 1 Unit Unit) :
      Measurable (fun w : C(HorizonTime H, MindState (Fin N) 1 Unit Unit) ↦
        w ⟨H, H.coe_nonneg, le_rfl⟩ c) := (measurable_pi_apply c).comp hev
  have heq : {w : C(HorizonTime H, MindState (Fin N) 1 Unit Unit) | linkRead H M l w h} =
      ⋂ j ∈ M, ({w | l ≤ w ⟨H, H.coe_nonneg, le_rfl⟩ (.inl (h, j))} ∩
        {w | l ≤ w ⟨H, H.coe_nonneg, le_rfl⟩ (.inl (j, h))}) := by
    ext w
    simp only [linkRead, mindRelation, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  rw [heq]
  exact MeasurableSet.biInter M.countable_toSet fun j _ ↦
    (measurableSet_le measurable_const (hc _)).inter (measurableSet_le measurable_const (hc _))

theorem recruited_measurable {H : ℝ} (K : Finset (Fin N))
    (R : C(HorizonTime H, MindState (Fin N) 1 Unit Unit) → Fin N → Prop)
    (hR : ∀ h, MeasurableSet {w | R w h}) (a : Fin N) :
    MeasurableSet {w | recruitedSet K R w = {a}} := by
  have heq : {w | recruitedSet K R w = {a}} =
      ⋂ h, {w | (h ∈ K ∧ R w h) ↔ h = a} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, Set.ext_iff, recruitedSet, mem_singleton_iff]
  rw [heq]
  refine MeasurableSet.iInter fun h ↦ ?_
  rcases eq_or_ne h a with rfl | hha
  · by_cases hK : h ∈ K
    · convert hR h using 1
      ext w
      simp [hK]
    · convert MeasurableSet.empty using 1
      ext w
      simp [hK]
  · by_cases hK : h ∈ K
    · convert (hR h).compl using 1
      ext w
      simp [hK, hha]
    · convert MeasurableSet.univ (α := C(HorizonTime H, MindState (Fin N) 1 Unit Unit)) using 1
      ext w
      simp [hK, hha]

/-- The symmetric obstruction for the concrete recruitment read: a candidate is
recruited when it ends the window linked both ways at level l to every member;
members are presented as the calendar says and are never candidates. -/
theorem exchangeable_link_recruit (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (C : Calendar N) (M K : Finset (Fin N)) (hMK : Disjoint M K) (l : ℝ)
    (hsym : ∀ t ∈ Icc (0 : ℝ) H, ∀ a ∈ K, ∀ b ∈ K, C.input t a = C.input t b) :
    let W := stateWindow (C.experiment (by omega) P e he G hG H) 0 H
    (∀ a ∈ K, ∀ b ∈ K, G.μ.real {ω | recruitedSet K (linkRead H M l) (W ω) = {a}} =
        G.μ.real {ω | recruitedSet K (linkRead H M l) (W ω) = {b}}) ∧
      (∀ a b, a ≠ b → Disjoint {ω | recruitedSet K (linkRead H M l) (W ω) = {a}}
        {ω | recruitedSet K (linkRead H M l) (W ω) = {b}}) ∧
      ∀ a ∈ K, G.μ.real {ω | recruitedSet K (linkRead H M l) (W ω) = {a}} ≤ 1 / K.card :=
  exchangeable_recruit P he G hG H C K hsym (linkRead H M l)
    (fun _ ha _ hb w h ↦ linkRead_swap H hMK l ha hb w h)
    (recruited_measurable K _ (linkRead_measurable H M l))

end
end MindFormal.A798CoPresentRecruit
