import MindFormal.Tools.GroupsWorld.FloorPaths
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-! A normal floor push is the minimal one. A continuous push that starts at
zero, never decreases, keeps the pushed coordinate nonnegative and moves only
while that coordinate touches zero is, on `[0,t]`, the running negative-part
supremum of the free path: the explicit Skorokhod regulator. -/

namespace MindFormal.A914PrimitiveLaw
noncomputable section
open Set Filter GroupsWorld
open scoped NNReal Topology

variable {I : Type*}

theorem horizon_eq_point {T : ℝ≥0} (s : HorizonTime (T : ℝ)) :
    s = horizonPoint T (Real.toNNReal s) := by
  apply Subtype.ext
  have h1 : Real.toNNReal (s : ℝ) ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ s.property.1]
    exact s.property.2
  simp only [horizonPoint, min_eq_left h1, Real.coe_toNNReal _ s.property.1]

theorem horizonPoint_le {T t : ℝ≥0} (htT : t ≤ T) {s : HorizonTime (T : ℝ)}
    (hs : s ≤ horizonPoint T t) : Real.toNNReal s ≤ t := by
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ s.property.1]
  have h : (s : ℝ) ≤ (horizonPoint T t : ℝ) := hs
  simpa only [horizonPoint, min_eq_left htT] using h

/-- **The floor push is the only normal push.** -/
theorem floorPush_eq_of_normal (T : ℝ≥0) (mask : I → Bool) {p : ℝ≥0 → I → ℝ}
    (hp : Continuous p) {i : I} (hi : mask i = true) {l : ℝ≥0 → ℝ} (hl : Continuous l)
    {t : ℝ≥0} (htT : t ≤ T) (h0 : l 0 = 0)
    (hmono : ∀ s s', s ≤ s' → s' ≤ t → l s ≤ l s')
    (hnn : ∀ s ≤ t, 0 ≤ p s i + l s)
    (hflat : ∀ s s', s ≤ s' → s' ≤ t → (∀ v ∈ Icc s s', 0 < p v i + l v) → l s = l s') :
    floorPush T mask p t i = l t := by
  classical
  have hpush : floorPush T mask p t i =
      floorRegulator (pathCoordinate (toHorizon T p hp) i) (horizonPoint T t) := by
    simp only [floorPush, dite_eq_left hp, ite_eq_left hi]
  rw [hpush]
  set f := pathCoordinate (toHorizon T p hp) i
  have hf : ∀ s : ℝ≥0, s ≤ T → f (horizonPoint T s) = p s i := by
    intro s hs
    change toHorizon T p hp (horizonPoint T s) i = p s i
    rw [toHorizon_horizonPoint, min_eq_left hs]
  have hlt : 0 ≤ l t := h0 ▸ hmono 0 t zero_le le_rfl
  apply le_antisymm
  · apply floorRegulator_le f _ hlt
    intro s hs
    have hst := horizonPoint_le htT hs
    rw [horizon_eq_point s, hf _ (hst.trans htT)]
    have := hnn _ hst
    have := hmono _ t hst le_rfl
    linarith
  · by_cases hz : ∃ s ≤ t, p s i + l s = 0
    · let S : Set ℝ≥0 := {s | s ≤ t ∧ p s i + l s = 0}
      have hS : S.Nonempty := by
        obtain ⟨s, hs, h⟩ := hz
        exact ⟨s, hs, h⟩
      have hbdd : BddAbove S := ⟨t, fun s hs ↦ hs.1⟩
      have hclosed : IsClosed S :=
        (isClosed_le continuous_id continuous_const).inter
          (isClosed_eq (((continuous_apply i).comp hp).add hl) continuous_const)
      set m := sSup S
      have hm : m ∈ S := hclosed.csSup_mem hS hbdd
      have hlm : l m = -(p m i) := by linarith [hm.2]
      have hge := floorRegulator_ge f (horizonPoint T m) (horizonPoint T t)
        (show horizonPoint T m ≤ horizonPoint T t from min_le_min_right T hm.1)
      rw [hf m (hm.1.trans htT)] at hge
      have hkey : l t = l m := by
        rcases eq_or_lt_of_le hm.1 with heq | hlt'
        · rw [heq]
        · -- after the last contact the push is flat
          have hafter : ∀ s', m < s' → s' ≤ t → l s' = l t := by
            intro s' hms hs't
            apply hflat s' t hs't le_rfl
            intro v hv
            rcases (hnn v hv.2).lt_or_eq with h | h
            · exact h
            · exact absurd (le_csSup hbdd ⟨hv.2, h.symm⟩) (not_le.mpr (hms.trans_le hv.1))
          have hcl : IsClosed {s : ℝ≥0 | l s = l t} := isClosed_eq hl continuous_const
          have hsub : Ioc m t ⊆ {s : ℝ≥0 | l s = l t} := fun s hs ↦ hafter s hs.1 hs.2
          have hmem : m ∈ closure (Ioc m t) := by
            rw [closure_Ioc hlt'.ne]
            exact ⟨le_rfl, hm.1⟩
          exact (hcl.closure_subset_iff.mpr hsub hmem).symm
      rw [hkey, hlm]
      exact (le_max_left _ _).trans hge
    · push Not at hz
      have hall : ∀ v ∈ Icc (0 : ℝ≥0) t, 0 < p v i + l v :=
        fun v hv ↦ lt_of_le_of_ne (hnn v hv.2) (Ne.symm (hz v hv.2))
      have h0t := hflat 0 t zero_le le_rfl hall
      rw [← h0t, h0]
      exact (floorReflection_nonnegative f _).1

end
end MindFormal.A914PrimitiveLaw
