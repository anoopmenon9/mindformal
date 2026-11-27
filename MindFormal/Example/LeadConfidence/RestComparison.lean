import MindFormal.Example.LeadConfidence.NativeRace
import MindFormal.Run.RestartedActivity
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- OC1.6 is restricted to the named zero-innovation, held-target reference.
Its finite native event and the rival's value at that event are derived. -/
theorem rest_native_lead (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (fav riv : Fin N)
    {a b q : ℝ} (hq : 0<q) (hqa : q<a) (hb : 0 ≤ b) (hba : b<a)
    (hH : passageTime G.data.activity.ν a 0 q ≤ H)
    (read : ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ G.reads.guards false (G.realPath t) i ↔ q ≤ mindActivity (G.state t) i)
    (start : mindActivity (G.state 0) fav=0 ∧ mindActivity (G.state 0) riv=0)
    (held : ∀ t ∈ Icc (0:ℝ) H,
      G.target fav t=a ∧ G.target riv t=b ∧
      G.driver t.toNNReal (.inr (.inl fav))=0 ∧ G.driver t.toNNReal (.inr (.inl riv))=0 ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → G.reads.guards false (G.realPath t) i<0) :
    ∃ r ∈ Icc (0:ℝ) H,
      ((G.native H false).search 0).event=some (r,fav) ∧
      r=passageTime G.data.activity.ν a 0 q ∧
      mindActivity (G.state r) fav-mindActivity (G.state r) riv=q*(1-b/a) := by
  let r := passageTime G.data.activity.ν a 0 q
  have hr : 0<r := passageTime_pos G.data.activity.ν_pos hq hqa
  have ha : 0<a := hq.trans hqa
  have paths (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
      mindActivity (G.state t) fav=referenceActivity G.data.activity.ν a 0 t ∧
      mindActivity (G.state t) riv=referenceActivity G.data.activity.ν b 0 t := by
    have hf := G.activity_from_bounds fav (a := 0) (b := 0) le_rfl ht.1 ha.le ha.le le_rfl le_rfl
      (fun s hs ↦ by rw [(held s ⟨hs.1.le,hs.2.trans ht.2⟩).1]; exact ⟨le_rfl,le_rfl⟩)
      (fun s hs ↦ by rw [(held s ⟨hs.1,hs.2.trans ht.2⟩).2.2.1 ]; simp [G.driver_zero])
    have hv := G.activity_from_bounds riv (a := 0) (b := 0) le_rfl ht.1 hb hb le_rfl le_rfl
      (fun s hs ↦ by rw [(held s ⟨hs.1.le,hs.2.trans ht.2⟩).2.1]; exact ⟨le_rfl,le_rfl⟩)
      (fun s hs ↦ by rw [(held s ⟨hs.1,hs.2.trans ht.2⟩).2.2.2.1 ]; simp [G.driver_zero])
    simp only [start.1,start.2,sub_zero,mul_zero,add_zero] at hf hv
    exact ⟨le_antisymm hf.2 hf.1,le_antisymm hv.2 hv.1⟩
  have ratio (t : ℝ) : referenceActivity G.data.activity.ν b 0 t=
      (b/a)*referenceActivity G.data.activity.ν a 0 t := by
    unfold referenceActivity
    field_simp
    ring
  have hit : mindActivity (G.state r) fav=q := by
    rw [(paths r ⟨hr.le,hH⟩).1]
    exact referenceActivity_at_passage G.data.activity.ν_pos hq hqa
  have rival (t : ℝ) (ht : t ∈ Icc (0:ℝ) r) : mindActivity (G.state t) riv<q := by
    rw [(paths t ⟨ht.1,ht.2.trans hH⟩).2,ratio]
    have href : referenceActivity G.data.activity.ν a 0 t ≤ q := by
      rw [← referenceActivity_at_passage G.data.activity.ν_pos hq hqa]
      exact (referenceActivity_strictMono G.data.activity.ν_pos ha).monotone ht.2
    have hbdiv : b/a<1 := (div_lt_one ha).mpr hba
    exact (mul_le_mul_of_nonneg_left href (div_nonneg hb ha.le)).trans_lt
      (by nlinarith)
  obtain ⟨t,ht,he⟩ := native_first_certificate ((G.native H false).search 0) fav
    (L := r) (U := r) (by rw [(G.native H false).initial_release]; exact hr.le) hH
    (fun s hs hsr i ↦ by
      rw [(G.native H false).initial_release] at hs
      by_cases hi : i ∈ ({fav,riv}:Set (Fin N))
      · apply lt_of_not_ge
        intro hq'
        have hx := (read s ⟨hs,hsr.le.trans hH⟩ i hi).mp hq'
        rcases (show i=fav ∨ i=riv by simpa using hi) with rfl | rfl
        · rw [(paths s ⟨hs,hsr.le.trans hH⟩).1] at hx
          exact (not_le_of_gt hsr) ((qualification_iff G.data.activity.ν_pos hq hqa).mp hx)
        · exact (not_le_of_gt (rival s ⟨hs,hsr.le⟩)) hx
      · exact (held s ⟨hs,hsr.le.trans hH⟩).2.2.2.2 i hi)
    ((read r ⟨hr.le,hH⟩ fav (by simp)).mpr hit.ge)
    (fun s hs i hi hqi ↦ by
      have heq : s=r := le_antisymm hs.2 hs.1
      subst s
      by_cases hir : i=riv
      · subst i
        exfalso
        exact (not_le_of_gt (rival r ⟨hr.le,le_rfl⟩)) ((read r ⟨hr.le,hH⟩ riv (by simp)).mp hqi)
      · exfalso
        exact (not_le_of_gt ((held r ⟨hr.le,hH⟩).2.2.2.2 i (by simp [hi,hir]))) hqi)
  have ht' : t=r := le_antisymm ht.2 ht.1
  subst t
  refine ⟨r,⟨hr.le,hH⟩,he,rfl,?_⟩
  rw [hit,(paths r ⟨hr.le,hH⟩).2,ratio,referenceActivity_at_passage G.data.activity.ν_pos hq hqa]
  ring

end
end MindFormal.LeadConfidence
