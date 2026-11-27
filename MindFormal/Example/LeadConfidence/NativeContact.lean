import MindFormal.Run.SupportRecords
import MindFormal.Equations.NativeCompletion
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- At the actual first native answer, common activity qualification gives
contact with the bar and leaves the rival below it. Every other output is
excluded by its actual guard, and the actual initial release is used. -/
theorem native_pair_contact (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (fav riv : Fin N) (a : ℝ) {t : ℝ} {w : Fin N}
    (read : ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ G.reads.guards false (G.realPath t) i ↔ a ≤ mindActivity (G.state t) i)
    (others : ∀ s ∈ Icc (0:ℝ) t, ∀ i, i ∉ ({fav,riv}:Set (Fin N)) →
      G.reads.guards false (G.realPath s) i < 0)
    (start : ∀ i ∈ ({fav,riv}:Set (Fin N)), mindActivity (G.state 0) i < a)
    (event : ((G.native H false).search 0).event=some (t,w)) :
    w ∈ ({fav,riv}:Set (Fin N)) ∧ mindActivity (G.state t) w=a ∧
      ∀ i ∈ ({fav,riv}:Set (Fin N)), mindActivity (G.state t) i ≤ a := by
  let S := (G.native H false).search 0
  have hat := S.attained t w event
  rw [(G.native H false).initial_release] at hat
  have hpair : w ∈ ({fav,riv}:Set (Fin N)) := by
    by_contra hn
    exact not_le_of_gt (others t ⟨hat.1,le_rfl⟩ w hn) hat.2.2
  have contact (i : Fin N) (hi : i ∈ ({fav,riv}:Set (Fin N)))
      (ha : a ≤ mindActivity (G.state t) i) : mindActivity (G.state t) i=a := by
    have h := firstContact_eq_zero hat.1
      (G := fun s ↦ mindActivity (G.state s) i-a)
      (by change ContinuousOn (fun s ↦ G.state s (.inr (.inl i))-a) _; fun_prop)
      (sub_neg.mpr (start i hi)) (sub_nonneg.mpr ha) (fun s hs hst ↦ ?_)
    · exact sub_eq_zero.mp h
    · have hn := S.earliest t w event s (by rwa [(G.native H false).initial_release]) hst i
      exact sub_neg.mpr (lt_of_not_ge fun hh ↦ not_le_of_gt hn ((read s ⟨hs,hst.le.trans hat.2.1⟩ i hi).mpr hh))
  refine ⟨hpair,contact w hpair ((read t ⟨hat.1,hat.2.1⟩ w hpair).mp hat.2.2),fun i hi ↦ ?_⟩
  by_cases hh : a ≤ mindActivity (G.state t) i
  · exact (contact i hi hh).le
  · exact (not_le.mp hh).le

/-- The native lead reads the magnitude of correct-minus-wrong activation;
its sign distinguishes the winner except for the explicitly retained tie. -/
theorem native_lead_faces {xf xr a : ℝ} (contact : xf=a ∨ xr=a)
    (hf : xf ≤ a) (hr : xr ≤ a) :
    max xf xr=a ∧ max xf xr-min xf xr=|xf-xr| ∧
      (xf=a → xf-xr≥0) ∧ (xr=a → xf-xr≤0) := by
  refine ⟨?_,(by simpa only [abs_sub_comm] using max_sub_min_eq_abs xf xr),?_,?_⟩
  · rcases contact with he | he
    · rw [he,max_eq_left hr]
    · rw [he,max_eq_right hf]
  · intro he; linarith
  · intro he; linarith

end
end MindFormal.LeadConfidence
