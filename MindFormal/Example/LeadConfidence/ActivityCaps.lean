import MindFormal.Example.LeadConfidence.PreAnswer
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The source activity and D4 trace box before the actual first slot.
Only nonanswer innovations pay a full excursion; the large common answer
noise is retained and controlled by native prequalification instead. -/
theorem decision_activity_trace_bounds (G : PhysicalGlobalData N n T Λ)
    (H U : ℝ≥0)
    (hstop : (U:ℝ) ≤ ((G.native H false).search 0).event.elim (H:ℝ) Prod.fst)
    (fav riv : Fin N) {a X Xr : ℝ} (hax : a ≤ X) (hxr : X ≤ Xr)
    (read : ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ G.reads.guards false (G.realPath t) i ↔ a ≤ mindActivity (G.state t) i)
    (start : ∀ i ∈ ({fav,riv}:Set (Fin N)), mindActivity (G.state 0) i < a)
    (rstart : ∀ i l, mindTrace (G.state 0) i l ≤ Xr)
    (b : Fin N → ℝ)
    (noise : ∀ t ≤ U, ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → |G.driver t (.inr (.inl i))| ≤ b i)
    (cap : ∀ i, i ∉ ({fav,riv}:Set (Fin N)) →
      max (mindActivity (G.state 0) i) (1-G.data.activity.g)+2*b i ≤ X) :
    ∀ t ∈ Icc (0:ℝ) U,
      (∀ i, mindActivity (G.state t) i ∈ Icc (0:ℝ) X) ∧
      (∀ i l, mindTrace (G.state t) i l ∈ Icc (0:ℝ) Xr) := by
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) U) (i : Fin N) : mindActivity (G.state t) i ≤ X := by
    by_cases hi : i ∈ ({fav,riv}:Set (Fin N))
    · have hh := native_prequalification ((G.native H false).search 0) i
        (fun s ↦ mindActivity (G.state s) i)
        (by change ContinuousOn (fun s ↦ G.state s (.inr (.inl i))) _; fun_prop)
        (fun s hs ↦ read s (by rwa [(G.native H false).initial_release] at hs) i hi)
        (by rw [(G.native H false).initial_release]; exact start i hi) t
        ⟨by rw [(G.native H false).initial_release]; exact ht.1,ht.2.trans hstop⟩
      exact hh.trans hax
    · have hnoise : ∀ s ∈ Icc (0:ℝ) U, |G.driver s.toNNReal (.inr (.inl i))| ≤ b i :=
        fun s hs ↦ noise s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) i hi
      have hh := (abs_le.mp (G.activity_near_targetConv i hnoise t ht)).2
      have hv := G.targetConv_le i ht.1
      have hc := cap i hi
      linarith
  intro t ht
  refine ⟨fun i ↦ ⟨(G.realPath t).property.1 i,hx t ht i⟩,fun i l ↦ ?_⟩
  exact ⟨(G.realPath t).property.2 i l,G.trace_le ht.1 hxr rstart
    (fun s hs j ↦ hx s ⟨hs.1,hs.2.trans ht.2⟩ j) i l⟩

end
end MindFormal.LeadConfidence
