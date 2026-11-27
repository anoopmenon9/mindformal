import MindFormal.Example.LeadConfidence.StoppedBox
import MindFormal.Example.LeadConfidence.ActivityCaps
import MindFormal.Example.LeadConfidence.Clock
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal
open ItoFiltration
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

abbrev WriterIndex (N n : ℕ) (T : Type*) := (Fin N×Fin N) ⊕ (Fin N×Fin n×T)

def writerCoord : WriterIndex N n T → CoordinateIndex (Fin N) n T Λ :=
  Sum.elim Sum.inl (fun c ↦ .inr (.inr (.inl c)))

def writerCap (W v : ℝ) : WriterIndex N n T → ℝ := Sum.elim (fun _ ↦ W) (fun _ ↦ v)

/-- OC1.13 closes the full relation/value box before the first actual native
slot. Activities and traces are derived from native qualification and only
the nonanswer innovations; the retained answer contrast is never priced as
small. Coefficient bounds are verified on the box, not on the unknown path. -/
theorem decision_box_closure {Ω : Type*} (G : Ω → PhysicalGlobalData N n T Λ)
    (ω : Ω) (H : ℝ≥0) (fav riv : Fin N) {a X Xr W v : ℝ}
    (hax : a≤X) (hxr : X≤Xr)
    (F b : WriterIndex N n T → ℝ) (bx : Fin N → ℝ)
    (hF : ∀ c, 0≤F c) (hb : ∀ c, 0≤b c)
    (read : ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ (G ω).reads.guards false ((G ω).realPath t) i ↔ a ≤ mindActivity ((G ω).state t) i)
    (start : ∀ i ∈ ({fav,riv}:Set (Fin N)), mindActivity ((G ω).state 0) i<a)
    (rstart : ∀ i l, mindTrace ((G ω).state 0) i l≤Xr)
    (xcap : ∀ i, i ∉ ({fav,riv}:Set (Fin N)) →
      max (mindActivity ((G ω).state 0) i) (1-(G ω).data.activity.g)+2*bx i≤X)
    (coeff : ∀ t≤H, ∀ s, InCorridorBox 0 X Xr W v s → ∀ c,
      |assembledDrift (G ω).data ((G ω).input t) ((G ω).pulse t) s (writerCoord c)|≤F c)
    (noise : ∀ (t : ℝ≥0), t≤H → (t:WithTop ℝ≥0)≤(G ω).hitTime false 0 →
      (t:WithTop ℝ≥0)≤writerExit G writerCoord (writerCap W v) ω →
      (∀ c, |(G ω).driver t (writerCoord c)|≤b c) ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → |(G ω).driver t (.inr (.inl i))|≤bx i)
    (close : ∀ c, |(G ω).state 0 (writerCoord c)|+F c*H+b c<writerCap W v c) :
    let U := stopTime ((G ω).hitTime false 0) H
    (U:WithTop ℝ≥0)<writerExit G writerCoord (writerCap W v) ω ∧
      ∀ t≤U, InCorridorBox 0 X Xr W v ((G ω).state t) ∧
        ∀ c, |(G ω).state t (writerCoord c)-(G ω).state 0 (writerCoord c)|≤F c*t+b c := by
  let U := stopTime ((G ω).hitTime false 0) H
  have hUH : U≤H := WithTop.coe_le_coe.mp (by rw [coe_stopTime]; exact min_le_left _ _)
  have hUa : (U:WithTop ℝ≥0)≤(G ω).hitTime false 0 := by rw [coe_stopTime]; exact min_le_right _ _
  have hcap : (U:ℝ)=(((G ω).native H false).search 0).event.elim (H:ℝ) Prod.fst :=
    (native_cap_eq (G ω) H false 0).symm
  have activity (t : ℝ≥0) (ht : t≤U)
      (he : (t:WithTop ℝ≥0)≤writerExit G writerCoord (writerCap W v) ω) :=
    decision_activity_trace_bounds (G ω) H t (by rw [← hcap]; exact ht) fav riv hax hxr read start rstart bx
      (fun s hs i hi ↦ (noise s ((hs.trans ht).trans hUH)
        ((WithTop.coe_le_coe.mpr (hs.trans ht)).trans hUa)
        ((WithTop.coe_le_coe.mpr hs).trans he)).2 i hi) xcap
  have closed := stopped_writer_closure G ω writerCoord
    (fun c ↦ by cases c <;> rfl) hUH F b (writerCap W v) hF hb
    (fun t ht he hw ↦ by
      have ha := activity t ht he t ⟨t.coe_nonneg,le_rfl⟩
      have box : InCorridorBox 0 X Xr W v ((G ω).state t) := by
        refine ⟨ha.1,ha.2,?_,?_⟩
        · intro i j
          simpa only [mindRelation,Pi.zero_apply,sub_zero,writerCoord,writerCap,Sum.elim_inl] using hw (.inl (i,j))
        · intro i k l
          simpa only [mindValue,Pi.zero_apply,sub_zero,writerCoord,writerCap,Sum.elim_inr] using hw (.inr (i,k,l))
      exact coeff t (ht.trans hUH) _ box)
    (fun t ht he ↦ (noise t (ht.trans hUH) ((WithTop.coe_le_coe.mpr ht).trans hUa) he).1) close
  refine ⟨closed.1,fun t ht ↦ ?_⟩
  have ha := activity t ht ((WithTop.coe_le_coe.mpr ht).trans closed.1.le) t ⟨t.coe_nonneg,le_rfl⟩
  refine ⟨⟨ha.1,ha.2,?_,?_⟩,fun c ↦ (closed.2 t ht c).2⟩
  · intro i j
    simpa only [mindRelation,Pi.zero_apply,sub_zero,writerCoord,writerCap,Sum.elim_inl] using (closed.2 t ht (.inl (i,j))).1.le
  · intro i k l
    simpa only [mindValue,Pi.zero_apply,sub_zero,writerCoord,writerCap,Sum.elim_inr] using (closed.2 t ht (.inr (i,k,l))).1.le

end
end MindFormal.LeadConfidence
