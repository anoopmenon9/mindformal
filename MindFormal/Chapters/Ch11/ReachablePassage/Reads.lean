import MindFormal.Equations.ReachableRead.Passage
import MindFormal.Run.SupportRecords
import MindFormal.Chapters.Ch11.ReachablePassage.Event
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Full-state read transfer, applicable to deterministic OR coupled stochastic
reference paths. Its tube argument is a pathwise intermediate conclusion, never
a primitive premise of the event theorem. Every bank coordinate remains in x. -/
theorem full_read_transfer (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (y : ℝ → PhysicalState N n T Λ) {error clearance : ℝ}
    (hclose : error < clearance)
    (tube : ∀ t ∈ Icc (0 : ℝ) H, ‖(G.realPath t).val-(y t).val‖ ≤ error)
    (f : PhysicalState N n T Λ → ℝ) (modulus : ℝ) (hm : 0 ≤ modulus)
    (lip : ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val-(y t).val‖ ≤ clearance → |f x-f (y t)| ≤ modulus*‖x.val-(y t).val‖) :
    ∀ t ∈ Icc (0 : ℝ) H, |f (G.realPath t)-f (y t)| ≤ modulus*error ∧
      ∀ a, (a+modulus*error < f (y t) → a < f (G.realPath t)) ∧
        (f (y t) < a-modulus*error → f (G.realPath t) < a) := by
  intro t ht
  have he := (lip t ht (G.realPath t) ((tube t ht).trans hclose.le)).trans
    (mul_le_mul_of_nonneg_left (tube t ht) hm)
  refine ⟨he,fun a ↦ ⟨?_,?_⟩⟩ <;> intro ha <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

/-- Full guard errors imply all candidate first-hit bounds, strict first-winner
separation and true native deferral. A release bracket is a clock certificate;
the finite-prefix theorem derives these brackets from preceding actual marks.
The guards for focus include awareness as well as Y. -/
theorem native_passage_transfer (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (ω : Ω) (y : ℝ → PhysicalState N n T Λ) (c : Bool)
    (guardError : Fin N → ℝ)
    (enc : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |E.mind.reads.guards c ((E.supportHistory ω).realPath t) j-
        E.mind.reads.guards c (y t) j| ≤ guardError j) :
    (∀ k rlo rhi, 0 ≤ rlo →
      ((E.supportHistory ω).native H c).release k ∈ Icc rlo rhi → ∀ j,
      hitTime (fun t ↦ E.mind.reads.guards c (y t) j) (-guardError j) rlo H ≤
        hitTime (fun t ↦ E.mind.reads.guards c ((E.supportHistory ω).realPath t) j)
          0 (((E.supportHistory ω).native H c).release k) H ∧
      hitTime (fun t ↦ E.mind.reads.guards c ((E.supportHistory ω).realPath t) j)
          0 (((E.supportHistory ω).native H c).release k) H ≤
        hitTime (fun t ↦ E.mind.reads.guards c (y t) j) (guardError j) rhi H) ∧
    (∀ k (rlo rhi U : ℝ) w, 0 ≤ rlo →
      ((E.supportHistory ω).native H c).release k ∈ Icc rlo rhi →
      Continuous (fun t ↦ E.mind.reads.guards c (y t) w) →
      hitTime (fun t ↦ E.mind.reads.guards c (y t) w) (guardError w) rhi H ≤ (U : WithTop ℝ) →
      (∀ j, j ≠ w → hitTime (fun t ↦ E.mind.reads.guards c (y t) w) (guardError w) rhi H <
        hitTime (fun t ↦ E.mind.reads.guards c (y t) j) (-guardError j) rlo H) →
      ∃ t, E.supportRecord H c k ω = (t,Sum.inl w) ∧ t ∈ Icc rlo H ∧
        hitTime (fun s ↦ E.mind.reads.guards c (y s) w) (-guardError w) rlo H ≤ (t : WithTop ℝ) ∧
        (t : WithTop ℝ) ≤ hitTime (fun s ↦ E.mind.reads.guards c (y s) w) (guardError w) rhi H ∧
        t ≤ U) ∧
    (∀ k rlo, 0 ≤ rlo → rlo ≤ ((E.supportHistory ω).native H c).release k →
      (∀ t ∈ Icc rlo H, ∀ j, E.mind.reads.guards c (y t) j+guardError j < 0) →
      E.supportRecord H c k ω = emptyActionSlot (Fin N)) := by
  refine ⟨?_,?_,?_⟩
  · intro k rlo rhi hr0 hr j
    simpa only [zero_sub,zero_add] using hitTime_sandwich (bar := 0) hr
      (fun t ht ↦ enc t ⟨hr0.trans ht.1,ht.2⟩ j)
  · intro k rlo rhi U w hr0 hr hc hf hs
    obtain ⟨t,he,ht,hl,hu,htU⟩ := native_first_between_hits
      (((E.supportHistory ω).native H c).search k)
      (fun t ↦ E.mind.reads.guards c (y t)) guardError w hr
      (fun t ht ↦ enc t ⟨hr0.trans ht.1,ht.2⟩) hc hf hs
    exact ⟨t,(E.support_record_event_iff H c k ω t w).mpr he,ht,hl,hu,htU⟩
  · intro k rlo hr0 hr hq
    have he := native_deferral_from_reference (((E.supportHistory ω).native H c).search k)
      (fun t ↦ E.mind.reads.guards c (y t)) (fun _ ↦ guardError) hr
      (fun t ht ↦ enc t ⟨hr0.trans ht.1,ht.2⟩) hq
    rw [E.support_record_eq,he]
    rfl

end
end MindFormal.Page
