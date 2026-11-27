import MindFormal.Example.LeadConfidence.NativeContact
import MindFormal.Example.LeadConfidence.PreAnswer
import MindFormal.Tools.ScalarExit.Tube
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- An outer reference contact forces the existing native slot to occur by
that time. The tube is needed only through the earlier of that contact and
the actual first slot; later returned input is unrestricted. -/
theorem native_outer_exit (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (fav riv : Fin N) {a S L e r : ℝ} (hL : L=2*a-S)
    (hr : r ∈ Icc (0:ℝ) H) (Z : ℝ → ℝ)
    (read : ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ G.reads.guards false (G.realPath t) i ↔ a ≤ mindActivity (G.state t) i)
    (others : ∀ t ∈ Icc (0:ℝ) (min (((G.native H false).search 0).event.elim H Prod.fst) r),
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) →
      G.reads.guards false (G.realPath t) i < 0)
    (start : ∀ i ∈ ({fav,riv}:Set (Fin N)), mindActivity (G.state 0) i < a)
    (tube : ∀ t ∈ Icc (0:ℝ) (min (((G.native H false).search 0).event.elim H Prod.fst) r),
      |mindActivity (G.state t) fav-(S+Z t)/2| ≤ e ∧
      |mindActivity (G.state t) riv-(S-Z t)/2| ≤ e)
    (hit : Z r=L+2*e ∨ Z r=-(L+2*e)) :
    ∃ t w, ((G.native H false).search 0).event=some (t,w) ∧ t ≤ r ∧
      w ∈ ({fav,riv}:Set (Fin N)) ∧
      |(mindActivity (G.state t) fav+mindActivity (G.state t) riv)-S| ≤ 2*e ∧
      |(|mindActivity (G.state t) fav-mindActivity (G.state t) riv|)-L| ≤ 2*e := by
  let search := (G.native H false).search 0
  have qualify (hcap : r ≤ search.event.elim (H:ℝ) Prod.fst) :
      ∃ i, 0 ≤ G.reads.guards false (G.realPath r) i := by
    have ht := tube r ⟨hr.1,le_min hcap le_rfl⟩
    rcases hit with hz | hz
    · refine ⟨fav,(read r hr fav (by simp)).mpr ?_⟩
      have hx := (abs_le.mp ht.1).1
      rw [hz] at hx
      linarith
    · refine ⟨riv,(read r hr riv (by simp)).mpr ?_⟩
      have hx := (abs_le.mp ht.2).1
      rw [hz] at hx
      linarith
  obtain ⟨t,w,event,htr⟩ : ∃ t w, search.event=some (t,w) ∧ t ≤ r := by
    cases hs : search.event with
    | none =>
      obtain ⟨i,hi⟩ := qualify (by simpa [hs] using hr.2)
      exact False.elim (not_le_of_gt (search.deferred hs r
        (by rwa [(G.native H false).initial_release]) i) hi)
    | some p =>
      by_cases hp : p.1 ≤ r
      · exact ⟨p.1,p.2,rfl,hp⟩
      · obtain ⟨i,hi⟩ := qualify (by simpa [hs] using (not_le.mp hp).le)
        exact False.elim (not_le_of_gt (search.earliest p.1 p.2 hs r
          (by rw [(G.native H false).initial_release]; exact hr.1) (not_le.mp hp) i) hi)
  have hat := search.attained t w event
  rw [(G.native H false).initial_release] at hat
  have ht := tube t ⟨hat.1,le_min (by
    change t ≤ search.event.elim (H:ℝ) Prod.fst
    simp only [event,Option.elim_some,le_refl]) htr⟩
  have hsum : |mindActivity (G.state t) fav+mindActivity (G.state t) riv-S| ≤ 2*e := by
    have h := (abs_add_le (mindActivity (G.state t) fav-(S+Z t)/2)
      (mindActivity (G.state t) riv-(S-Z t)/2)).trans (add_le_add ht.1 ht.2)
    convert h using 1 <;> congr 1 <;> ring
  have hc := native_pair_contact G H fav riv a read (fun s hs i hi ↦ others s
    ⟨hs.1,le_min (by change s ≤ search.event.elim (H:ℝ) Prod.fst; simpa only [event,Option.elim_some] using hs.2)
      (hs.2.trans htr)⟩ i hi) start event
  have hf := hc.2.2 fav (by simp)
  have hriv := hc.2.2 riv (by simp)
  refine ⟨t,w,event,htr,hc.1,hsum,?_⟩
  rcases hc.1 with hw | hw
  · have hw' : w=fav := hw
    rw [hw'] at hc
    have h := ScalarExit.answer_lead_error hc.2.1 hriv hsum
    rw [h.2,hL]
    exact h.1
  · have hw' : w=riv := hw
    rw [hw'] at hc
    have hsum' : |mindActivity (G.state t) riv+mindActivity (G.state t) fav-S| ≤ 2*e := by
      simpa only [add_comm] using hsum
    have h := ScalarExit.answer_lead_error hc.2.1 hf hsum'
    rw [abs_sub_comm (mindActivity (G.state t) fav),h.2,hL]
    exact h.1

end
end MindFormal.LeadConfidence
