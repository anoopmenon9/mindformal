import MindFormal.Chapters.Ch13.DescribedTube
import MindFormal.Chapters.Ch13.DescribedRace
import MindFormal.Equations.NativeShift
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A primitive reference read, with the physical state proof supplied by
the already verified comparison. -/
def referenceScore (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : FrozenReference E.mind.drift H) (t : HorizonTime H) (i : Fin N) : ℝ :=
  E.mind.reads.scores false ⟨R.path t,R.physical t⟩ i

/-- Full state control gives the local score bound. Only the reference
tube's read modulus is an application hypothesis. -/
theorem phase_score_error (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : FrozenReference E.mind.drift H) (p : ℝ≥0) (ω : Ω)
    {Es LO room : ℝ} (hLO : 0 ≤ LO)
    (hpath : ∀ t : HorizonTime H,
      ‖(E.supportHistory ω).state ((p : ℝ)+t)-R.path t‖ ≤ Es ∧
      ‖(E.supportHistory ω).state ((p : ℝ)+t)-R.path t‖ < room)
    (hread : ∀ t : HorizonTime H, ∀ s : PhysicalState N n T Λ,
      ‖s.val-R.path t‖ ≤ room → ∀ i,
      |E.mind.reads.scores false s i-referenceScore E R t i| ≤ LO*‖s.val-R.path t‖) :
    ∀ t : HorizonTime H, ∀ i,
      |E.mind.reads.scores false ((E.supportHistory ω).realPath ((p : ℝ)+t)) i-
        referenceScore E R t i| ≤ LO*Es := by
  intro t i
  exact (hread t _ (hpath t).2.le i).trans
    (mul_le_mul_of_nonneg_left (hpath t).1 hLO)

/-- A reference window is transferred through the original native search.
The rival test is needed only where its upper score can qualify; this keeps
the source's product margins, including clipped/unreachable rivals and a
qualified release, without imposing an extra uniform score gap. -/
theorem native_reference_window (E : StateExperiment Ω N n T Λ J)
    (endTime H p : ℝ≥0) (k : ℕ) (ω : Ω)
    (R : FrozenReference E.mind.drift H) (e : ℝ)
    (L U r : ℝ) (hL : 0 ≤ L) (hLU : L ≤ U) (hUH : U ≤ H)
    (hr0 : 0 ≤ r) (hrU : r ≤ U) (hpH : p+H ≤ endTime)
    (hrelease : ((E.supportHistory ω).native endTime false).release k=(p : ℝ)+r)
    (w : Fin N) (hw : E.mind.reads.outputs w=true)
    (herror : ∀ t : HorizonTime H, ∀ i,
      |E.mind.reads.scores false ((E.supportHistory ω).realPath ((p : ℝ)+t)) i-
        referenceScore E R t i| ≤ e)
    (hbefore : ∀ t : HorizonTime H, r ≤ (t : ℝ) → (t : ℝ) < L →
      ∀ i, E.mind.reads.outputs i=true → referenceScore E R t i+e < E.mind.reads.actionBar)
    (hqual : E.mind.reads.actionBar ≤ referenceScore E R
      ⟨U,hL.trans hLU,hUH⟩ w-e)
    (hdominates : ∀ t : HorizonTime H, (t : ℝ) ∈ Icc L U →
      ∀ i, i ≠ w → E.mind.reads.outputs i=true →
      E.mind.reads.actionBar ≤ referenceScore E R t i+e →
        referenceScore E R t i+e < referenceScore E R t w-e) :
    ∃ t ∈ Icc ((p : ℝ)+L) ((p : ℝ)+U),
      E.supportRecord endTime false k ω=(t,Sum.inl w) := by
  let P := E.supportHistory ω
  let S := (P.native endTime false).search k
  have herr (t : ℝ) (ht : t ∈ Icc (p : ℝ) ((p : ℝ)+H)) (i) :
      |P.reads.scores false (P.realPath t) i-referenceScore E R
        ⟨t-p,by constructor <;> linarith [ht.1,ht.2]⟩ i| ≤ e := by
    change |E.mind.reads.scores false ((E.supportHistory ω).realPath t) i-
      referenceScore E R ⟨t-p,by constructor <;> linarith [ht.1,ht.2]⟩ i| ≤ e
    have heq : (p : ℝ)+(t-p)=t := by ring
    simpa only [heq] using herror ⟨t-p,by constructor <;> linarith [ht.1,ht.2]⟩ i
  obtain ⟨t,ht,he⟩ := native_first_certificate S w (L := (p : ℝ)+L) (U := (p : ℝ)+U)
    (by rw [hrelease]; linarith)
    (by
      have hh : (p : ℝ)+(H : ℝ) ≤ endTime := by exact_mod_cast hpH
      linarith)
    (by
      intro t hrt htL i
      change (if E.mind.reads.outputs i then P.reads.scores false (P.realPath t) i-
        E.mind.reads.actionBar else -1) < 0
      split_ifs with hi
      · have htp : (p : ℝ) ≤ t := by
          change (P.native endTime false).release k ≤ t at hrt
          rw [hrelease] at hrt
          linarith
        have htH : t ≤ (p : ℝ)+H := by linarith
        have hh := hbefore ⟨t-p,by constructor <;> linarith⟩
          (by change (P.native endTime false).release k ≤ t at hrt; rw [hrelease] at hrt; linarith)
          (by linarith) i hi
        linarith [(abs_le.mp (herr t ⟨htp,htH⟩ i)).2]
      · norm_num)
    (by
      change 0 ≤ (if E.mind.reads.outputs w then
        P.reads.scores false (P.realPath ((p : ℝ)+U)) w-E.mind.reads.actionBar else -1)
      rw [ite_eq_left hw]
      have hh := herror ⟨U,hL.trans hLU,hUH⟩ w
      change |P.reads.scores false (P.realPath ((p : ℝ)+U)) w-referenceScore E R
        ⟨U,hL.trans hLU,hUH⟩ w| ≤ e at hh
      linarith [(abs_le.mp hh).1])
    (by
      intro t ht i hi hqi
      have htp : (p : ℝ) ≤ t := by linarith [ht.1]
      have htH : t ≤ (p : ℝ)+H := by linarith [ht.2]
      change 0 ≤ (if E.mind.reads.outputs i then
        P.reads.scores false (P.realPath t) i-E.mind.reads.actionBar else -1) at hqi
      have ho : E.mind.reads.outputs i=true := by
        split_ifs at hqi with h
        · exact h
        · norm_num at hqi
      rw [ite_eq_left ho] at hqi
      have hei := abs_le.mp (herr t ⟨htp,htH⟩ i)
      have hew := abs_le.mp (herr t ⟨htp,htH⟩ w)
      have hd := hdominates ⟨t-p,by constructor <;> linarith⟩
        ⟨by linarith [ht.1],by linarith [ht.2]⟩ i hi ho (by linarith [hei.2])
      refine ⟨?_,?_⟩
      · change 0 ≤ (if E.mind.reads.outputs w then
          P.reads.scores false (P.realPath t) w-E.mind.reads.actionBar else -1)
        rw [ite_eq_left hw]
        linarith [hew.1]
      · linarith [hei.2,hew.1])
  exact ⟨t,ht,by rw [E.support_record_eq endTime false k ω,he]; rfl⟩

end
end MindFormal.DescribedChoice
