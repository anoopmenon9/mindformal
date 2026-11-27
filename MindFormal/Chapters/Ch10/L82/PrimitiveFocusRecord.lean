import MindFormal.Chapters.Ch10.L82.PrimitiveFocus

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Deriving a late actual focus event from CR0's positive refractory
clock. No late release or chosen event is supplied: qualification on the
latter half of the block forces the sixth native slot to occur there.
This is still conditional on the full moving target certificate from
which the qualification guards in PrimitiveFocus were derived. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set
open scoped NNReal

variable {N : ℕ}

theorem native_late_focus (G : PhysicalGlobalData N 2 Unit Unit)
    (H : ℝ≥0) (hH : (1:ℝ) ≤ H) (start correct : Fin N)
    (hpause : G.pause true=1/10)
    (hfirst : ((G.native H true).search 0).event=some (0,start))
    (hfront : ∀ t∈Icc (1/2:ℝ) 1,0 ≤ G.reads.guards true (G.realPath t) correct)
    (hback : ∀ t∈Icc (1/2:ℝ) 1,∀ i,i≠correct →
      G.reads.guards true (G.realPath t) i<0) :
    ∃ t∈Icc (1/2:ℝ) 1,((G.native H true).search 6).event=some (t,correct) := by
  have hseq : ∀ n : ℕ,n ≤ 6 → ∃ t i,
      ((G.native H true).search n).event=some (t,i) ∧ t ≤ 2/5+(n:ℝ)/10 := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨0,start,hfirst,by norm_num⟩
    | succ n ih =>
      intro hn
      obtain ⟨t,i,he,htu⟩ := ih (by omega)
      have hr := (G.native H true).next_release n t i he
      conv_rhs at hr => rw [hpause]
      let z := max (1/2:ℝ) (t+1/10)
      have hz : z ≤ 2/5+((n+1:ℕ):ℝ)/10 := by
        apply max_le
        · push_cast
          have hn0 : (0:ℝ) ≤ n := by positivity
          linarith
        · push_cast
          linarith
      have hzu : z ≤ 1 := by
        have hn' : (n+1:ℝ) ≤ 6 := by exact_mod_cast hn
        push_cast at hz
        linarith
      have hzl : (1/2:ℝ) ≤ z := le_max_left _ _
      have hq := hfront z ⟨hzl,hzu⟩
      obtain ⟨s,j,hs,hsz⟩ := native_qualified_by ((G.native H true).search (n+1))
        ⟨by rw [hr]; exact le_max_right _ _,hzu.trans hH⟩ correct hq
      exact ⟨s,j,hs,hsz.trans hz⟩
  obtain ⟨t,i,he,htu⟩ := hseq 6 (by omega)
  have htl := native_event_time_lower (G.native H true) 6 t i he
  rw [hpause] at htl
  have ht : t∈Icc (1/2:ℝ) 1 := by norm_num at htl htu; constructor <;> linarith
  have hi : i=correct := by
    by_contra hn
    have hq := ((G.native H true).search 6).attained t i he
    exact (not_lt_of_ge hq.2.2) (hback t ht i hn)
  exact ⟨t,ht,by simpa only [hi] using he⟩

/-- The recorded event is the global mind's own half-open focus pulse,
including its event endpoint. This conclusion is independent of any
external decoder or target-certificate representation. -/
theorem own_pulse_at_focus (G : PhysicalGlobalData N 2 Unit Unit)
    (H : ℝ≥0) (k : ℕ) (i : Fin N) (t : ℝ) (ht : t∈Icc (0:ℝ) H)
    (he : ((G.native H true).search k).event=some (t,i)) : G.pulse t i=1 := by
  rw [physicalGlobal_native_focus_field G H t ht]
  unfold nativeFocusPulse
  apply ite_eq_left
  exact ⟨k,t,he,le_rfl,by linarith [G.pause_pos true]⟩

/-- Actual qualification yields an actual late pulse, rather than a
supplied late release. The target/noise/initial premises remain explicit
and no continuing relation enclosure is claimed in this theorem. -/
theorem computational_late_focus (P : ComputationalParameters N)
    (G : PhysicalGlobalData N 2 Unit Unit)
    (hdata : G.data=P.mind.drift) (hreads : G.reads=P.mind.reads)
    (hpause : G.pause=P.mind.pause) (hχ : P.χ ≤ 1/(4096*(N:ℝ)))
    (H : ℝ≥0) (hH : (1:ℝ) ≤ H) (start correct : Fin N)
    (hfirst : ((G.native H true).search 0).event=some (0,start))
    (hx0 : ∀ i,G.x 0 i ≤ 11/10)
    (hnoise : ∀ i,∀ s∈Icc (0:ℝ) 1,
      |mindActivity (G.driver s.toNNReal) i| ≤ activityNoiseRoom N)
    (hf : ∀ s∈Icc (0:ℝ) 1,(41/100:ℝ) ≤ G.target correct s)
    (hb : ∀ i,i≠correct → ∀ s∈Icc (0:ℝ) 1,G.target i s ≤ 12/100) :
    ∃ t∈Icc (1/2:ℝ) 1,
      ((G.native H true).search 6).event=some (t,correct) ∧ G.pulse t correct=1 := by
  have hguard := late_focus_guards P G hdata hreads hχ correct hx0 hnoise hf hb
  have hp : G.pause true=1/10 := by rw [hpause]; rfl
  obtain ⟨t,ht,he⟩ := native_late_focus G H hH start correct hp hfirst
    (fun t ht ↦ (hguard t ht).1) (fun t ht ↦ (hguard t ht).2)
  refine ⟨t,ht,he,own_pulse_at_focus G H 6 correct t ?_ he⟩
  exact ⟨by linarith [ht.1],ht.2.trans hH⟩

end
end MindFormal.Logic.L82.Paper
