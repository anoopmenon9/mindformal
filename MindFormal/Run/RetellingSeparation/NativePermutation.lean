import MindFormal.Run.NativeHistory
import MindFormal.Equations.NativeComparison
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set
variable {N : ℕ} {g f g' f' : ℝ → Fin N → ℝ} {r r' H pause : ℝ}

def permuteEvent (e : Fin N ≃ Fin N) : Option (ℝ × Fin N) → Option (ℝ × Fin N) :=
  Option.map (fun p ↦ (p.1,e.symm p.2))

/-- A strict native winner transports under relabeling despite the fixed
finite-index tie rule. Deferral transports without a winner hypothesis. -/
theorem native_search_permute (S : NativeSearch g f r H) (T : NativeSearch g' f' r' H)
    (e : Fin N ≃ Fin N) (hr : r' = r)
    (hg : ∀ t i, g' t i = g t (e i)) (hf : ∀ t i, f' t i = f t (e i))
    (hw : ∀ t i, S.event = some (t, i) → ∀ j, j ≠ i → 0 ≤ g t j → f t j < f t i) :
    T.event=permuteEvent e S.event := by
  cases he : S.event with
  | none =>
    change T.event=none
    apply (native_none_iff T).mpr
    intro t ht i
    rw [hg]
    exact S.deferred he t (by simpa [hr] using ht) (e i)
  | some p =>
    rcases p with ⟨t,i⟩
    change T.event=some (t,e.symm i)
    apply (native_event_iff T _).mpr
    obtain ⟨hrt,htH,hq⟩ := S.attained t i he
    refine ⟨by simpa [hr] using hrt,htH,?_,?_,?_,?_⟩
    · simpa [hg] using hq
    · intro u hu hut j
      rw [hg]
      exact S.earliest t i he u (by simpa [hr] using hu) hut (e j)
    · intro j hj
      simp only [hf,Equiv.apply_symm_apply]
      by_cases hji : e j=i
      · simp [hji]
      · exact (hw t i he (e j) hji (by simpa [hg] using hj)).le
    · intro j hj hjf
      have hjf' : f t (e j)=f t i := by simpa [hf] using hjf
      have hji : e j=i := by
        by_contra hne
        exact (ne_of_lt (hw t i he (e j) hne (by simpa [hg] using hj))) hjf'
      simpa only [Equiv.symm_apply_apply] using (congrArg e.symm hji).symm.le

/-- Relabel every record of a refractory native schedule. The previous
record determines the next release; no cross-run release equality is assumed. -/
theorem native_schedule_permute {pause' : ℝ} (S : NativeSchedule g f H pause)
    (T : NativeSchedule g' f' H pause') (e : Fin N ≃ Fin N) (hp : pause' = pause)
    (hg : ∀ t i, g' t i = g t (e i)) (hf : ∀ t i, f' t i = f t (e i))
    (hw : ∀ n t i, (S.search n).event = some (t, i) → ∀ j,
      j ≠ i → 0 ≤ g t j → f t j < f t i) :
    ∀ n, (T.search n).event=permuteEvent e (S.search n).event := by
  subst pause'
  intro n
  induction n with
  | zero =>
    exact native_search_permute _ _ e (T.initial_release.trans S.initial_release.symm)
      hg hf (hw 0)
  | succ n ih =>
    cases he : (S.search n).event with
    | none =>
      have ht : (T.search n).event=none := by simpa [he,permuteEvent] using ih
      simp only [S.terminal n he,T.terminal n ht,permuteEvent,Option.map_none]
    | some p =>
      have ht : (T.search n).event=some (p.1,e.symm p.2) := by
        simpa [he,permuteEvent] using ih
      exact native_search_permute _ _ e
        ((T.next_release n _ _ ht).trans (S.next_release n _ _ he).symm)
        hg hf (hw (n+1))

end
end MindFormal.RetellingSeparation
