import MindFormal.Equations.PassageContinuation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set

variable {N : ℕ} {guard score : ℝ → Fin N → ℝ} {r H : ℝ}

theorem qualified_release (S : NativeSearch guard score r H) (hr : r ≤ H)
    (w : Fin N) (hw : 0 ≤ guard r w) :
    ∃ j, S.event = some (r,j) := by
  obtain ⟨t,j,he,ht⟩ := native_qualified_by S ⟨le_rfl,hr⟩ w hw
  have heq : t=r := le_antisymm ht (S.attained t j he).1
  exact ⟨j,heq ▸ he⟩

/-- A qualified release with a maximal score uses the actual fixed priority.
This includes the blank-state tie at zero; no winning record is supplied. -/
theorem qualified_release_priority (S : NativeSearch guard score r H) (hr : r ≤ H)
    (w : Fin N) (hw : 0 ≤ guard r w)
    (hmax : ∀ j, 0 ≤ guard r j → score r j ≤ score r w)
    (hpriority : ∀ j, 0 ≤ guard r j → score r j = score r w → w ≤ j) :
    S.event = some (r,w) := by
  obtain ⟨j,he⟩ := qualified_release S hr w hw
  have hj := (S.attained r j he).2.2
  have hs : score r j = score r w := le_antisymm (hmax j hj) (S.maximal r j he w hw)
  have hjw : j=w := le_antisymm (S.priority r j he w hw hs.symm) (hpriority j hj hs)
  simpa only [hjw] using he

/-- Native releases remain 0,10,20,... whenever a native candidate qualifies
at each such release. The hypothesis is a read bound, not an action record. -/
theorem action_grid (S : NativeSchedule guard score H 10)
    (hq : ∀ k : ℕ, (10:ℝ)*k ≤ H → ∃ i, 0 ≤ guard (10*k) i) :
    ∀ k : ℕ, (10:ℝ)*k ≤ H → S.release k=10*k ∧
      ∃ j : Fin N,(S.search k).event=some ((10:ℝ)*k,j) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hr := S.initial_release
    refine ⟨by simpa using hr,?_⟩
    obtain ⟨i,hi⟩ := hq 0 hk
    have hh := qualified_release (S.search 0) (by simpa [hr] using hk) i (by simpa [hr] using hi)
    simpa only [hr,Nat.cast_zero,mul_zero] using hh
  | succ k ih =>
    intro hk
    have hk' : (10:ℝ)*k ≤ H := by push_cast at hk; linarith
    obtain ⟨hr,j,he⟩ := ih hk'
    have hr' : S.release (k+1)=(10:ℝ)*(k+1) := by
      rw [S.next_release k (10*k) j he]
      ring
    refine ⟨by simpa only [Nat.cast_add,Nat.cast_one] using hr',?_⟩
    obtain ⟨i,hi⟩ := hq (k+1) hk
    obtain ⟨j,hj⟩ := qualified_release (S.search (k+1)) (by simpa [hr'] using hk) i
      (by simpa [hr'] using hi)
    exact ⟨j,by simpa only [hr',Nat.cast_add,Nat.cast_one] using hj⟩

/-- A finite preparation grid needs qualification only through its own last
release, independently of subsequent endogenous inputs. -/
theorem action_grid_prefix (S : NativeSchedule guard score H 10) (n : ℕ)
    (hn : (10:ℝ)*n ≤ H) (hq : ∀ k ≤ n,∃ i,0 ≤ guard (10*k) i) :
    ∀ k ≤ n,S.release k=10*k ∧
      ∃ j : Fin N,(S.search k).event=some ((10:ℝ)*k,j) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hr := S.initial_release
    obtain ⟨i,hi⟩ := hq 0 hk
    obtain ⟨j,hj⟩ := qualified_release (S.search 0)
      (by rw [hr]; exact (by positivity : (0:ℝ) ≤ 10*n).trans hn) i
      (by simpa only [hr,Nat.cast_zero,mul_zero] using hi)
    exact ⟨by simpa only [Nat.cast_zero,mul_zero] using hr,j,
      by simpa only [hr,Nat.cast_zero,mul_zero] using hj⟩
  | succ k ih =>
    intro hk
    obtain ⟨hr,j,hj⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
    have hr' : S.release (k+1)=(10:ℝ)*(k+1) := by
      rw [S.next_release k (10*k) j hj]
      ring
    obtain ⟨i,hi⟩ := hq (k+1) hk
    have hkn : (10:ℝ)*(k+1) ≤ H :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num : (0:ℝ) ≤ 10)).trans hn
    obtain ⟨j,hj⟩ := qualified_release (S.search (k+1)) (by simpa only [hr'] using hkn) i
      (by simpa only [hr',Nat.cast_add,Nat.cast_one] using hi)
    exact ⟨by simpa only [Nat.cast_add,Nat.cast_one] using hr',j,
      by simpa only [hr',Nat.cast_add,Nat.cast_one] using hj⟩

end
end MindFormal.ReceiptTiming
