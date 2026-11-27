import MindFormal.Chapters.Ch02.PressTest
import MindFormal.Chapters.Ch02.CompanionContinuation
import MindFormal.Equations.NativeComparison
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- The existing press instrument generalized to its native schedule.
`live_pressesIn_native` below proves that the earlier instrument is its
instance. The underlying record and native schedule are unchanged. -/
def nativePressesIn {N : ℕ} {g f : ℝ → Fin N → ℝ} {H θ : ℝ}
    (S : NativeSchedule g f H θ) (base press : Fin N) (W : Set ℝ) : ℕ :=
  ((Finset.range (1+⌊H/θ⌋₊)).filter fun k ↦
    ∃ t i, (S.search k).event = some (t,i) ∧ (i=base ∨ i=press) ∧ t ∈ W).card

theorem live_pressesIn_native {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    {noise : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (C : LiveData Ω N n T Λ J noise) (base press : Fin N) (W : Set ℝ) (ω : Ω) :
    C.pressesIn base press W ω = nativePressesIn (C.schedule ω) base press W := by
  unfold LiveData.pressesIn nativePressesIn
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [live_record_eq]
  cases he : ((C.schedule ω).search k).event with
  | none => simp [emptyActionSlot]
  | some p => rcases p with ⟨t,i⟩; simp

/-- Complete guard margins at the first window, followed by persistent
qualification and strict rival exclusion, determine the native arithmetic
sequence of presses. This uses the same schedule and its actual releases. -/
theorem native_press_sequence {N : ℕ} {g f : ℝ → Fin N → ℝ} {H θ L U : ℝ}
    (S : NativeSchedule g f H θ) (k m : ℕ) (i : Fin N)
    (hr : S.release k ≤ U) (hH : U+m*θ ≤ H)
    (hbefore : ∀ t, S.release k ≤ t → t < L → ∀ j, g t j < 0)
    (hqual : 0 ≤ g U i)
    (hrivals : ∀ t ∈ Icc L (U+m*θ), ∀ j, j ≠ i → g t j < 0)
    (hpersist : ∀ t ∈ Icc (L+θ) (U+m*θ), 0 ≤ g t i) :
    ∃ t ∈ Icc L U, ∀ j ≤ m,
      (S.search (k+j)).event = some (t+j*θ,i) := by
  have hmθ : 0 ≤ (m : ℝ)*θ := mul_nonneg (Nat.cast_nonneg _) S.positive_pause.le
  obtain ⟨t,ht,he⟩ := native_first_certificate (S.search k) i hr (by linarith)
    hbefore hqual (by
      intro t ht j hj hgj
      exact False.elim ((not_lt_of_ge hgj) (hrivals t ⟨ht.1,by linarith [ht.2]⟩ j hj)))
  refine ⟨t,ht,?_⟩
  intro j
  induction j with
  | zero => intro _; simpa using he
  | succ j ih =>
    intro hj
    have heprev := ih (by omega)
    have hrel : S.release (k+(j+1)) = t+((j+1 : ℕ) : ℝ)*θ := by
      rw [← Nat.add_assoc,S.next_release _ _ _ heprev]
      push_cast
      ring
    have hjm : ((j+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hj
    have hj1 : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have htI : t+((j+1 : ℕ) : ℝ)*θ ∈ Icc (L+θ) (U+m*θ) := by
      constructor <;> nlinarith [S.positive_pause,ht.1,ht.2]
    have htr : L ≤ t+((j+1 : ℕ) : ℝ)*θ := by linarith [htI.1,S.positive_pause]
    have hh := (native_release_iff (S.search (k+(j+1))) (by rw [hrel]; exact htI.2.trans hH) i).mpr
      ⟨by rw [hrel]; exact hpersist _ htI,
       fun j' hj' ↦ by
        by_cases hji : j'=i
        · subst j'; exact le_rfl
        · rw [hrel] at hj'
          exact False.elim ((not_lt_of_ge hj') (hrivals _ ⟨htr,htI.2⟩ j' hji)),
       fun j' hj' _ ↦ by
        by_cases hji : j'=i
        · subst j'; exact le_rfl
        · rw [hrel] at hj'
          exact False.elim ((not_lt_of_ge hj') (hrivals _ ⟨htr,htI.2⟩ j' hji))⟩
    simpa only [hrel] using hh

/-- Native event times are monotone with their indices, with a full pause
between distinct slots. No externally assigned event calendar is used. -/
theorem native_event_before_release {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H θ s t : ℝ} (S : NativeSchedule g f H θ) {r k : ℕ} {i j : Fin N}
    (hrk : r < k) (he : (S.search r).event = some (s,i))
    (hk : (S.search k).event = some (t,j)) : s+θ ≤ S.release k := by
  cases k with
  | zero => omega
  | succ k =>
    cases hp : (S.search k).event with
    | none => simp [S.terminal k hp] at hk
    | some p =>
      rw [S.next_release k p.1 p.2 hp]
      by_cases hr : r=k
      · subst r
        have hh := Option.some.inj (he.symm.trans hp)
        have hs : s=p.1 := congrArg Prod.fst hh
        rw [hs]
      · have hh := native_event_separated S (by omega : r<k) he hp
        linarith [S.positive_pause]

theorem native_press_block_count {N : ℕ} {g f : ℝ → Fin N → ℝ} {H θ t a b : ℝ}
    (S : NativeSchedule g f H θ) (base press i : Fin N) (k m : ℕ)
    (hi : i=base ∨ i=press)
    (hslots : ∀ j ≤ m, (S.search (k+j)).event = some (t+j*θ,i))
    (hinside : ∀ j ≤ m, t+j*θ ∈ Icc a b)
    (hprevious : S.release k < a+θ) (hnext : b < t+(m+1)*θ) :
    nativePressesIn S base press (Icc a b) = m+1 := by
  have hzero := hslots 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.cast_zero,zero_mul,add_zero] at hzero
  have hlast := hslots m le_rfl
  have hset : (Finset.range (1+⌊H/θ⌋₊)).filter
      (fun r ↦ ∃ s j, (S.search r).event = some (s,j) ∧ (j=base ∨ j=press) ∧ s ∈ Icc a b) =
      Finset.Icc k (k+m) := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨_,s,j,he,_,hs⟩
      constructor
      · by_contra hn
        have ht := native_event_before_release S (lt_of_not_ge hn) he hzero
        linarith [hs.1]
      · by_contra hn
        have ht := native_event_separated S (lt_of_not_ge hn) hlast he
        
        linarith [hs.2]
    · rintro ⟨hkr,hrm⟩
      have hj : r-k ≤ m := by omega
      have he := hslots (r-k) hj
      have hr : k+(r-k)=r := Nat.add_sub_of_le hkr
      rw [hr] at he
      refine ⟨by have := native_event_index_cap S he; omega,
        t+((r-k : ℕ) : ℝ)*θ,i,he,hi,hinside (r-k) hj⟩
  unfold nativePressesIn
  rw [hset,Nat.card_Icc]
  omega

/-- The earlier interval's half-open endpoint is respected by the same
native count; a strict bound on its last press permits a closed subinterval. -/
theorem native_press_block_count_halfOpen {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H θ t a b : ℝ} (S : NativeSchedule g f H θ) (base press i : Fin N) (k m : ℕ)
    (hi : i=base ∨ i=press)
    (hslots : ∀ j ≤ m, (S.search (k+j)).event = some (t+j*θ,i))
    (hinside : ∀ j ≤ m, t+j*θ ∈ Ico a b)
    (hprevious : S.release k < a+θ) (hnext : b ≤ t+(m+1)*θ) :
    nativePressesIn S base press (Ico a b) = m+1 := by
  have hzero := hslots 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.cast_zero,zero_mul,add_zero] at hzero
  have hlast := hslots m le_rfl
  have hset : (Finset.range (1+⌊H/θ⌋₊)).filter
      (fun r ↦ ∃ s j, (S.search r).event = some (s,j) ∧ (j=base ∨ j=press) ∧ s ∈ Ico a b) =
      Finset.Icc k (k+m) := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨_,s,j,he,_,hs⟩
      constructor
      · by_contra hn
        have ht := native_event_before_release S (lt_of_not_ge hn) he hzero
        linarith [hs.1]
      · by_contra hn
        have ht := native_event_separated S (lt_of_not_ge hn) hlast he
        
        linarith [hs.2]
    · rintro ⟨hkr,hrm⟩
      have hj : r-k ≤ m := by omega
      have he := hslots (r-k) hj
      have hr : k+(r-k)=r := Nat.add_sub_of_le hkr
      rw [hr] at he
      exact ⟨by have := native_event_index_cap S he; omega,
        t+((r-k : ℕ) : ℝ)*θ,i,he,hi,hinside (r-k) hj⟩
  unfold nativePressesIn
  rw [hset,Nat.card_Icc]
  omega

/-- A quiet light interval has zero measured presses, even if a different
native label acts there. Both physical press routes are checked. -/
theorem native_press_quiet {N : ℕ} {g f : ℝ → Fin N → ℝ} {H θ : ℝ}
    (S : NativeSchedule g f H θ) (base press : Fin N) (W : Set ℝ)
    (hquiet : ∀ t ∈ W, ∀ i, (i=base ∨ i=press) → g t i < 0) :
    nativePressesIn S base press W = 0 := by
  unfold nativePressesIn
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro k _
  rintro ⟨t,i,he,hi,ht⟩
  exact (not_lt_of_ge ((S.search k).attained t i he).2.2) (hquiet t ht i hi)

/-- The two measured intervals on one continuing native schedule. All
premises are guard enclosures and the endpoint/persistence/remaining-pause
checks of (16.5); the first hits and both counts are derived. -/
theorem continuing_native_press_counts {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H θ d a D LB UB LL UL : ℝ} (S : NativeSchedule g f H θ)
    (base press : Fin N) (k mB : ℕ) (mL : Option ℕ)
    (lower upper : ℝ → Fin N → ℝ)
    (hd : 0 ≤ d) (ha : a+D ≤ H) (hD : 0 ≤ D)
    (hBL : d ≤ LB) (hBU : LB ≤ UB)
    (hclock : d ≤ S.release k ∧ S.release k ≤ UB ∧ S.release k < d+θ)
    (henclosure : ∀ t ∈ Icc d (a+D), ∀ i, lower t i ≤ g t i ∧ g t i ≤ upper t i)
    (hbeforeB : ∀ t ∈ Ico d LB, ∀ i, upper t i < 0)
    (hqualB : 0 ≤ lower UB base)
    (hrivalsB : ∀ t ∈ Icc LB (UB+mB*θ), ∀ i, i ≠ base → upper t i < 0)
    (hpersistB : ∀ t ∈ Icc (LB+θ) (UB+mB*θ), 0 ≤ lower t base)
    (hlastB : UB+mB*θ < a) (hnextB : a ≤ LB+(mB+1)*θ)
    (hquiet : mL=none → ∀ t ∈ Icc a (a+D), ∀ i,
      (i=base ∨ i=press) → upper t i < 0)
    (hLL : mL ≠ none → a ≤ LL ∧ LL ≤ UL)
    (hclockL : mL ≠ none → UB+(mB+1)*θ ≤ UL)
    (hbeforeL : mL ≠ none → ∀ t ∈ Ico a LL, ∀ i, upper t i < 0)
    (hqualL : mL ≠ none → 0 ≤ lower UL press)
    (hrivalsL : ∀ m, mL=some m → ∀ t ∈ Icc LL (UL+m*θ), ∀ i,
      i ≠ press → upper t i < 0)
    (hpersistL : ∀ m, mL=some m → ∀ t ∈ Icc (LL+θ) (UL+m*θ), 0 ≤ lower t press)
    (hlastL : ∀ m, mL=some m → UL+m*θ ≤ a+D)
    (hnextL : ∀ m, mL=some m → a+D < LL+(m+1)*θ) :
    nativePressesIn S base press (Ico d a) = mB+1 ∧
    nativePressesIn S base press (Icc a (a+D)) = mL.elim 0 (fun m ↦ m+1) := by
  have hθ := S.positive_pause
  have hmB : 0 ≤ (mB : ℝ)*θ := mul_nonneg (Nat.cast_nonneg _) hθ.le
  have hda : d ≤ a := by linarith
  have hUB : UB ≤ a+D := by linarith
  have hU0 : 0 ≤ UB := hd.trans (hBL.trans hBU)
  have hBend : UB+mB*θ ≤ a+D := by linarith
  have hbase := native_press_sequence S k mB base hclock.2.1 (hBend.trans ha)
    (fun t hrt htL i ↦ (henclosure t ⟨hclock.1.trans hrt,by linarith⟩ i).2.trans_lt
      (hbeforeB t ⟨hclock.1.trans hrt,htL⟩ i))
    (hqualB.trans (henclosure UB ⟨hBL.trans hBU,hUB⟩ base).1)
    (fun t ht i hi ↦ (henclosure t ⟨hBL.trans ht.1,ht.2.trans hBend⟩ i).2.trans_lt
      (hrivalsB t ht i hi))
    (fun t ht ↦ (hpersistB t ht).trans (henclosure t
      ⟨by linarith [ht.1],ht.2.trans hBend⟩ base).1)
  obtain ⟨tB,htB,hslotsB⟩ := hbase
  have hbaseCount : nativePressesIn S base press (Ico d a) = mB+1 := by
    apply native_press_block_count_halfOpen S base press base k mB (Or.inl rfl) hslotsB
    · intro j hj
      have hj' : (j : ℝ) ≤ mB := by exact_mod_cast hj
      have hj0 : 0 ≤ (j : ℝ)*θ := mul_nonneg (Nat.cast_nonneg _) hθ.le
      exact ⟨by linarith [htB.1],by nlinarith [htB.2]⟩
    · exact hclock.2.2
    · linarith [htB.1]
  refine ⟨hbaseCount,?_⟩
  cases hm : mL with
  | none =>
    apply native_press_quiet
    intro t ht i hi
    exact (henclosure t ⟨hda.trans ht.1,ht.2⟩ i).2.trans_lt (hquiet hm t ht i hi)
  | some m =>
    have hne : mL ≠ none := by simp [hm]
    have hlast := hslotsB mB le_rfl
    have hrel : S.release (k+mB+1) = tB+mB*θ+θ := S.next_release _ _ _ hlast
    have hrelLow : a ≤ S.release (k+mB+1) := by rw [hrel]; linarith [htB.1]
    have hrelHi : S.release (k+mB+1) ≤ UL := by
      rw [hrel]
      have hc := hclockL hne
      
      linarith [htB.2]
    have hrelPrev : S.release (k+mB+1) < a+θ := by rw [hrel]; linarith [htB.2]
    have hmθ : 0 ≤ (m : ℝ)*θ := mul_nonneg (Nat.cast_nonneg _) hθ.le
    have hLE := hlastL m hm
    have hLL' := hLL hne
    obtain ⟨tL,htL,hslotsL⟩ := native_press_sequence S (k+mB+1) m press hrelHi (hLE.trans ha)
      (fun t hrt htL i ↦ (henclosure t ⟨hda.trans (hrelLow.trans hrt),by
          linarith [hLL'.2]⟩ i).2.trans_lt
        (hbeforeL hne t ⟨hrelLow.trans hrt,htL⟩ i))
      ((hqualL hne).trans (henclosure UL ⟨hda.trans (hLL'.1.trans hLL'.2),by linarith⟩ press).1)
      (fun t ht i hi ↦ (henclosure t ⟨hda.trans (hLL'.1.trans ht.1),ht.2.trans hLE⟩ i).2.trans_lt
        (hrivalsL m hm t ht i hi))
      (fun t ht ↦ (hpersistL m hm t ht).trans (henclosure t
        ⟨by linarith [ht.1,hLL'.1],ht.2.trans hLE⟩ press).1)
    change nativePressesIn S base press (Icc a (a+D)) = m+1
    apply native_press_block_count S base press press (k+mB+1) m (Or.inr rfl) hslotsL
    · intro j hj
      have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
      have hj0 : 0 ≤ (j : ℝ)*θ := mul_nonneg (Nat.cast_nonneg _) hθ.le
      exact ⟨by linarith [htL.1,hLL'.1],by nlinarith [htL.2]⟩
    · exact hrelPrev
    · have hn := hnextL m hm
      
      linarith [htL.1]

end
end MindFormal
