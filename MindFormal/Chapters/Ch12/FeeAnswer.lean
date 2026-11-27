import MindFormal.Chapters.Ch12.NumericalSearch
import MindFormal.Equations.FirstCrossing
import MindFormal.Equations.NativeCompletion
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Judgment
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- VN9.7 at the original first answer search after the declared comparison
start. The enclosure is needed only up to its defined first-answer cutoff.
Earlier slots, releases, nonanswer acts and their returns remain original. -/
theorem fee_answer_bracket {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (mask : Fin N → Bool) (bar : ℝ)
    (guard_eq : ∀ t i, guard t i=if mask i then score t i-bar else -1)
    (fav riv : Fin N) (output : mask fav=true ∧ mask riv=true)
    (r ν Tf Tr χ dx dχ : ℝ) (hν : 0 < ν)
    (hTr : 0 < Tr) (hTf : Tr < Tf)
    (he : 0 < dx+dχ) (hχ : dx+dχ < χ) (hreach : χ+(dx+dχ) < Tf)
    (margin : (dx+dχ)*(1+Tr/Tf) < χ*(1-Tr/Tf))
    (deadline : r+passageTime ν Tf 0 (χ+(dx+dχ)) ≤ H)
    (release : S.release (firstNumberIndex S {fav,riv} r) ≤ r)
    (activity requirement : ℝ → Fin N → ℝ)
    (shape : ∀ t ∈ Icc r (numberCut S {fav,riv} r), ∀ i ∈ ({fav,riv}:Set (Fin N)),
      score t i=activity t i+bar-requirement t i)
    (activity_bound : ∀ t ∈ Icc r (numberCut S {fav,riv} r),
      |activity t fav-referenceActivity ν Tf 0 (t-r)| ≤ dx ∧
      |activity t riv-referenceActivity ν Tr 0 (t-r)| ≤ dx)
    (requirement_bound : ∀ t ∈ Icc r (numberCut S {fav,riv} r), ∀ i ∈ ({fav,riv}:Set (Fin N)),
      |requirement t i-χ| ≤ dχ) :
    ∃ t ∈ Icc (r+passageTime ν Tf 0 (χ-(dx+dχ)))
        (r+passageTime ν Tf 0 (χ+(dx+dχ))),
      (S.search (firstNumberIndex S {fav,riv} r)).event=some (t,fav) ∧
      |(activity t fav-activity t riv)-χ*(1-Tr/Tf)| ≤ (dx+dχ)*(1+Tr/Tf) := by
  let e := dx+dχ
  let U := passageTime ν Tf 0 (χ+e)
  have hTf0 : 0 < Tf := hTr.trans hTf
  have hχe : 0 < χ+e := by dsimp [e]; linarith
  have hχm : 0 < χ-e := sub_pos.mpr hχ
  have hχmT : χ-e < Tf := by dsimp [e] at *; linarith
  have hU0 : 0 < U := passageTime_pos hν hχe hreach
  have hU : referenceActivity ν Tf 0 U=χ+e := referenceActivity_at_passage hν hχe hreach
  have hratio : 0 ≤ Tr/Tf := (div_pos hTr hTf0).le
  have score_bound (t : ℝ) (ht : t ∈ Icc r (numberCut S {fav,riv} r)) :
      |score t fav-(referenceActivity ν Tf 0 (t-r)+bar-χ)| ≤ e ∧
      |score t riv-(referenceActivity ν Tr 0 (t-r)+bar-χ)| ≤ e := by
    have hf := shape t ht fav (by simp)
    have hriv := shape t ht riv (by simp)
    have ha := activity_bound t ht
    have hc := requirement_bound t ht fav (by simp)
    have hd := requirement_bound t ht riv (by simp)
    rw [hf,hriv]
    constructor
    · calc
        _ = |(activity t fav-referenceActivity ν Tf 0 (t-r))-(requirement t fav-χ)| := by congr 1; ring
        _ ≤ |activity t fav-referenceActivity ν Tf 0 (t-r)|+|requirement t fav-χ| := abs_sub _ _
        _ ≤ e := add_le_add ha.1 hc
    · calc
        _ = |(activity t riv-referenceActivity ν Tr 0 (t-r))-(requirement t riv-χ)| := by congr 1; ring
        _ ≤ |activity t riv-referenceActivity ν Tr 0 (t-r)|+|requirement t riv-χ| := abs_sub _ _
        _ ≤ e := add_le_add ha.2 hd
  have selected : numberOrDeferred S {fav,riv} r (firstNumberIndex S {fav,riv} r) := by
    unfold firstNumberIndex
    exact Nat.find_spec _
  change numberOrDeferred S {fav,riv} r (firstNumberIndex S {fav,riv} r) at selected
  have hit_exists : ∃ t j, (S.search (firstNumberIndex S {fav,riv} r)).event=some (t,j) ∧
      r ≤ t ∧ t ≤ r+U ∧ j ∈ ({fav,riv}:Set (Fin N)) := by
    cases hit : (S.search (firstNumberIndex S {fav,riv} r)).event with
    | none =>
      have cut : numberCut S {fav,riv} r=H := by simp [numberCut,hit]
      have hb := (abs_le.mp (score_bound (r+U) (by rw [cut]; exact ⟨by linarith,deadline⟩)).1).1
      rw [add_sub_cancel_left,hU] at hb
      have hq : 0 ≤ guard (r+U) fav := by rw [guard_eq,ite_eq_left output.1]; linarith
      exact False.elim ((not_lt_of_ge hq) ((S.search (firstNumberIndex S {fav,riv} r)).deferred hit (r+U)
        ⟨release.trans (by linarith),deadline⟩ fav))
    | some p =>
      have hs : r ≤ p.1 ∧ p.2 ∈ ({fav,riv}:Set (Fin N)) := by simpa [numberOrDeferred,hit] using selected
      have htU : p.1 ≤ r+U := by
        by_contra hn
        have cut : numberCut S {fav,riv} r=p.1 := by simp [numberCut,hit]
        have hb := (abs_le.mp (score_bound (r+U) (by rw [cut]; exact ⟨by linarith,le_of_lt (lt_of_not_ge hn)⟩)).1).1
        rw [add_sub_cancel_left,hU] at hb
        have hq : 0 ≤ guard (r+U) fav := by rw [guard_eq,ite_eq_left output.1]; linarith
        exact (not_lt_of_ge hq) ((S.search (firstNumberIndex S {fav,riv} r)).earliest p.1 p.2 hit
          (r+U) (release.trans (by linarith)) (lt_of_not_ge hn) fav)
      exact ⟨p.1,p.2,rfl,hs.1,htU,hs.2⟩
  obtain ⟨t,j,hit,htr,htU,hj⟩ := hit_exists
  have cut : numberCut S {fav,riv} r=t := by simp [numberCut,hit]
  have ht : t ∈ Icc r (numberCut S {fav,riv} r) := by rw [cut]; exact ⟨htr,le_rfl⟩
  have hq := ((S.search (firstNumberIndex S {fav,riv} r)).attained t j hit).2.2
  have jw : j=fav := by
    rcases hj with hj|hj
    · exact hj
    · have hj : j=riv := hj
      subst j
      rw [guard_eq,ite_eq_left output.2] at hq
      have hb := (abs_le.mp (score_bound t ht).2).2
      have hm := (referenceActivity_strictMono hν hTr).monotone (show t-r ≤ U by linarith)
      have cross : referenceActivity ν Tr 0 U=(Tr/Tf)*(χ+e) := by
        rw [← hU]
        unfold referenceActivity
        field_simp
        ring
      rw [cross] at hm
      dsimp [e] at *
      nlinarith
  subst j
  have hfq : χ-e ≤ referenceActivity ν Tf 0 (t-r) := by
    rw [guard_eq,ite_eq_left output.1] at hq
    have hb := (abs_le.mp (score_bound t ht).1).2
    linarith
  have hlow : passageTime ν Tf 0 (χ-e) ≤ t-r :=
    (qualification_iff hν hχm hχmT).mp hfq
  have start_bound := (abs_le.mp (score_bound r (by rw [cut]; exact ⟨le_rfl,htr⟩)).1).2
  rw [sub_self,referenceActivity_zero] at start_bound
  have gstart : guard r fav < 0 := by rw [guard_eq,ite_eq_left output.1]; dsimp [e] at *; linarith
  have contact : guard t fav=0 := firstContact_eq_zero htr
    (((S.search (firstNumberIndex S {fav,riv} r)).continuous_guard fav).mono
      (Icc_subset_Icc release ((S.search (firstNumberIndex S {fav,riv} r)).attained t fav hit).2.1))
    gstart hq (fun s hs hst ↦ (S.search (firstNumberIndex S {fav,riv} r)).earliest t fav hit s (release.trans hs) hst fav)
  have equality : activity t fav=requirement t fav := by
    rw [guard_eq,ite_eq_left output.1,shape t ht fav (by simp)] at contact
    linarith
  have hf := abs_le.mp (activity_bound t ht).1
  have hriv := abs_le.mp (activity_bound t ht).2
  have hc := abs_le.mp (requirement_bound t ht fav (by simp))
  have cross : referenceActivity ν Tr 0 (t-r)=(Tr/Tf)*referenceActivity ν Tf 0 (t-r) := by
    unfold referenceActivity
    field_simp
    ring
  have hprod := mul_le_mul_of_nonneg_left (show χ-e ≤ referenceActivity ν Tf 0 (t-r) by linarith) hratio
  have hprod' := mul_le_mul_of_nonneg_left (show referenceActivity ν Tf 0 (t-r) ≤ χ+e by linarith) hratio
  refine ⟨t,⟨by linarith,htU⟩,hit,?_⟩
  rw [abs_le]
  rw [cross] at hriv
  dsimp [e] at *
  constructor <;> nlinarith
end
end MindFormal.Judgment
