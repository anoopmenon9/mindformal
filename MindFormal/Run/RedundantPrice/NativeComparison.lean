import MindFormal.Run.RedundantPrice.Aggregate
import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Tools.ContractCompletion.Probability

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- This is the actual optional native event, including deferral. -/
def record (R : PhysicalGlobalData N n T Λ) (H : ℝ) (k : ℕ) : Option (ℝ × Fin N) :=
  ((R.native H false).search k).event

/-- Complete first-hit windows, including every qualified rival and the actual release.
The error input here is the deterministic consequence of a full state certificate. -/
theorem native_window (R : PhysicalGlobalData N n T Λ) (H : ℝ) (k : ℕ)
    (X E : ℝ → Fin N → ℝ) (w : Fin N) (L U : ℝ)
    (he : ∀ t ∈ Icc L U,∀ i,
      |R.reads.scores false (R.realPath t) i-X t i| ≤ E t i)
    (hr : (R.native H false).release k ≤ U) (hU : U ≤ H)
    (hout : R.reads.outputs w=true)
    (before : ∀ t,(R.native H false).release k ≤ t → t < L → ∀ j,
      R.reads.outputs j=true → X t j+E t j < R.reads.actionBar)
    (before_error : ∀ t,(R.native H false).release k ≤ t → t < L → ∀ j,
      |R.reads.scores false (R.realPath t) j-X t j| ≤ E t j)
    (qualifies : R.reads.actionBar ≤ X U w-E U w)
    (dominates : ∀ t ∈ Icc L U,∀ j,j ≠ w → R.reads.outputs j=true →
      X t j+E t j < X t w-E t w) (hLU : L ≤ U) :
    ∃ t ∈ Icc L U,record R H k=some (t,w) := by
  have guard (t : ℝ) (j : Fin N) : R.reads.guards false (R.realPath t) j=
      if R.reads.outputs j then
        R.reads.scores false (R.realPath t) j-R.reads.actionBar else -1 := rfl
  apply native_first_certificate ((R.native H false).search k) w hr hU
  · intro t hrt htL j
    rw [guard]
    split_ifs with hj
    · have hh := before_error t hrt htL j
      linarith [(abs_le.mp hh).2,before t hrt htL j hj]
    · norm_num
  · rw [guard,ite_eq_left hout]
    linarith [(abs_le.mp (he U ⟨hLU,le_rfl⟩ w)).1]
  · intro t ht j hj hq
    rw [guard] at hq
    have hjout : R.reads.outputs j=true := by
      split_ifs at hq with h
      · exact h
      · norm_num at hq
    have hd := dominates t ht j hj hjout
    have hw := he t ht w
    have hje := he t ht j
    rw [ite_eq_left hjout] at hq
    refine ⟨?_,by linarith [(abs_le.mp hw).1,(abs_le.mp hje).2]⟩
    rw [guard,ite_eq_left hout]
    linarith [(abs_le.mp hw).1,(abs_le.mp hje).2]

/-- At a release the exact priority domain is retained, including ties. -/
theorem release_iff (R : PhysicalGlobalData N n T Λ) (H : ℝ) (k : ℕ) (r : ℝ) (w : Fin N)
    (hr : (R.native H false).release k=r) (hrH : r ≤ H) :
    record R H k=some (r,w) ↔ R.reads.outputs w=true ∧
      R.reads.actionBar ≤ R.reads.scores false (R.realPath r) w ∧
      (∀ j,R.reads.outputs j=true → R.reads.scores false (R.realPath r) j ≤
        R.reads.scores false (R.realPath r) w) ∧
      (∀ j,R.reads.outputs j=true → R.reads.scores false (R.realPath r) j=
        R.reads.scores false (R.realPath r) w → w ≤ j) := by
  let S := (R.native H false).search k
  have guard (j : Fin N) : R.reads.guards false (R.realPath r) j=
      if R.reads.outputs j then
        R.reads.scores false (R.realPath r) j-R.reads.actionBar else -1 := rfl
  constructor
  · intro he
    have hq := (S.attained r w he).2.2
    rw [guard] at hq
    have hw : R.reads.outputs w=true := by
      split_ifs at hq with h
      · exact h
      · norm_num at hq
    rw [ite_eq_left hw] at hq
    refine ⟨hw,by linarith,?_,?_⟩
    · intro j hj
      by_cases hb : R.reads.actionBar ≤ R.reads.scores false (R.realPath r) j
      · exact S.maximal r w he j (by rw [guard,ite_eq_left hj]; linarith)
      · linarith
    · intro j hj heq
      exact S.priority r w he j (by rw [guard,ite_eq_left hj,heq]; linarith) heq
  · rintro ⟨hw,hq,hm,hp⟩
    apply (native_event_iff S w).mpr
    refine ⟨hr.le,hrH,by rw [guard,ite_eq_left hw]; linarith,?_,?_,?_⟩
    · intro t ht htr j
      rw [hr] at ht
      linarith
    · intro j hj
      rw [guard] at hj
      have ho : R.reads.outputs j=true := by
        split_ifs at hj with h
        · exact h
        · norm_num at hj
      exact hm j ho
    · intro j hj heq
      rw [guard] at hj
      have ho : R.reads.outputs j=true := by
        split_ifs at hj with h
        · exact h
        · norm_num at hj
      exact hp j ho heq

/-- Thin-strip transfer on a matched release. Qualification and all other outputs
are charged on good; accepting ties are not asserted in the inner strict event. -/
theorem probability_enclosure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → PhysicalGlobalData N n T Λ) (H : ℝ) (k : ℕ) (r : Ω → ℝ)
    (a d : Fin N) (D ED : Ω → ℝ) (good : Set Ω) (failure : ℝ)
    (hgood : MeasurableSet good) (mass : 1-failure ≤ μ.real good)
    (hD : Measurable D) (hED : Measurable ED)
    (hact : MeasurableSet {ω | record (R ω) H k=some (r ω,a)})
    (release : ∀ ω ∈ good,((R ω).native H false).release k=r ω ∧ r ω ≤ H)
    (outputs : ∀ ω ∈ good,(R ω).reads.outputs a=true ∧ (R ω).reads.outputs d=true)
    (error : ∀ ω ∈ good,
      |((R ω).reads.scores false ((R ω).realPath (r ω)) a-
        (R ω).reads.scores false ((R ω).realPath (r ω)) d)-D ω| ≤ ED ω)
    (qualifies : ∀ ω ∈ good,(R ω).reads.actionBar ≤
      max ((R ω).reads.scores false ((R ω).realPath (r ω)) a)
        ((R ω).reads.scores false ((R ω).realPath (r ω)) d))
    (rivals : ∀ ω ∈ good,∀ j,j ≠ a → j ≠ d → (R ω).reads.outputs j=true →
      (R ω).reads.scores false ((R ω).realPath (r ω)) j <
        max ((R ω).reads.scores false ((R ω).realPath (r ω)) a)
          ((R ω).reads.scores false ((R ω).realPath (r ω)) d)) :
    max 0 (μ.real {ω | ED ω < D ω}-failure) ≤
      μ.real {ω | record (R ω) H k=some (r ω,a)} ∧
    μ.real {ω | record (R ω) H k=some (r ω,a)} ≤
      min 1 (μ.real {ω | -ED ω ≤ D ω}+failure) := by
  apply ContractCompletion.clipped_probability μ good {ω | ED ω < D ω}
    {ω | record (R ω) H k=some (r ω,a)} {ω | -ED ω ≤ D ω}
    hgood (measurableSet_lt hED hD) hact (measurableSet_le hED.neg hD) failure mass
  · intro ω hω
    have hg := hω.1
    have hstrict : ED ω < D ω := hω.2
    have hd : (R ω).reads.scores false ((R ω).realPath (r ω)) d <
        (R ω).reads.scores false ((R ω).realPath (r ω)) a := by
      linarith [(abs_le.mp (error ω hg)).1]
    have hmax := max_eq_left hd.le
    have hq := qualifies ω hg
    rw [hmax] at hq
    have hrv (j : Fin N) (hja : j ≠ a) (hjd : j ≠ d)
        (hj : (R ω).reads.outputs j=true) :
        (R ω).reads.scores false ((R ω).realPath (r ω)) j <
          (R ω).reads.scores false ((R ω).realPath (r ω)) a := by
      simpa only [hmax] using rivals ω hg j hja hjd hj
    apply (release_iff (R ω) H k (r ω) a (release ω hg).1 (release ω hg).2).mpr
    refine ⟨(outputs ω hg).1,hq,?_,?_⟩
    · intro j hj
      by_cases hja : j=a
      · subst j; rfl
      by_cases hjd : j=d
      · subst j; exact hd.le
      exact (hrv j hja hjd hj).le
    · intro j hj heq
      by_cases hja : j=a
      · subst j; rfl
      by_cases hjd : j=d
      · subst j; exact False.elim (ne_of_lt hd heq)
      exact False.elim (ne_of_lt (hrv j hja hjd hj) heq)
  · intro ω hω
    have hh := (release_iff (R ω) H k (r ω) a (release ω hω.1).1
      (release ω hω.1).2).mp hω.2
    have hd := hh.2.2.1 d (outputs ω hω.1).2
    change -ED ω ≤ D ω
    linarith [(abs_le.mp (error ω hω.1)).2]

end
end MindFormal.RedundantPrice
