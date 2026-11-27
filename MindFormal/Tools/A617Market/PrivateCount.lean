import MindFormal.Tools.A617Market.TwoBits
import MindFormal.Tools.ConditionalMassResponse

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def classCount {N : ℕ} (v : Fin N → Bool) : ℕ := ∑ i,(v i).toNat

def classWeight {N : ℕ} (p : Fin N → ℝ) (v : Fin N → Bool) : ℝ :=
  ∏ i,if v i then p i else 1-p i

theorem classWeight_positive {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i,0<p i ∧ p i<1) (v : Fin N → Bool) : 0<classWeight p v := by
  apply Finset.prod_pos
  intro i _
  split_ifs <;> linarith [(hp i).1,(hp i).2]

theorem two_counts_in_each_private_class {N : ℕ} (hN : 2≤N) (i : Fin N) (b : Bool) :
    ∃ v w : Fin N → Bool,v i=b ∧ w i=b ∧ classCount v<classCount w := by
  have hc : 1<Fintype.card (Fin N) := by simpa using (show 1<N by omega)
  obtain ⟨j,hji⟩ := Fintype.exists_ne_of_one_lt_card hc i
  let v : Fin N → Bool := fun k ↦ if k=i then b else false
  let w : Fin N → Bool := fun k ↦ if k=j then true else v k
  refine ⟨v,w,by simp [v],by simp [w,Ne.symm hji,v],?_⟩
  have hv : classCount v=b.toNat := by
    have he (k : Fin N) : (v k).toNat=if k=i then b.toNat else 0 := by
      by_cases hk : k=i <;> simp [v,hk]
    simp [classCount,he]
  have hw : classCount w=b.toNat+1 := by
    have he (k : Fin N) : (w k).toNat=(v k).toNat+(if k=j then 1 else 0) := by
      by_cases hk : k=j
      · subst k; simp [w,v,hji]
      · simp [w,hk]
    simpa only [classCount,he,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] using congrArg (fun q : ℕ ↦ q+1) hv
  rw [hv,hw]
  omega

/-- Positive variance remains even after revealing a buyer's own bit.
The private-record channel may carry arbitrary input and innovation data,
but its conditional law is class-dependent only through that own bit. -/
theorem private_class_variance_positive {N : ℕ} (hN : 2≤N)
    (p : Fin N → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (h : ℕ → ℝ) (hh : StrictMono h) (i : Fin N) (b : Bool) :
    0<ConditionalMassResponse.variance
      (fun v : Fin N → Bool ↦ if v i=b then classWeight p v else 0)
      (fun v ↦ h (classCount v)) := by
  obtain ⟨v,w,hv,hw,hcount⟩ := two_counts_in_each_private_class hN i b
  have hn (s : Fin N → Bool) :
      0≤(if s i=b then classWeight p s else 0) := by
    split_ifs
    · exact (classWeight_positive p hp s).le
    · exact le_rfl
  have hpv : 0<(if v i=b then classWeight p v else 0) := by
    rw [ite_eq_left hv]; exact classWeight_positive p hp v
  have hpw : 0<(if w i=b then classWeight p w else 0) := by
    rw [ite_eq_left hw]; exact classWeight_positive p hp w
  have ht : 0<∑ s : Fin N → Bool,if s i=b then classWeight p s else 0 :=
    Finset.sum_pos' (fun s _ ↦ hn s) ⟨v,Finset.mem_univ _,hpv⟩
  exact ConditionalMassResponse.variance_pos_of_two _ _ hn ht v w hpv hpw (ne_of_lt (hh hcount))

/-- Even an arbitrary measurable full private record cannot decode the
count-separating accepted law. The two conditional record laws are the
entire private input/innovation records, not a replacement bit instrument. -/
theorem private_record_no_decoder {N : ℕ} (hN : 2≤N) (i : Fin N)
    {T : Type*} [MeasurableSpace T] (R : Bool → Measure T)
    [∀ b,IsProbabilityMeasure (R b)] (h : ℕ → ℝ) (hh : StrictMono h) :
    ¬∃ decode : T → ℝ,∀ v : Fin N → Bool,
      ∀ᵐ z ∂ R (v i),decode z=h (classCount v) := by
  rintro ⟨decode,hd⟩
  obtain ⟨v,w,hv,hw,hcount⟩ := two_counts_in_each_private_class hN i false
  have hv' := hd v
  have hw' := hd w
  rw [hv] at hv'
  rw [hw] at hw'
  obtain ⟨z,hz,hz'⟩ := (hv'.and hw').exists
  exact (ne_of_lt (hh hcount)) (hz.symm.trans hz')

/-- The full-record Bayes fiber has positive variance. Conditional
independence says precisely that its likelihood depends only on the owner's
bit. Zero-likelihood bits are allowed; positive evidence suffices. This is
pointwise in the entire record, so additional private observations are kept. -/
theorem private_posterior_variance_positive {N : ℕ} (hN : 2≤N)
    (p : Fin N → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (h : ℕ → ℝ) (hh : StrictMono h) (i : Fin N)
    (likelihood : Bool → ℝ) (hn : ∀ b,0≤likelihood b)
    (hevidence : ∃ b,0<likelihood b) :
    0<ConditionalMassResponse.variance
      (fun v : Fin N → Bool ↦ classWeight p v*likelihood (v i))
      (fun v ↦ h (classCount v)) := by
  obtain ⟨b,hb⟩ := hevidence
  obtain ⟨v,w,hv,hw,hcount⟩ := two_counts_in_each_private_class hN i b
  have hnonneg (s : Fin N → Bool) : 0≤classWeight p s*likelihood (s i) :=
    mul_nonneg (classWeight_positive p hp s).le (hn _)
  have hpv : 0<classWeight p v*likelihood (v i) := by
    rw [hv]
    exact mul_pos (classWeight_positive p hp v) hb
  have hpw : 0<classWeight p w*likelihood (w i) := by
    rw [hw]
    exact mul_pos (classWeight_positive p hp w) hb
  have ht : 0<∑ s : Fin N → Bool,classWeight p s*likelihood (s i) :=
    Finset.sum_pos' (fun s _ ↦ hnonneg s) ⟨v,Finset.mem_univ _,hpv⟩
  exact ConditionalMassResponse.variance_pos_of_two _ _ hnonneg ht v w hpv hpw
    (ne_of_lt (hh hcount))

theorem count_identified {h : ℕ → ℝ} (hh : StrictMono h) {N : ℕ}
    {v w : Fin N → Bool} : h (classCount v)=h (classCount w) ↔ classCount v=classCount w :=
  hh.injective.eq_iff

end
end MindFormal.A617Market
