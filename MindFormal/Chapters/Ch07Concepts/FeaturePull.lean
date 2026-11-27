import MindFormal.Chapters.Ch07Concepts.TargetAlgebra
import MindFormal.Chapters.Ch07Concepts.CriterionComparisons
import MindFormal.Chapters.Ch07.CoupledRecall
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Complete feature-pool algebra and the native calibrated common-response comparison.
No additional run or response interface is introduced. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- 10.27 clause 1; ORDER L41. P: the complete transformed charges J and their
return increments dJ at any moving state, floor f, offset g and feature i.
E: both complete pools are positive. The target rises exactly when its share
improves and its returned charge clears the activity offset; no part is held. -/
theorem target_rise {C : Type*} [Fintype C]
    (J dJ : C → ℝ) (f g : ℝ) (i : C)
    (hP : 0 < pool f J) (hQ : 0 < pool f (fun j ↦ J j + dJ j)) :
    normalizedTarget f g J i < normalizedTarget f g (fun j ↦ J j + dJ j) i ↔
      J i / pool f J * (∑ j, dJ j) < dJ i ∧
      g * pool f (fun j ↦ J j + dJ j) < J i + dJ i := by
  have hp : pool f (fun j ↦ J j+dJ j) = pool f J + ∑ j,dJ j := by
    simp [pool, Finset.sum_add_distrib]; ring
  have hs : J i / pool f J < (J i+dJ i) / pool f (fun j ↦ J j+dJ j) ↔
      J i / pool f J * (∑ j,dJ j) < dJ i := by
    rw [lt_div_iff₀ hQ, hp]
    have hid : J i / pool f J * pool f J = J i := div_mul_cancel₀ _ hP.ne'
    constructor <;> intro h <;> nlinarith
  change max (J i / pool f J-g) 0 <
    max ((J i+dJ i)/pool f (fun j ↦ J j+dJ j)-g) 0 ↔ _
  rw [max_lt_iff]
  constructor
  · intro h
    have hbranch := h.2
    rw [lt_max_iff] at hbranch
    have hg : g < (J i+dJ i)/pool f (fun j ↦ J j+dJ j) := by
      rcases hbranch with hbranch | hbranch <;> linarith
    have he := (clip_lt_clip_iff hg).mp (max_lt_iff.mpr h)
    exact ⟨hs.mp he, (lt_div_iff₀ hQ).mp hg⟩
  · rintro ⟨hshare,hactive⟩
    exact max_lt_iff.mp ((clip_lt_clip_iff ((lt_div_iff₀ hQ).mpr hactive)).mpr
      (hs.mpr hshare))

/-- 10.27 clause 4; ORDER L41. P: two complete baseline share vectors,
the common normalized return pattern p, fraction v and offset g. E: 0≤v≤1
and the baseline feature shares clear g. The sum of squared target differences
contracts by (1−v)^2, with equality when both returned branches stay active.
This is the finite Euclidean target statement; activities retain their lag. -/
theorem within_contraction {C : Type*} [Fintype C]
    (a b p : C → ℝ) (g v : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
    (ha : ∀ i,g ≤ a i) (hb : ∀ i,g ≤ b i) :
    (∑ i,(max ((1-v)*(a i-g)+v*(p i-g)) 0 -
      max ((1-v)*(b i-g)+v*(p i-g)) 0)^2) ≤
      (1-v)^2 * ∑ i,(max (a i-g) 0-max (b i-g) 0)^2 ∧
    ((∀ i,0 ≤ (1-v)*(a i-g)+v*(p i-g)) →
      (∀ i,0 ≤ (1-v)*(b i-g)+v*(p i-g)) →
      (∑ i,(max ((1-v)*(a i-g)+v*(p i-g)) 0 -
        max ((1-v)*(b i-g)+v*(p i-g)) 0)^2) =
        (1-v)^2 * ∑ i,(max (a i-g) 0-max (b i-g) 0)^2) := by
  have he i : ((1-v)*(a i-g)+v*(p i-g))-
      ((1-v)*(b i-g)+v*(p i-g)) = (1-v)*((a i-g)-(b i-g)) := by ring
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [max_eq_left (sub_nonneg.mpr (ha i)), max_eq_left (sub_nonneg.mpr (hb i))]
    have h := abs_max_sub_max_le_abs ((1-v)*(a i-g)+v*(p i-g))
      ((1-v)*(b i-g)+v*(p i-g)) 0
    rw [he i, abs_mul, abs_of_nonneg (by linarith [hv.2] : 0 ≤ 1-v)] at h
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa only [mul_pow,sq_abs] using hs
  · intro h1 h2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [max_eq_left (h1 i),max_eq_left (h2 i),
      max_eq_left (sub_nonneg.mpr (ha i)),max_eq_left (sub_nonneg.mpr (hb i)),he i]
    ring

/-- 10.27 clause 5; ORDER L41. P: the finite baseline difference d and
return-pattern difference p, and realized reference fraction w. E: none for
the exact squared Euclidean identity. Its signed expression is equivalent
to widening, at every finite read. This is BF1.5's held comparison; native
perturbations require the separate full continuation margins of clause 9. -/
theorem across_widening {C : Type*} [Fintype C] (d p : C → ℝ) (w : ℝ) :
    (∑ i,((1-w)*d i+w*p i)^2)-(∑ i,(d i)^2) =
      2*w*(∑ i,d i*(p i-d i))+w^2*(∑ i,(p i-d i)^2) ∧
    ((∑ i,(d i)^2) < (∑ i,((1-w)*d i+w*p i)^2) ↔
      0 < 2*w*(∑ i,d i*(p i-d i))+w^2*(∑ i,(p i-d i)^2)) := by
  have he : (∑ i,((1-w)*d i+w*p i)^2)-(∑ i,(d i)^2) =
      2*w*(∑ i,d i*(p i-d i))+w^2*(∑ i,(p i-d i)^2) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact ⟨he,by constructor <;> intro h <;> linarith only [h,he]⟩

/-- 10.28 clause 1; ORDER L41. P: an admitted instance I, actual input u,
focus q and state s, concept h and feature i. E: the entire concept receiver
row is zero, feature presence and concept activity are positive, the receiver
drive is nonnegative. Both writers and the actual surprise-dependent gain
remain. The complete forward drift is strictly positive, with no pathwise
monotonicity conclusion about the nonzero relation innovations. -/
theorem forward_zero_row {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (h i : Fin N)
    (hrow : ∀ j,mindRelation s h j=0)
    (hp : 0 < I.presence (mindTrace s i)) (hx : 0 < mindActivity s h)
    (he : 0 ≤ I.drive (u h) (q h) (mindValue s h)) :
    0 < assembledDrift I.drift u q s (.inl (h,i)) := by
  rw [relation_drift_eq]
  have hg : 0 < currentGain I.drift u s := A.gain_positive _ (fun _ _ ↦ abs_nonneg _)
  apply mul_pos hg
  simp only [structuralBracket,hrow,zero_mul,Finset.sum_const_zero,sub_zero]
  have hβ := A.binding_positive
  have hβ1 := A.binding_lt_one
  change 0 < I.drift.β at hβ
  change I.drift.β < 1 at hβ1
  exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by linarith) hp.le) he)
    (mul_pos (mul_pos hβ hx) hp)

/-- 10.28 clause 2; ORDER L41. P: the same complete instance and moving
state, now selecting the feature receiver and concept sender. E: its full
receiver row starts at zero, concept presence and feature activity are
positive, its drive nonnegative. The reverse complete drift is positive.
The two signs use their own receivers and imply no equality of strengths. -/
theorem return_zero_row {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (h i : Fin N)
    (hrow : ∀ j,mindRelation s i j=0)
    (hp : 0 < I.presence (mindTrace s h)) (hx : 0 < mindActivity s i)
    (he : 0 ≤ I.drive (u i) (q i) (mindValue s i)) :
    0 < assembledDrift I.drift u q s (.inl (i,h)) :=
  forward_zero_row A u q s i h hrow hp hx he

/-- 10.28 clause 4; ORDER L41. P: feedback charges L0,L1 and complete
remaining pools P0,P1 at two moving read states. E: positive pools and
nonnegative charges, the common pattern/baseline being the comparison's
holds. The pull fraction increases exactly when relative feedback charge
increases. No link strength, gain, or calendar is silently held fixed. -/
theorem relative_feedback {P0 P1 L0 L1 : ℝ} (hP0 : 0 < P0)
    (hP1 : 0 < P1) (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1) :
    L0/(P0+L0) < L1/(P1+L1) ↔ L0/P0 < L1/P1 := by
  rw [div_lt_div_iff₀ (by linarith : 0 < P0+L0) (by linarith : 0 < P1+L1),
    div_lt_div_iff₀ hP0 hP1]
  constructor <;> intro h <;> nlinarith

/-- 10.27 clause 2; ORDER L41. P: all transformed charges and return
increments, floor and offset, at any moving state. E: positive complete pools.
BF1.1 retains every receiver in the denominator and the outer clipping. -/
theorem target_increment {C : Type*} [Fintype C]
    (J dJ : C → ℝ) (f g : ℝ) (i : C)
    (hP : pool f J ≠ 0) (hQ : pool f (fun j ↦ J j+dJ j) ≠ 0) :
    (J i+dJ i)/pool f (fun j ↦ J j+dJ j)-J i/pool f J =
      (pool f J*dJ i-J i*(∑ j,dJ j))/(pool f J*pool f (fun j ↦ J j+dJ j)) ∧
    normalizedTarget f g (fun j ↦ J j+dJ j) i-normalizedTarget f g J i =
      max ((J i+dJ i)/pool f (fun j ↦ J j+dJ j)-g) 0-max (J i/pool f J-g) 0 := by
  have hp : pool f (fun j ↦ J j+dJ j)=pool f J+∑ j,dJ j := by
    simp [pool,Finset.sum_add_distrib]; ring
  exact ⟨by
    rw [hp]
    exact (margin_share_increment (J i) (pool f J) (dJ i) (∑ j,dJ j) 0 hP
      (hp ▸ hQ)).2, rfl⟩

/-- 10.27 clause 3; ORDER L41. P: complete baseline and nonnegative return
charges, positive floor and receiver i. E: positive total return charge.
The returned share is the stated convex mixture with normalized return
pattern; its fraction lies strictly between zero and one. -/
theorem return_mixture {C : Type*} [Fintype C]
    (J dJ : C → ℝ) (f : ℝ) (i : C) (hf : 0 < f)
    (hJ : ∀ j,0 ≤ J j) (hd : ∀ j,0 ≤ dJ j) (hL : 0 < ∑ j,dJ j) :
    let v := (∑ j,dJ j)/(pool f J+∑ j,dJ j)
    0 < v ∧ v < 1 ∧
    (J i+dJ i)/pool f (fun j ↦ J j+dJ j) =
      (1-v)*(J i/pool f J)+v*(dJ i/(∑ j,dJ j)) ∧
    (∑ j,dJ j/(∑ k,dJ k))=1 ∧ (∀ j,0 ≤ dJ j/(∑ k,dJ k)) := by
  intro v
  have hp := pool_pos f J hf hJ
  have hq : 0 < pool f J+∑ j,dJ j := by linarith
  have he : pool f (fun j ↦ J j+dJ j)=pool f J+∑ j,dJ j := by
    simp [pool,Finset.sum_add_distrib]; ring
  refine ⟨div_pos hL hq,(div_lt_one hq).mpr (by linarith),?_,?_,
    fun j ↦ div_nonneg (hd j) hL.le⟩
  · rw [he]
    dsimp [v]
    field_simp
    ring
  · rw [← Finset.sum_div,div_self hL.ne']

/-- 10.27 clause 7; ORDER L41. P: the across/within full learning
applications, acquired response codes and their complete retained-record
windows. E: contained corridors, input holds, sequential release and winner
margins (including feature projection, retained-slot and value errors), and
distinct DIFFERENT/SAME outputs. The original native response probabilities
have gap at least 1−epsilonAcross−epsilonWithin, positive under the printed
budget test. The reference distance calibration is part of these margins;
a feature distance is never substituted for an emitted response. -/
theorem calibrated_native_gap {Ω : Type*} [MeasurableSpace Ω] {N n K : ℕ}
    {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (C : Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 2 → Ω → Fin K → Fin N) (lo hi : Fin 2 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (query : Fin K) (different same : Fin N) (distinct : different ≠ same)
    (across : ∀ z,label 0 z query=different) (within : ∀ z,label 1 z query=same) :
    let p := fun i ↦ (C i).run.data.μ.real {z |
      (Concepts.consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z query=
        Sum.inl different}
    (∀ i,∀ᵐ z∂(C i).run.data.μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    1-(C 0).control.failure≤p 0 ∧ p 1≤(C 1).control.failure ∧
    1-(C 0).control.failure-(C 1).control.failure≤p 0-p 1 ∧
    ((C 0).control.failure+(C 1).control.failure<1 → p 1<p 0) := by
  intro p
  have hs i := Concepts.native_criterion_probability (C i) (contained i) (input i)
    (label i) (lo i) (hi i) (w i) (initial i) (next i)
    (fun _ v ↦ v query=Sum.inl different)
  have ha : {z | (Concepts.consecutivePlan (C 0).run K (label 0) (lo 0) (hi 0)).label z query=
      Sum.inl different}=Set.univ := by ext z; simp [Concepts.consecutivePlan,across]
  have hb : {z | (Concepts.consecutivePlan (C 1).run K (label 1) (lo 1) (hi 1)).label z query=
      Sum.inl different}=∅ := by
    ext z
    simp [Concepts.consecutivePlan,within,Ne.symm distinct]
  have pa := abs_le.mp (hs 0).2
  have pb := abs_le.mp (hs 1).2
  rw [ha,probReal_univ] at pa
  rw [hb,measureReal_empty] at pb
  change -(C 0).control.failure≤p 0-1 ∧ p 0-1≤(C 0).control.failure at pa
  change -(C 1).control.failure≤p 1-0 ∧ p 1-0≤(C 1).control.failure at pb
  exact ⟨fun i ↦ (hs i).1,by linarith,by linarith,by linarith,fun h ↦ by linarith⟩

end
end MindFormal.Concepts
