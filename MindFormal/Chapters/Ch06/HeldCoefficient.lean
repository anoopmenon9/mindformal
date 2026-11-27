import MindFormal.Chapters.Ch06.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.14 (SF7)-(SF8), (SF5)-(SF6): the held-coefficient comparison read on the continuing-learning
reference and the actual mind. Coefficient intervals certified along the reference (the
within-set links, each member's remaining raw support and the external load, every signed
coefficient change paid) give SF8's simultaneous target envelopes; a low region inward for the
upper envelope is invariant and gives SF5's pullback with that envelope, a high region inward
for the lower envelope gives SF6's recruitment; the corridor then carries both to the actual
noisy mind with its error and failure probability.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.propDecidable

theorem transform_monotone (ψ : InputTransform) : Monotone ψ.ψ := by
  intro a b hab
  rcases le_or_gt b 0 with hb | hb
  · rw [ψ.zero_of_nonpos a (hab.trans hb), ψ.zero_of_nonpos b hb]
  · rcases le_or_gt a 0 with ha | ha
    · rw [ψ.zero_of_nonpos a ha]; exact ψ.nonneg b
    · exact ψ.increasing.monotoneOn ha hb hab

/-- SF8: the upper envelope of a member's target at total new activity X: upper useful input
against the lower external load and the other members' lower inputs. -/
def sf8Upper (ψ : ℝ → ℝ) (g : ℝ) (M : ℕ) (Wl Wh Il Ih Hl : ℝ) (X : ℝ) : ℝ :=
  max (ψ (Ih + Wh * X) / (Hl + ψ (Ih + Wh * X) + ((M : ℝ) - 1) * ψ (Il + Wl * X)) - g) 0

/-- SF8: the lower envelope: lower useful input against the upper external load and the other
members' upper inputs. -/
def sf8Lower (ψ : ℝ → ℝ) (g : ℝ) (M : ℕ) (Wl Wh Il Ih Hh : ℝ) (X : ℝ) : ℝ :=
  max (ψ (Il + Wl * X) / (Hh + ψ (Il + Wl * X) + ((M : ℝ) - 1) * ψ (Ih + Wh * X)) - g) 0

/-- SF8 at one state: a member's normalized target lies between the shares of the extreme useful
inputs against the extreme external loads and the other members' extreme inputs. -/
theorem share_envelope {N : ℕ} {σ g : ℝ} (S : Finset (Fin N)) {i : Fin N} (hi : i ∈ S)
    (Jv : Fin N → ℝ) (hJ : ∀ j, 0 ≤ Jv j) {Jlo Jhi Hlo Hhi : ℝ} (hJlo : 0 ≤ Jlo) (hHlo : 0 < Hlo)
    (hJS : ∀ j ∈ S, Jlo ≤ Jv j ∧ Jv j ≤ Jhi)
    (hH : Hlo ≤ σ + ∑ j ∈ Finset.univ \ S, Jv j ∧ σ + ∑ j ∈ Finset.univ \ S, Jv j ≤ Hhi) :
    max (Jlo / (Hhi + Jlo + ((S.card : ℝ) - 1) * Jhi) - g) 0 ≤ normalizedTarget σ g Jv i ∧
      normalizedTarget σ g Jv i ≤
        max (Jhi / (Hlo + Jhi + ((S.card : ℝ) - 1) * Jlo) - g) 0 := by
  set Hx := σ + ∑ j ∈ Finset.univ \ S, Jv j with hHx
  set Rr := ∑ j ∈ S.erase i, Jv j with hRr
  have hpool : pool σ Jv = Hx + Jv i + Rr := by
    unfold pool
    have h1 := Finset.sum_sdiff (Finset.subset_univ S) (f := Jv)
    have h2 := Finset.add_sum_erase S Jv hi
    rw [hHx, hRr]
    linarith
  have hcard : ((S.erase i).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩)]
    simp
  have hRlo : ((S.card : ℝ) - 1) * Jlo ≤ Rr := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ (hJS j (Finset.mem_of_mem_erase hj)).1
  have hRhi : Rr ≤ ((S.card : ℝ) - 1) * Jhi := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ (hJS j (Finset.mem_of_mem_erase hj)).2
  have hR0 : 0 ≤ Rr := Finset.sum_nonneg fun j _ ↦ hJ j
  have hHx : 0 < Hx := lt_of_lt_of_le hHlo hH.1
  have hai := hJS i hi
  have hHhi : 0 < Hhi := lt_of_lt_of_le hHx hH.2
  have hd : 0 < Hx + Jv i + Rr := by linarith [hJ i]
  have hc1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hJhi : 0 ≤ Jhi := (hJ i).trans hai.2
  have hdl : 0 < Hhi + Jlo + ((S.card : ℝ) - 1) * Jhi := by nlinarith
  have hdh : 0 < Hlo + Jhi + ((S.card : ℝ) - 1) * Jlo := by nlinarith
  unfold normalizedTarget
  rw [hpool]
  constructor
  · apply max_le_max _ le_rfl
    apply sub_le_sub_right
    rw [div_le_div_iff₀ hdl hd]
    nlinarith [hJ i]
  · apply max_le_max _ le_rfl
    apply sub_le_sub_right
    rw [div_le_div_iff₀ hd hdh]
    nlinarith [hJ i]

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] {d : MindDriftData (Fin N) n T Λ}
  {H : ℝ≥0}

/-- 11.14 (SF7): the complete raw input of content j along a verified continuing reference. -/
def LearningReference.raw (R : LearningReference d H) (j : Fin N) (s : ℝ) : ℝ :=
  rawInput (fun l ↦ d.drive (R.input s l) (R.mode s l)
      (mindValue (R.path.IccExtend H.coe_nonneg s) l))
    (fun l ↦ d.residue (mindTrace (R.path.IccExtend H.coe_nonneg s) l))
    (mindRelation (R.path.IccExtend H.coe_nonneg s))
    (mindActivity (R.path.IccExtend H.coe_nonneg s)) j

/-- 11.14 (SF8): the total new activity of a set S along a reference. -/
def LearningReference.total (R : LearningReference d H) (S : Finset (Fin N)) (s : ℝ) : ℝ :=
  ∑ k ∈ S, R.path.IccExtend H.coe_nonneg s (.inr (.inl k))

/-- SF7-SF8, certified along the reference at time s: every within-set link in [W⁻,W⁺], every
member's remaining raw support (its complete raw input less its within-set inputs) in [I⁻,I⁺],
and the external load (the floor and every outside content's transformed input) in [H⁻,H⁺]. -/
def CoefficientIntervals (R : LearningReference d H) (S : Finset (Fin N))
    (Wl Wh Il Ih Hl Hh : ℝ) (s : ℝ) : Prop :=
  (∀ j ∈ S, ∀ k ∈ S, Wl ≤ mindRelation (R.path.IccExtend H.coe_nonneg s) j k ∧
    mindRelation (R.path.IccExtend H.coe_nonneg s) j k ≤ Wh) ∧
  (∀ j ∈ S, Il ≤ R.raw j s - ∑ k ∈ S, mindRelation (R.path.IccExtend H.coe_nonneg s) j k *
      R.path.IccExtend H.coe_nonneg s (.inr (.inl k)) ∧
    R.raw j s - ∑ k ∈ S, mindRelation (R.path.IccExtend H.coe_nonneg s) j k *
      R.path.IccExtend H.coe_nonneg s (.inr (.inl k)) ≤ Ih) ∧
  Hl ≤ d.activity.σ + ∑ l ∈ Finset.univ \ S,
      assembledInputs d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) l ∧
    d.activity.σ + ∑ l ∈ Finset.univ \ S,
      assembledInputs d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) l ≤ Hh

/-- 11.14 (SF8): under the certified coefficient intervals at time s, each member's complete
target lies between the lower and upper envelopes at the reference's total new activity. -/
theorem sf8_envelope (R : LearningReference d H) (S : Finset (Fin N)) {i : Fin N} (hi : i ∈ S)
    {Wl Wh Il Ih Hl Hh s : ℝ} (hHl : 0 < Hl) (hc : CoefficientIntervals R S Wl Wh Il Ih Hl Hh s) :
    sf8Lower d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hh (R.total S s) ≤ R.target i s ∧
      R.target i s ≤ sf8Upper d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hl (R.total S s) := by
  set st := R.path.IccExtend H.coe_nonneg s with hst
  set X := R.total S s with hX
  have hx0 : ∀ k, 0 ≤ st (.inr (.inl k)) := fun k ↦ (R.physical _).1 k
  have hmono := transform_monotone d.transform
  have hraw (j : Fin N) (hj : j ∈ S) :
      Il + Wl * X ≤ R.raw j s ∧ R.raw j s ≤ Ih + Wh * X := by
    have hI := hc.2.1 j hj
    have hlo : Wl * X ≤ ∑ k ∈ S, mindRelation st j k * st (.inr (.inl k)) := by
      rw [hX, LearningReference.total, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right (hc.1 j hj k hk).1 (hx0 k)
    have hhi : ∑ k ∈ S, mindRelation st j k * st (.inr (.inl k)) ≤ Wh * X := by
      rw [hX, LearningReference.total, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right (hc.1 j hj k hk).2 (hx0 k)
    constructor <;> linarith [hI.1, hI.2]
  have hJ : ∀ j, 0 ≤ assembledInputs d (R.input s) (R.mode s) st j :=
    fun _ ↦ d.transform.nonneg _
  have hJS : ∀ j ∈ S, d.transform.ψ (Il + Wl * X) ≤ assembledInputs d (R.input s) (R.mode s) st j ∧
      assembledInputs d (R.input s) (R.mode s) st j ≤ d.transform.ψ (Ih + Wh * X) := fun j hj ↦
    ⟨hmono (hraw j hj).1, hmono (hraw j hj).2⟩
  exact share_envelope S hi _ hJ (d.transform.nonneg _) hHl hJS hc.2.2

theorem sf8Upper_continuous {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ z, 0 ≤ ψ z) {g : ℝ} {M : ℕ}
    (hM : 1 ≤ M) {Wl Wh Il Ih Hl : ℝ} (hHl : 0 < Hl) :
    Continuous (sf8Upper ψ g M Wl Wh Il Ih Hl) := by
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hden : ∀ X, Hl + ψ (Ih + Wh * X) + ((M : ℝ) - 1) * ψ (Il + Wl * X) ≠ 0 := fun X ↦ by
    have := hψ0 (Ih + Wh * X)
    have := mul_nonneg hM1 (hψ0 (Il + Wl * X))
    linarith
  unfold sf8Upper
  exact (((hψ.comp (by fun_prop)).div (by fun_prop) hden).sub continuous_const).max
    continuous_const

theorem sf8Lower_continuous {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ0 : ∀ z, 0 ≤ ψ z) {g : ℝ} {M : ℕ}
    (hM : 1 ≤ M) {Wl Wh Il Ih Hh : ℝ} (hHh : 0 < Hh) :
    Continuous (sf8Lower ψ g M Wl Wh Il Ih Hh) := by
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hden : ∀ X, Hh + ψ (Il + Wl * X) + ((M : ℝ) - 1) * ψ (Ih + Wh * X) ≠ 0 := fun X ↦ by
    have := hψ0 (Il + Wl * X)
    have := mul_nonneg hM1 (hψ0 (Ih + Wh * X))
    linarith
  unfold sf8Lower
  exact (((hψ.comp (by fun_prop)).div (by fun_prop) hden).sub continuous_const).max
    continuous_const

theorem LearningReference.total_continuous (R : LearningReference d H) (S : Finset (Fin N)) :
    Continuous (R.total S) :=
  continuous_finsetSum _ fun _ _ ↦
    (continuous_apply _).comp (R.path.IccExtend H.coe_nonneg).continuous

theorem LearningReference.total_nonneg (R : LearningReference d H) (S : Finset (Fin N)) (s : ℝ) :
    0 ≤ R.total S s :=
  Finset.sum_nonneg fun k _ ↦ (R.physical _).1 k

/-- SF5-SF6 summed over a set: targets of every member at most (at least) c over (a,b] keep the
set's total new activity at most (at least) the held curve of the total toward |S|·c. -/
theorem total_curve (R : LearningReference d H) (S : Finset (Fin N)) {a b c : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ H) :
    ((∀ s ∈ Ioc a b, ∀ i ∈ S, R.target i s ≤ c) →
      R.total S b ≤ S.card * c + (R.total S a - S.card * c) * Real.exp (-d.activity.ν * (b - a))) ∧
    ((∀ s ∈ Ioc a b, ∀ i ∈ S, c ≤ R.target i s) →
      S.card * c + (R.total S a - S.card * c) * Real.exp (-d.activity.ν * (b - a)) ≤
        R.total S b) := by
  have he : S.card * c + (R.total S a - S.card * c) * Real.exp (-d.activity.ν * (b - a)) =
      ∑ i ∈ S, referenceActivity d.activity.ν c
        (R.path.IccExtend H.coe_nonneg a (.inr (.inl i))) (b - a) := by
    unfold referenceActivity LearningReference.total
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
  constructor
  · intro hc
    rw [he]
    exact Finset.sum_le_sum fun i hi ↦
      (learningReference_activity_bounds R i ha hab hb).2 fun s hs ↦ hc s hs i hi
  · intro hc
    rw [he]
    exact Finset.sum_le_sum fun i hi ↦
      (learningReference_activity_bounds R i ha hab hb).1 fun s hs ↦ hc s hs i hi

/-- 11.14 (SF8, SF5): the low region. With coefficient intervals certified along the reference on
[0,H], a starting total new activity at most X_b, the upper envelope increasing on [0,X_b] and
the low region inward (|S|·T₊(X_b)<X_b), the total stays at most X_b on [0,H] and every member
stays below the held curve toward T₊(X_b): SF5's pullback with the upper envelope. -/
theorem low_region_pullback (R : LearningReference d H) (S : Finset (Fin N)) (hS : S.Nonempty)
    (hψ : Continuous d.transform.ψ) {Wl Wh Il Ih Hl Hh Xb : ℝ} (hHl : 0 < Hl)
    (coeff : ∀ s ∈ Icc 0 (H : ℝ), CoefficientIntervals R S Wl Wh Il Ih Hl Hh s)
    (hX0 : R.total S 0 ≤ Xb)
    (inward : (S.card : ℝ) * sf8Upper d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hl Xb < Xb)
    (mono : MonotoneOn (sf8Upper d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hl) (Icc 0 Xb)) :
    let U := sf8Upper d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hl
    (∀ t ∈ Icc 0 (H : ℝ), R.total S t ≤ Xb) ∧
    ∀ i ∈ S, ∀ t ∈ Icc 0 (H : ℝ), R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) ≤
      U Xb + (R.path.IccExtend H.coe_nonneg 0 (.inr (.inl i)) - U Xb) *
        Real.exp (-d.activity.ν * t) := by
  intro U
  set ν := d.activity.ν with hνdef
  have hν : 0 < ν := d.activity.ν_pos
  have hM1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hXb0 : 0 ≤ Xb := (R.total_nonneg S 0).trans hX0
  have hUc : Continuous U := sf8Upper_continuous hψ d.transform.nonneg
    (Finset.card_pos.mpr hS) hHl
  have htc := R.total_continuous S
  have targ (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) (i : Fin N) (hi : i ∈ S) :
      R.target i s ≤ U (R.total S s) := (sf8_envelope R S hi hHl (coeff s hs)).2
  have hbar : Icc 0 (H : ℝ) ⊆ {t | R.total S t ≤ Xb} := by
    apply IsClosed.Icc_subset_of_forall_exists_gt
    · exact (isClosed_le htc continuous_const).inter isClosed_Icc
    · exact hX0
    · intro y hy z hz
      have hyH : y < H := hy.2.2
      set η := (Xb - S.card * U Xb) / (2 * S.card) with hη
      have hηpos : 0 < η := div_pos (by linarith) (by linarith)
      have hMη : (S.card : ℝ) * (U Xb + η) < Xb := by
        have : (S.card : ℝ) * η = (Xb - S.card * U Xb) / 2 := by
          rw [hη]; field_simp
        nlinarith
      obtain ⟨ζ, hζ, hUζ⟩ := Metric.continuous_iff.mp hUc Xb η hηpos
      obtain ⟨δ, hδ, htδ⟩ := Metric.continuous_iff.mp htc y ζ hζ
      set t := min (min (z : ℝ) (y + δ / 2)) H with htdef
      have hyt : y < t := lt_min (lt_min hz (by linarith)) hyH
      have htz : t ≤ z := (min_le_left _ _).trans (min_le_left _ _)
      have htH : t ≤ H := min_le_right _ _
      have hcap : ∀ s ∈ Ioc y t, ∀ i ∈ S, R.target i s ≤ U Xb + η := by
        intro s hs i hi
        have hs0 : s ∈ Icc 0 (H : ℝ) := ⟨hy.2.1.trans hs.1.le, hs.2.trans htH⟩
        refine (targ s hs0 i hi).trans ?_
        have hdist : dist s y < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
          have : s ≤ y + δ / 2 := hs.2.trans ((min_le_left _ _).trans (min_le_right _ _))
          linarith
        have hts := htδ s hdist
        rw [Real.dist_eq] at hts
        have hsl : R.total S s < Xb + ζ := by
          have := (abs_lt.mp hts).2
          have hy1 : R.total S y ≤ Xb := hy.1
          linarith
        rcases le_or_gt (R.total S s) Xb with hle | hgt
        · have := mono ⟨R.total_nonneg S s, hle⟩ ⟨hXb0, le_rfl⟩ hle
          linarith
        · have hd : dist (R.total S s) Xb < ζ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            linarith
          have := hUζ (R.total S s) hd
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).2]
      have hcurve := (total_curve R S hy.2.1 hyt.le htH).1 hcap
      have he1 : Real.exp (-ν * (t - y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have he0 := Real.exp_pos (-ν * (t - y))
      refine ⟨t, ?_, hyt, htz⟩
      change R.total S t ≤ Xb
      have hy1 : R.total S y ≤ Xb := hy.1
      nlinarith
  refine ⟨fun t ht ↦ hbar ht, fun i hi t ht ↦ ?_⟩
  have hb := (learningReference_activity_bounds R i (c := U Xb) le_rfl ht.1 ht.2).2 (fun s hs ↦ by
    have hs0 : s ∈ Icc 0 (H : ℝ) := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact (targ s hs0 i hi).trans (mono ⟨R.total_nonneg S s, hbar hs0⟩ ⟨hXb0, le_rfl⟩ (hbar hs0)))
  unfold referenceActivity at hb
  simpa using hb

/-- 11.14 (SF8, SF6): the high region. With coefficient intervals certified along the reference
on [0,H], a starting total at least X_r, the lower envelope increasing on [X_r,∞) and the high
region inward (X_r<|S|·T₋(X_r)), the total stays at least X_r on [0,H] and every member stays
above the held curve toward T₋(X_r): SF6's recruitment with the lower envelope. -/
theorem high_region_recruitment (R : LearningReference d H) (S : Finset (Fin N)) (hS : S.Nonempty)
    (hψ : Continuous d.transform.ψ) {Wl Wh Il Ih Hl Hh Xr : ℝ} (hHl : 0 < Hl)
    (coeff : ∀ s ∈ Icc 0 (H : ℝ), CoefficientIntervals R S Wl Wh Il Ih Hl Hh s)
    (hX0 : Xr ≤ R.total S 0)
    (inward : Xr < (S.card : ℝ) * sf8Lower d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hh Xr)
    (mono : MonotoneOn (sf8Lower d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hh) (Ici Xr)) :
    let L := sf8Lower d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hh
    (∀ t ∈ Icc 0 (H : ℝ), Xr ≤ R.total S t) ∧
    ∀ i ∈ S, ∀ t ∈ Icc 0 (H : ℝ), L Xr + (R.path.IccExtend H.coe_nonneg 0 (.inr (.inl i)) - L Xr) *
        Real.exp (-d.activity.ν * t) ≤ R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) := by
  intro L
  set ν := d.activity.ν with hνdef
  have hν : 0 < ν := d.activity.ν_pos
  have hM1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hHh : 0 < Hh := lt_of_lt_of_le hHl ((coeff 0 ⟨le_rfl, H.coe_nonneg⟩).2.2.1.trans
    (coeff 0 ⟨le_rfl, H.coe_nonneg⟩).2.2.2)
  have hLc : Continuous L := sf8Lower_continuous hψ d.transform.nonneg
    (Finset.card_pos.mpr hS) hHh
  have htc := R.total_continuous S
  have targ (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) (i : Fin N) (hi : i ∈ S) :
      L (R.total S s) ≤ R.target i s := (sf8_envelope R S hi hHl (coeff s hs)).1
  have hbar : Icc 0 (H : ℝ) ⊆ {t | Xr ≤ R.total S t} := by
    apply IsClosed.Icc_subset_of_forall_exists_gt
    · exact (isClosed_le continuous_const htc).inter isClosed_Icc
    · exact hX0
    · intro y hy z hz
      have hyH : y < H := hy.2.2
      set η := (S.card * L Xr - Xr) / (2 * S.card) with hη
      have hηpos : 0 < η := div_pos (by linarith) (by linarith)
      have hMη : Xr < (S.card : ℝ) * (L Xr - η) := by
        have : (S.card : ℝ) * η = (S.card * L Xr - Xr) / 2 := by
          rw [hη]; field_simp
        nlinarith
      obtain ⟨ζ, hζ, hLζ⟩ := Metric.continuous_iff.mp hLc Xr η hηpos
      obtain ⟨δ, hδ, htδ⟩ := Metric.continuous_iff.mp htc y ζ hζ
      set t := min (min (z : ℝ) (y + δ / 2)) H with htdef
      have hyt : y < t := lt_min (lt_min hz (by linarith)) hyH
      have htz : t ≤ z := (min_le_left _ _).trans (min_le_left _ _)
      have htH : t ≤ H := min_le_right _ _
      have hfloor : ∀ s ∈ Ioc y t, ∀ i ∈ S, L Xr - η ≤ R.target i s := by
        intro s hs i hi
        have hs0 : s ∈ Icc 0 (H : ℝ) := ⟨hy.2.1.trans hs.1.le, hs.2.trans htH⟩
        refine le_trans ?_ (targ s hs0 i hi)
        have hdist : dist s y < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
          have : s ≤ y + δ / 2 := hs.2.trans ((min_le_left _ _).trans (min_le_right _ _))
          linarith
        have hts := htδ s hdist
        rw [Real.dist_eq] at hts
        have hsl : Xr - ζ < R.total S s := by
          have := (abs_lt.mp hts).1
          have hy1 : Xr ≤ R.total S y := hy.1
          linarith
        rcases le_or_gt Xr (R.total S s) with hle | hgt
        · have := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hle) hle
          linarith
        · have hd : dist (R.total S s) Xr < ζ := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            linarith
          have := hLζ (R.total S s) hd
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).1]
      have hcurve := (total_curve R S hy.2.1 hyt.le htH).2 hfloor
      have he1 : Real.exp (-ν * (t - y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have he0 := Real.exp_pos (-ν * (t - y))
      refine ⟨t, ?_, hyt, htz⟩
      change Xr ≤ R.total S t
      have hy1 : Xr ≤ R.total S y := hy.1
      nlinarith
  refine ⟨fun t ht ↦ hbar ht, fun i hi t ht ↦ ?_⟩
  have hb := (learningReference_activity_bounds R i (c := L Xr) le_rfl ht.1 ht.2).1 (fun s hs ↦ by
    have hs0 : s ∈ Icc 0 (H : ℝ) := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact (mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hbar hs0)) (hbar hs0)).trans (targ s hs0 i hi))
  unfold referenceActivity at hb
  simpa using hb

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_14_low`. -/
theorem result_11_14_clause_14_low_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (S : Finset (Fin N)) (hS : S.Nonempty) (need : ℝ) {Wl Wh Il Ih Hl Hh Xb : ℝ} (hHl : 0 < Hl)
    (coeff : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      CoefficientIntervals (C.run.reference z) S Wl Wh Il Ih Hl Hh s)
    (start : ∀ z ∈ C.run.good, (C.run.reference z).total S 0 ≤ Xb)
    (inward : (S.card : ℝ) * sf8Upper C.run.data.toPhysicalNoiseData.data.transform.ψ
      C.run.data.toPhysicalNoiseData.data.activity.g S.card Wl Wh Il Ih Hl Xb < Xb)
    (mono : MonotoneOn (sf8Upper C.run.data.toPhysicalNoiseData.data.transform.ψ
      C.run.data.toPhysicalNoiseData.data.activity.g S.card Wl Wh Il Ih Hl) (Icc 0 Xb)) :
    let d := C.run.data.toPhysicalNoiseData.data
    let Tb := sf8Upper d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hl Xb
    let curve := fun (z : Ω) (i : Fin N) (t : ℝ) ↦
      Tb + (C.run.refCoordinate z (.inr (.inl i)) 0 - Tb) * Real.exp (-d.activity.ν * t)
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      (C.run.reference z).total S t ≤ Xb ∧
      (∀ i ∈ S, C.run.coordinate z (.inr (.inl i)) t ≤ curve z i t + C.run.control.error) ∧
      (S.filter (fun i ↦ need ≤ C.run.coordinate z (.inr (.inl i)) t)).card ≤
        (S.filter (fun i ↦ need ≤ curve z i t + C.run.control.error)).card} := by
  intro d Tb curve
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz t ht
  have hψ : Continuous d.transform.ψ := C.run.data.toPhysicalNoiseData.regular.transform.continuous
  have hl := low_region_pullback (C.run.reference z) S hS hψ hHl (coeff z hz) (start z hz) inward
    mono
  have hact : ∀ i ∈ S,
      C.run.coordinate z (.inr (.inl i)) t ≤ curve z i t + C.run.control.error := by
    intro i hi
    have hd := (abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t ht)).2
    have hr := hl.2 i hi t ht
    change C.run.refCoordinate z (.inr (.inl i)) t ≤ curve z i t at hr
    linarith
  refine ⟨hl.1 t ht, hact, Finset.card_le_card fun i hi ↦ ?_⟩
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans (hact i hi.1)⟩

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_14_high`. -/
theorem result_11_14_clause_14_high_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (S : Finset (Fin N)) (hS : S.Nonempty) (need : ℝ) {Wl Wh Il Ih Hl Hh Xr : ℝ} (hHl : 0 < Hl)
    (coeff : ∀ z ∈ C.run.good, ∀ s ∈ Icc 0 (C.run.horizon : ℝ),
      CoefficientIntervals (C.run.reference z) S Wl Wh Il Ih Hl Hh s)
    (start : ∀ z ∈ C.run.good, Xr ≤ (C.run.reference z).total S 0)
    (inward : Xr < (S.card : ℝ) * sf8Lower C.run.data.toPhysicalNoiseData.data.transform.ψ
      C.run.data.toPhysicalNoiseData.data.activity.g S.card Wl Wh Il Ih Hh Xr)
    (mono : MonotoneOn (sf8Lower C.run.data.toPhysicalNoiseData.data.transform.ψ
      C.run.data.toPhysicalNoiseData.data.activity.g S.card Wl Wh Il Ih Hh) (Ici Xr)) :
    let d := C.run.data.toPhysicalNoiseData.data
    let Tr := sf8Lower d.transform.ψ d.activity.g S.card Wl Wh Il Ih Hh Xr
    let curve := fun (z : Ω) (i : Fin N) (t : ℝ) ↦
      Tr + (C.run.refCoordinate z (.inr (.inl i)) 0 - Tr) * Real.exp (-d.activity.ν * t)
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      Xr ≤ (C.run.reference z).total S t ∧
      (∀ i ∈ S, curve z i t - C.run.control.error ≤ C.run.coordinate z (.inr (.inl i)) t) ∧
      (S.filter (fun i ↦ need ≤ curve z i t - C.run.control.error)).card ≤
        (S.filter (fun i ↦ need ≤ C.run.coordinate z (.inr (.inl i)) t)).card} := by
  intro d Tr curve
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz t ht
  have hψ : Continuous d.transform.ψ := C.run.data.toPhysicalNoiseData.regular.transform.continuous
  have hh := high_region_recruitment (C.run.reference z) S hS hψ hHl (coeff z hz) (start z hz)
    inward mono
  have hact : ∀ i ∈ S,
      curve z i t - C.run.control.error ≤ C.run.coordinate z (.inr (.inl i)) t := by
    intro i hi
    have hd := (abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t ht)).1
    have hr := hh.2 i hi t ht
    change curve z i t ≤ C.run.refCoordinate z (.inr (.inl i)) t at hr
    linarith
  refine ⟨hh.1 t ht, hact, Finset.card_le_card fun i hi ↦ ?_⟩
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans (hact i hi.1)⟩

end
end MindFormal
