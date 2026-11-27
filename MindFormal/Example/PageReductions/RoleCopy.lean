import MindFormal.Example.PageReductions.QueryMovingCap
import MindFormal.Run.RestartedActivity
set_option linter.style.header false

/-! R2's original copied-literal target and awareness margin, while both
relation writers and all values continue on the same physical path. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set
open scoped NNReal BigOperators
variable {N : ℕ}

def copyTarget (P : Flat.Parameters N) (K X : ℝ) : ℝ :=
  (P.activity.σ-N*K*X)/(2*P.activity.σ+N*(N*K*X))-P.activity.g

theorem copy_target_lower (P : Flat.Parameters N) (hres : P.residue = 0)
    (z : MindState (Fin N) 1 Unit Unit) {K X : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ K) (p : Fin N) (hv : N * K * X < P.activity.σ) :
    copyTarget P K X ≤ normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (Flat.mind P).drift)
        (fun i ↦ if i = p then P.activity.σ else 0) 0 z) p := by
  let v := (N:ℝ)*K*X
  let u := fun i ↦ if i = p then P.activity.σ else 0
  let J := assembledInputs (canonicalPresenceData (Flat.mind P).drift) u 0 z
  have hp (i) : |∑ j, mindRelation z i j*mindActivity z j| ≤ v :=
    Flat.prediction_bound z (fun j ↦ by rw [abs_of_nonneg (hz.1 j)]; exact hx j) i (hW i)
  have hv0 : 0 ≤ v := (abs_nonneg _).trans (hp p)
  have he (i) : J i = max (u i+∑ j, mindRelation z i j*mindActivity z j) 0 := by
    change max (u i+P.focus*0+P.residue*mindTrace z i ()+_) 0 = _
    rw [hres]
    simp only [mul_zero,zero_mul,add_zero]
  have hu (i) : 0 ≤ u i := by dsimp [u]; split_ifs <;> linarith [P.activity.σ_pos]
  have hlo : P.activity.σ-v ≤ J p := by
    rw [he]
    have h := (abs_le.mp (hp p)).1
    have hpos := le_max_left (u p+∑ j, mindRelation z p j*mindActivity z j) 0
    simp only [u,ite_true] at hpos ⊢
    linarith
  have hhi (i) : J i ≤ u i+v := by
    rw [he]
    exact max_le (by linarith [(abs_le.mp (hp i)).2]) (add_nonneg (hu i) hv0)
  have hsum : (∑ i, J i) ≤ P.activity.σ+N*v := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hhi i)
    simpa [Finset.sum_add_distrib,u] using h
  have hσ := P.activity.σ_pos
  have hpool : 0 < P.activity.σ+∑ i, J i :=
    add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)
  have hden : 0 < 2*P.activity.σ+N*v := by positivity
  have hdiv : (P.activity.σ-v)/(2*P.activity.σ+N*v) ≤
      J p/(P.activity.σ+∑ i, J i) := by
    exact (div_le_div_of_nonneg_left (by dsimp [v]; linarith) hpool
      (by linarith [hsum])).trans (div_le_div_of_nonneg_right hlo hpool.le)
  exact (sub_le_sub_right hdiv P.activity.g).trans (le_max_left _ 0)

/-- Copying the selected literal for the declared positive interval makes
it aware at that interval's end, at the source's original conservative 4b
margin. The target comparison is derived from the complete current matrix. -/
theorem copy_read (P : Flat.Parameters N) (hres : P.residue = 0)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    (a h : ℝ≥0) (p : Fin N) {K X b : ℝ} (hb : 0 ≤ b)
    (hv : N * K * X < P.activity.σ) (hA : 0 < copyTarget P K X)
    (hx : ∀ t ∈ Icc (a : ℝ) (a + h), ∀ i, mindActivity (R.state t) i ≤ X)
    (hW : ∀ t ∈ Icc (a : ℝ) (a + h), ∀ i j, |mindRelation (R.state t) i j| ≤ K)
    (hu : ∀ t ∈ Ioc (a : ℝ) (a + h), R.input t = fun i ↦ if i = p then P.activity.σ else 0)
    (hq : ∀ t ∈ Ioc (a : ℝ) (a + h), R.pulse t = 0)
    (hn : ∀ t ∈ Icc (a : ℝ) (a + h),
      |R.driver t.toNNReal (.inr (.inl p)) - R.driver a (.inr (.inl p))| ≤ b)
    (hmargin : P.awareness < copyTarget P K X * (1 - Real.exp (-P.activity.ν * h)) - 4 * b) :
    P.awareness < mindActivity (R.state (a+h)) p := by
  have htarg : ∀ t ∈ Ioc (a:ℝ) (a+h), copyTarget P K X ≤ R.target p t := by
    intro t ht
    change _ ≤ normalizedTarget R.data.activity.σ R.data.activity.g
      (assembledInputs R.data (R.input t) (R.pulse t) (R.state t)) p
    rw [hd,hu t ht,hq t ht]
    exact copy_target_lower P hres (R.state t) (R.realPath t).property
      (hx t ⟨ht.1.le,ht.2⟩) (hW t ⟨ht.1.le,ht.2⟩) p hv
  have hν : R.data.activity.ν = P.activity.ν := by rw [hd]; rfl
  have hg : R.data.activity.g = P.activity.g := by rw [hd]; rfl
  have hAr : copyTarget P K X ≤ 1-P.activity.g := by
    by_cases hh : h = 0
    · subst h
      simp only [NNReal.coe_zero,mul_zero,Real.exp_zero,sub_self] at hmargin
      linarith [P.awareness_nonneg]
    · have he := htarg (a+h) ⟨by exact_mod_cast lt_add_of_pos_right a (pos_of_ne_zero hh),le_rfl⟩
      exact he.trans (by simpa only [hg] using (R.target_bounds p (a+h)).2.le)
  have he := (R.activity_from_bounds p a.coe_nonneg (le_add_of_nonneg_right h.coe_nonneg)
    hA.le (by linarith [P.activity.g_lt_one] : 0 ≤ 1-P.activity.g) hAr hb
    (fun t ht ↦ ⟨htarg t ht,by simpa only [hg] using (R.target_bounds p t).2.le⟩)
    (by simpa only [Real.toNNReal_coe] using hn)).1
  rw [referenceActivity,hν,add_sub_cancel_left] at he
  have hx0 : 0 ≤ mindActivity (R.state a) p := (R.realPath a).property.1 p
  have hm := mul_nonneg hx0 (Real.exp_pos (-P.activity.ν*h)).le
  nlinarith

end
end MindFormal.PageReductions.Query
