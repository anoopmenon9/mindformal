import MindFormal.Example.A617Judgment.EpisodeVectorQueryMap
import MindFormal.Tools.A617Judgment.EpisodePadding
import MindFormal.Tools.A617Judgment.EpisodeShareError
set_option linter.style.header false

namespace MindFormal.A617Judgment.Distractor
noncomputable section
open Set MeasureTheory Matrix Episodes VectorQuery
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ}

def denominator (loaded : Bool) : ℝ := if loaded then 3 else 2

def input (σ : ℝ) (e : Fin N) (loaded : Bool) : Fin (N+1) → ℝ :=
  Fin.lastCases (if loaded then σ else 0) (Pi.single e σ)

def first (g : ℝ) (e : Fin N) (loaded : Bool) : Fin (N+1) → ℝ :=
  let c := max (1/denominator loaded-g) 0
  Fin.lastCases (if loaded then c else 0) (Pi.single e c)

theorem denominator_ge (loaded : Bool) : 1 ≤ denominator loaded := by
  cases loaded <;> norm_num [denominator]

theorem input_bounds {σ : ℝ} (hσ : 0 ≤ σ) (e : Fin N) (loaded : Bool) (i : Fin (N + 1)) :
    0 ≤ input σ e loaded i ∧ input σ e loaded i ≤ σ := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · cases loaded <;> simp [input,hσ]
  · by_cases hi : i=e <;> simp [input,hi,hσ]

theorem input_sum (σ : ℝ) (e : Fin N) (loaded : Bool) :
    (∑ i, input σ e loaded i)=(denominator loaded-1)*σ := by
  cases loaded <;> simp [input,denominator,Fin.sum_univ_castSucc] <;> ring

theorem field_zero {σ g : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g)
    (G : Matrix (Fin N) (Fin N) ℝ) (e : Fin N) (loaded : Bool) :
    field σ g (padMatrix G) (input σ e loaded) 0=first g e loaded := by
  have hr : raw (padMatrix G) (input σ e loaded) (0 : Fin (N+1) → ℝ)=input σ e loaded := by
    ext i
    simpa only [raw,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using
      max_eq_left (input_bounds hσ.le e loaded i).1
  have hp : pool σ (input σ e loaded)=denominator loaded*σ := by
    rw [pool,input_sum]
    ring
  ext i
  change max (raw (padMatrix G) (input σ e loaded) 0 i /
    pool σ (raw (padMatrix G) (input σ e loaded) 0)-g) 0=first g e loaded i
  rw [hr,hp]
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · cases loaded <;> simp [input,first,denominator,max_eq_right (neg_nonpos.mpr hg)]
    congr 2
    field_simp
  · by_cases hi : i=e
    · subst i
      cases loaded <;> simp only [input,first,Fin.lastCases_castSucc,Pi.single_eq_same,
        denominator,Bool.false_eq_true,ite_false,ite_true]
      all_goals congr 2 ; field_simp
    · simp [input,first,hi,max_eq_right (neg_nonpos.mpr hg)]

theorem raw_first {σ g : ℝ} (hσ : 0 ≤ σ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (e : Fin N) (loaded : Bool) :
    raw (padMatrix G) (input σ e loaded) (first g e loaded)=
      input σ e loaded+padVector (fun i ↦ G i e*max (1/denominator loaded-g) 0) := by
  let c := max (1/denominator loaded-g) 0
  have hc : 0 ≤ c := le_max_right _ _
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp only [raw,padMatrix,Fin.lastCases_last,Pi.zero_apply,zero_mul,
      Finset.sum_const_zero,add_zero,padVector_extra,Pi.add_apply]
    exact max_eq_left (input_bounds hσ e loaded _).1
  · have hsum : (∑ j, padMatrix G i.castSucc j*first g e loaded j)=G i e*c := by
      simp [padMatrix,padVector,first,c,Fin.sum_univ_castSucc,Pi.single_apply,eq_comm]
    simp only [raw,hsum,Pi.add_apply,padVector_active]
    exact max_eq_left (add_nonneg (input_bounds hσ e loaded _).1 (mul_nonneg (hG i e) hc))

theorem pool_first {σ g : ℝ} (hσ : 0 ≤ σ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (e : Fin N) (loaded : Bool) :
    pool σ (raw (padMatrix G) (input σ e loaded) (first g e loaded))=
      denominator loaded*σ+max (1/denominator loaded-g) 0*∑ i, G i e := by
  rw [raw_first hσ G hG,pool]
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib,input_sum]
  have hs : (∑ i, padVector (fun i ↦ G i e*max (1/denominator loaded-g) 0) i)=
      (∑ i, G i e)*max (1/denominator loaded-g) 0 := by
    simp [padVector,Fin.sum_univ_castSucc,Finset.sum_mul]
  rw [hs]
  ring

theorem second_iterate {σ g M : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 ≤ M)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (e h : Fin N) (hne : h ≠ e) (loaded : Bool) :
    |field σ g (padMatrix G) (input σ e loaded)
      (field σ g (padMatrix G) (input σ e loaded) 0) h.castSucc-
        max (G h e/((denominator loaded)^2*σ)-g) 0| ≤ M*g/σ+N*M^2/σ^2 := by
  let b := denominator loaded
  let c := max (1/b-g) 0
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (denominator_ge loaded)
  have hc : 0 ≤ c := le_max_right _ _
  have hcm : c ≤ 1/b := max_le (by linarith) (by positivity)
  have hcg : 1/b-g ≤ c := le_max_left _ _
  have hentry (i j : Fin N) : G i j ≤ M := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (fun j _ ↦ abs_nonneg (G i j)) (Finset.mem_univ j)
    rw [abs_of_nonneg (hG i j)] at hs
    exact hs.trans (hrow i)
  rw [field_zero hσ hg]
  have hr : field σ g (padMatrix G) (input σ e loaded) (first g e loaded) h.castSucc=
      max (G h e*c/(b*σ+c*∑ i, G i e)-g) 0 := by
    change max (raw (padMatrix G) (input σ e loaded) (first g e loaded) h.castSucc /
      pool σ (raw (padMatrix G) (input σ e loaded) (first g e loaded))-g) 0=_
    rw [pool_first hσ.le G hG,raw_first hσ.le G hG]
    simp [input,hne,c,b]
  rw [hr]
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  rw [sub_sub_sub_cancel_right]
  exact multi_share_error hσ hg hM (Finset.sum_nonneg fun i _ ↦ hG i e)
    (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hentry i e))
    (hG h e) (hentry h e) (denominator_ge loaded) hc hcm hcg

end
end MindFormal.A617Judgment.Distractor
