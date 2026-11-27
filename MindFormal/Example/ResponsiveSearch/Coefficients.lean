import MindFormal.Example.ResponsiveSearch.Mind
import MindFormal.Example.TaskPreparations.Bounds

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SR15--SR16: coefficient bounds on arbitrary physical states in the source
box, all binary focus modes and the entire returned-input pool. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set
open scoped NNReal BigOperators

/-- All three printed presentations, including the switch, lie in this input range. -/
def inputRange : Set (Fin 3 → ℝ) :=
  {u | (∀ i, u i ∈ Icc (0 : ℝ) 4) ∧ u 1 = 1 ∧ ∑ i, u i ≤ 5}

/-- Canonical differentiation of the linear presence in the original instance. -/
theorem presence_derivative (χ : ℝ) (a : ℚ) (r : Unit → ℝ) (hr : 0 ≤ r) :
    (mind χ a).drift.presenceDerivative r () = 1 := by
  have h := (data a).presenceDerivative_eq (data_admissible a) r hr ()
  rw [show (mind χ a).drift.presenceDerivative =
    ((data a).drift (data_admissible a)).presenceDerivative from rfl]
  convert h using 1; norm_num [data]

/-- Primary delivery is the source's two-coordinate map, including u_j/100 in both. -/
theorem reward_eq (χ : ℝ) (a : ℚ) (u : Fin 3 → ℝ) (b : Fin 2) :
    (mind χ a).drift.reward u b = (if b = 0 then u 0 else u 2)+u 1/100 := by
  fin_cases b <;>
    simp [mind,EquationInstance.drift,RationalMind.toInstance,data,Fin.sum_univ_succ] <;> ring

/-- Unit horizon and D4 give the complete vector residual; both prediction terms remain. -/
theorem residual_eq (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hs : PhysicalMindState s) (u : Fin 3 → ℝ) (b : Fin 2) :
    assembledResidual (mind χ a).drift u s () b =
      (if b = 0 then u 0 else u 2)+u 1/100 +
        ∑ j, (mindActivity s j-2*mindTrace s j ())*mindValue s j b () := by
  unfold assembledResidual
  rw [reward_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [assembledPresenceRate,Fintype.sum_unique,presence_derivative χ a _ (hs.2 j)]
  have hp : (mind χ a).drift.presence (mindTrace s j) = mindTrace s j () := by
    simp [mind,EquationInstance.drift,RationalMind.toInstance,data]
  rw [hp]
  norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  left
  ring

/-- Every diagonal and off-diagonal relation enters the three-content prediction. -/
theorem prediction_bound (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 1/100) (i : Fin 3) :
    |∑ j, mindRelation s i j*mindActivity s j| ≤ 3/100 := by
  have h := TaskPreparations.sum_bound (fun j ↦ mindRelation s i j*mindActivity s j)
    (A := 1/100) (fun j ↦ by
      rw [abs_mul,abs_of_nonneg (hx j).1]
      nlinarith [mul_le_mul (hW i j) (hx j).2 (hx j).1 (by norm_num : (0:ℝ) ≤ 1/100)])
  norm_num at h ⊢
  exact h

/-- Neither III element is discarded; all six value coordinates enter its bound. -/
theorem residual_bound (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 1)
    (u : Fin 3 → ℝ) (hu : u ∈ inputRange) (b : Fin 2) :
    |assembledResidual (mind χ a).drift u s () b| < 11 := by
  have hs : PhysicalMindState s := ⟨fun i ↦ (hx i).1,fun i _ ↦ (hr i).1⟩
  rw [residual_eq χ a s hs]
  have hdel : |(if b = 0 then u 0 else u 2)+u 1/100| ≤ 401/100 := by
    rw [hu.2.1]
    split_ifs <;> apply abs_le.mpr <;> constructor <;>
      linarith [(hu.1 0).1,(hu.1 0).2,(hu.1 2).1,(hu.1 2).2]
  have hsum := TaskPreparations.sum_bound
    (fun j ↦ (mindActivity s j-2*mindTrace s j ())*mindValue s j b ())
    (A := 2) (fun j ↦ by
      have hd : |mindActivity s j-2*mindTrace s j ()| ≤ 2 :=
        abs_le.mpr ⟨by linarith [(hx j).1,(hr j).2],by linarith [(hx j).2,(hr j).1]⟩
      rw [abs_mul]
      nlinarith [mul_le_mul hd (hv j b) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)])
  have he := (abs_add_le ((if b=0 then u 0 else u 2)+u 1/100) _).trans
    (add_le_add hdel hsum)
  norm_num at he
  linarith

/-- The complete two-writer relation drift and unequal-rate value drift close the source box. -/
theorem writer_bounds (χ : ℝ) (a : ℚ) (s : MindState (Fin 3) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hW : ∀ i j, |mindRelation s i j| ≤ 1/100)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 1)
    (u q : Fin 3 → ℝ) (hu : u ∈ inputRange)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    (∀ i j, |assembledDrift (mind χ a).drift u q s (.inl (i,j))| ≤ 771/1000000) ∧
    (∀ i b, |assembledDrift (mind χ a).drift u q s (.inr (.inr (.inl (i,b,()))))| ≤ 22/1000) := by
  have hd (i : Fin 3) : |drive (u i) (q i) (mindValue s i)| ≤ 41/10 := by
    have hb := drive_bounds (hu.1 i).1 (hq i) (mindValue s i)
    exact abs_le.mpr ⟨by linarith [(hu.1 i).1],by linarith [(hu.1 i).2]⟩
  constructor
  · intro i j
    have hp := prediction_bound s hx hW i
    have he : |drive (u i) (q i) (mindValue s i)-
        ∑ l, mindRelation s i l*mindActivity s l| ≤ 413/100 := by
      have h := (abs_sub _ _).trans (add_le_add (hd i) hp)
      linarith
    have hw : |mindTrace s j ()-mindRelation s i j| ≤ 101/100 := by
      have h := (abs_sub _ _).trans (add_le_add
        (show |mindTrace s j ()| ≤ 1 by rw [abs_of_nonneg (hr j).1]; exact (hr j).2) (hW i j))
      linarith
    have h1 : |((1/2:ℝ)*mindTrace s j ())*(drive (u i) (q i) (mindValue s i)-
        ∑ l, mindRelation s i l*mindActivity s l)| ≤ 413/200 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hr j).1]
      norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      nlinarith [mul_le_mul (show (1/2:ℝ)*mindTrace s j () ≤ 1/2 by linarith [(hr j).2])
        he (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)]
    have h2 : |((1/2:ℝ)*mindActivity s i)*(mindTrace s j ()-mindRelation s i j)| ≤ 101/200 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hx i).1]
      norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      nlinarith [mul_le_mul (show (1/2:ℝ)*mindActivity s i ≤ 1/2 by linarith [(hx i).2])
        hw (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)]
    have hb := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hg := gain_bounds (fun t b ↦ |assembledResidual (mind χ a).drift u s t b|)
    dsimp only [assembledDrift, Sum.elim]
    rw [show (mind χ a).drift.gain = gain from rfl]
    rw [abs_mul,abs_of_nonneg (show 0 ≤ gain
      (fun t b ↦ |assembledResidual (mind χ a).drift u s t b|) from by linarith [hg.1])]
    have hf : (mind χ a).drift.presence (mindTrace s j) = mindTrace s j () := by
      simp [mind,EquationInstance.drift,RationalMind.toInstance,data]
    simp only [hf]
    have hbeta : (mind χ a).drift.β = (1/2:ℝ) := by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
    rw [hbeta]
    change |(1-(1/2:ℝ))*mindTrace s j ()*(drive (u i) (q i) (mindValue s i)-
      ∑ l, mindRelation s i l*mindActivity s l) +
      (1/2:ℝ)*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| * gain _ ≤ _
    norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num]
    nlinarith [mul_le_mul hb hg.2.le (by linarith [hg.1]) (by norm_num : (0:ℝ) ≤ 413/200+101/200)]
  · intro i b
    have hres := residual_bound χ a s hx hr hv u hu b
    have he : |(mind χ a).drift.η b| ≤ 2/1000 := by
      fin_cases b <;> norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
    have hp : |(mind χ a).drift.presence (mindTrace s i)| ≤ 1 := by
      simpa [mind,EquationInstance.drift,RationalMind.toInstance,data,
        abs_of_nonneg (hr i).1] using (hr i).2
    have hid (z : Fin 2 → ℝ) : (mind χ a).drift.response z b = z b := by
      fin_cases b <;> simp [mind,EquationInstance.drift,RationalMind.toInstance,data]
    dsimp only [assembledDrift, Sum.elim]
    change |(_*_)*_| ≤ _
    rw [hid,abs_mul,abs_mul]
    have hmul := mul_le_mul hp he (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    nlinarith [mul_le_mul hmul hres.le (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1*(2/1000))]

end
end MindFormal.ResponsiveSearch
