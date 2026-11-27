import MindFormal.Example.A617Market.Prepared.EnclosureCoefficients

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def rate (d : Fin 2) : ℝ := if d=0 then 1 else 2

theorem rate_bounds (d : Fin 2) : 0 ≤ rate d ∧ rate d ≤ 2 := by
  unfold rate
  split_ifs <;> norm_num

def valueCoefficient (K : Fin 2 → ℝ) (s : MindState Content 2 Unit Unit)
    (i : Content) (d : Fin 2) : ℝ :=
  rate d*mindTrace s i ()*(K d+∑ j,(mindActivity s j-2*mindTrace s j ())*mindValue s j d ())

theorem valueCoefficient_eq (ε : ℝ) (K : Fin 2 → ℝ) (u q : Content → ℝ)
    (s : MindState Content 2 Unit Unit) (i : Content) (d : Fin 2) :
    factoredDrift (ε,K,u,q,s) (.inr (.inr (.inl (i,d,()))))=valueCoefficient K s i d := by
  simp only [factoredDrift,assembledDrift,Sum.elim_inr,Sum.elim_inl,factoredData,
    assembledResidual,assembledPresenceRate,Fintype.sum_unique,one_mul,div_one]
  have hη : (ReceiptTiming.mind 1).drift.η d=rate d := by
    fin_cases d <;> norm_num [ReceiptTiming.mind,EquationInstance.drift,
      RationalMind.toInstance,data,rate]
  rw [hη]
  simp only [show (default : Unit)=() from rfl]
  simp_rw [show ∀ j,mindActivity s j-mindTrace s j ()-mindTrace s j ()=
    mindActivity s j-2*mindTrace s j () by intro j; ring]
  dsimp only [valueCoefficient]
  ring

/-- The reference operator acts on the actual unbounded value vector.
Only the artificial pre-exit bound is used for its residual; its stable
diagonal damping is preserved instead of exponentiated by a norm bound. -/
theorem value_residual_bound {ex : ℝ} (he : 0 ≤ ex) (he1 : ex ≤ 1/1000)
    (K : Fin 2 → ℝ) (s : MindState Content 2 Unit Unit)
    (hK : ∀ d,|K d| ≤ 1)
    (hx : ∀ j,|mindActivity s j-referencePresence j| ≤ ex)
    (hr : ∀ j,|mindTrace s j ()-referencePresence j| ≤ ex)
    (hv : ∀ j d,|mindValue s j d ()| ≤ 3) (i : Content) (d : Fin 2) :
    |valueCoefficient K s i d-
      rate d*referencePresence i*(K d-(2/5)*mindValue s a d ())| ≤ 34*ex := by
  let A := K d+∑ j,(mindActivity s j-2*mindTrace s j ())*mindValue s j d ()
  let B := K d-(2/5)*mindValue s a d ()
  have hB : |B| ≤ 11/5 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/5)]
    nlinarith [hK d,hv a d]
  have hp : (∑ j : Content,referencePresence j*mindValue s j d ())=
      (2/5)*mindValue s a d () := by
    simp [referencePresence]
  have hab : A-B=∑ j,(mindActivity s j-2*mindTrace s j ()+referencePresence j)*
      mindValue s j d () := by
    calc
      A-B=(∑ j,(mindActivity s j-2*mindTrace s j ())*mindValue s j d ())+
          ∑ j,referencePresence j*mindValue s j d () := by
        dsimp only [A,B]
        rw [hp]
        ring
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hAB : |A-B| ≤ 36*ex := by
    rw [hab]
    apply (four_sum_abs _ (R := 9*ex) ?_).trans (by ring_nf; exact le_rfl)
    intro j
    have hc : |mindActivity s j-2*mindTrace s j ()+referencePresence j| ≤ 3*ex := by
      have hh := abs_sub (mindActivity s j-referencePresence j)
        (2*(mindTrace s j ()-referencePresence j))
      have hid : (mindActivity s j-referencePresence j)-
          2*(mindTrace s j ()-referencePresence j)=
          mindActivity s j-2*mindTrace s j ()+referencePresence j := by ring
      rw [hid,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
      linarith [hx j,hr j]
    rw [abs_mul]
    exact (mul_le_mul hc (hv j d) (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
  have hri : |mindTrace s i ()| ≤ 2/5+ex := by
    have hh := abs_le.mp (hr i)
    have hp := referencePresence_bounds i
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hidentity : valueCoefficient K s i d-rate d*referencePresence i*B=
      rate d*((mindTrace s i ()-referencePresence i)*B+mindTrace s i ()*(A-B)) := by
    dsimp [valueCoefficient,A,B]
    ring
  rw [hidentity,abs_mul,abs_of_nonneg (rate_bounds d).1]
  have hbody : |(mindTrace s i ()-referencePresence i)*B+mindTrace s i ()*(A-B)| ≤
      ex*(11/5)+(2/5+ex)*(36*ex) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (hr i) hB (abs_nonneg _) he)
      (mul_le_mul hri hAB (abs_nonneg _) (by positivity))
  calc
    _ ≤ 2*(ex*(11/5)+(2/5+ex)*(36*ex)) :=
      mul_le_mul (rate_bounds d).2 hbody (abs_nonneg _) (by norm_num)
    _ ≤ 34*ex := by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]

end
end MindFormal.A617Market.Prepared
