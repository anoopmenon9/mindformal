import MindFormal.Example.RedundantPrice.Mind
import MindFormal.Example.TaskPreparations.Bounds

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Complete estimates for all thirteen contents, including the entering unit cue link,
both relation writers, both value rates, and every native focus mode. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set
open scoped NNReal BigOperators

def inputRange : Set (Fin 13 → ℝ) :=
  {u | (∀ i, u i ∈ Icc (0:ℝ) 2) ∧ u 11 ≤ 1 ∧ u 12 ≤ 1}

theorem presence_derivative (ε : ℝ) (r : Unit → ℝ) (hr : 0 ≤ r) :
    (mind ε).drift.presenceDerivative r () = 1 := by
  have h := data.presenceDerivative_eq data_admissible r hr ()
  rw [show (mind ε).drift.presenceDerivative =
    (data.drift data_admissible).presenceDerivative from rfl]
  convert h using 1; norm_num [data]

theorem presence_eq (ε : ℝ) (r : Unit → ℝ) :
    (mind ε).drift.presence r = r () := by
  simp [mind,EquationInstance.drift,RationalMind.toInstance,data]

theorem response_eq (ε : ℝ) (z : Fin 2 → ℝ) (b : Fin 2) :
    (mind ε).drift.response z b = z b := by
  fin_cases b <;> simp [mind,EquationInstance.drift,RationalMind.toInstance,data]

theorem reward_eq (ε : ℝ) (u : Fin 13 → ℝ) (b : Fin 2) :
    (mind ε).drift.reward u b = u (if b=0 then 11 else 12) := by
  change (∑ i : {i // i ∈ data.primary}, (data.delivery b i.val : ℝ)*u i.val) = _
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun i ↦ (data.delivery b i : ℝ)*u i)]
  fin_cases b <;> norm_num [data]

theorem residual_eq (ε : ℝ) (s : MindState (Fin 13) 2 Unit Unit)
    (hs : PhysicalMindState s) (u : Fin 13 → ℝ) (b : Fin 2) :
    assembledResidual (mind ε).drift u s () b = u (if b=0 then 11 else 12)+
      ∑ j, (mindActivity s j-2*mindTrace s j ())*mindValue s j b () := by
  unfold assembledResidual
  rw [reward_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [assembledPresenceRate,Fintype.sum_unique,presence_derivative ε _ (hs.2 j),
    presence_eq]
  norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  left
  ring

theorem recurrent_error {ε : ℝ} (hε : 0 ≤ ε)
    (s : MindState (Fin 13) 2 Unit Unit)
    (hx : ∀ i,mindActivity s i ∈ Icc (0:ℝ) 1)
    (hW : ∀ i j,|mindRelation s i j-mindRelation start.val i j| ≤ 30*ε) (i : Fin 13) :
    |(∑ j,mindRelation s i j*mindActivity s j)-
      (if i=1 then mindActivity s 2 else 0)| ≤ 390*ε := by
  have hz : (∑ j,mindRelation start.val i j*mindActivity s j)=
      (if i=1 then mindActivity s 2 else 0) := by
    simp [start,mindRelation,ite_and,Finset.sum_ite_eq']
  rw [← hz,← Finset.sum_sub_distrib]
  have hh := TaskPreparations.sum_bound
    (fun j ↦ mindRelation s i j*mindActivity s j-
      mindRelation start.val i j*mindActivity s j)
    (A := 30*ε) (fun j ↦ by
      rw [← sub_mul,abs_mul,abs_of_nonneg (hx j).1]
      nlinarith [mul_le_mul (hW i j) (hx j).2 (hx j).1
        (by positivity : 0 ≤ 30*ε)])
  norm_num at hh
  simpa only [Finset.sum_sub_distrib,
    show (13:ℝ)*(30*ε)=390*ε by ring] using hh

theorem prediction_bound {ε : ℝ} (hε : 0 ≤ ε)
    (s : MindState (Fin 13) 2 Unit Unit)
    (hx : ∀ i,mindActivity s i ∈ Icc (0:ℝ) 1)
    (hW : ∀ i j,|mindRelation s i j-mindRelation start.val i j| ≤ 30*ε) (i : Fin 13) :
    |∑ j,mindRelation s i j*mindActivity s j| ≤ 1+390*ε := by
  have hh := recurrent_error hε s hx hW i
  have hz : |(if i=1 then mindActivity s 2 else 0)| ≤ 1 := by
    split_ifs
    · rw [abs_of_nonneg (hx 2).1]; exact (hx 2).2
    · norm_num
  have ht := (abs_sub_le (∑ j,mindRelation s i j*mindActivity s j)
    (if i=1 then mindActivity s 2 else 0) 0).trans
      (add_le_add hh (by simpa using hz))
  simpa only [sub_zero,add_comm] using ht

/-- A primary-input bound D gives the full thirteen-content residual bound D+26. -/
theorem residual_bound (ε : ℝ) (s : MindState (Fin 13) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 1)
    (u : Fin 13 → ℝ) (D : ℝ) (hu : ∀ b : Fin 2, |u (if b=0 then 11 else 12)| ≤ D)
    (b : Fin 2) : |assembledResidual (mind ε).drift u s () b| ≤ D+26 := by
  have hs : PhysicalMindState s := ⟨fun i ↦ (hx i).1,fun i _ ↦ (hr i).1⟩
  rw [residual_eq ε s hs]
  have hsum := TaskPreparations.sum_bound
    (fun j ↦ (mindActivity s j-2*mindTrace s j ())*mindValue s j b ())
    (A := 2) (fun j ↦ by
      have hd : |mindActivity s j-2*mindTrace s j ()| ≤ 2 :=
        abs_le.mpr ⟨by linarith [(hx j).1,(hr j).2],by linarith [(hx j).2,(hr j).1]⟩
      rw [abs_mul]
      nlinarith [mul_le_mul hd (hv j b) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)])
  have he := (abs_add_le _ _).trans (add_le_add (hu b) hsum)
  norm_num at he
  exact he

theorem value_bound {ε : ℝ} (hε : 0 < ε)
    (s : MindState (Fin 13) 2 Unit Unit)
    (hx : ∀ i, mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hv : ∀ i b, |mindValue s i b ()| ≤ 1)
    (u q : Fin 13 → ℝ) (D : ℝ)
    (hu : ∀ b : Fin 2, |u (if b=0 then 11 else 12)| ≤ D) (i : Fin 13) (b : Fin 2) :
    |assembledDrift (mind ε).drift u q s (.inr (.inr (.inl (i,b,()))))| ≤ 2*ε*(D+26) := by
  have hres := residual_bound ε s hx hr hv u D hu b
  have he : |(mind ε).drift.η b| ≤ 2*ε := by
    change |if b=0 then ε else 2*ε| ≤ 2*ε
    split_ifs <;> rw [abs_of_pos (by positivity)]
    linarith
  have hp : |(mind ε).drift.presence (mindTrace s i)| ≤ 1 := by
    rw [presence_eq,abs_of_nonneg (hr i).1]
    exact (hr i).2
  dsimp only [assembledDrift,Sum.elim]
  change |(_*_)*_| ≤ _
  rw [response_eq,abs_mul,abs_mul]
  have hm := mul_le_mul hp he (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  nlinarith [mul_le_mul hm hres (abs_nonneg _) (by positivity : 0 ≤ 1*(2*ε))]

/-- Both writers are bounded around the existing unit cue link, uniformly
in every native focus mode and every bounded material return. -/
theorem writer_bounds {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (s : MindState (Fin 13) 2 Unit Unit)
    (hx : ∀ i,mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i,mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hW : ∀ i j,|mindRelation s i j-mindRelation start.val i j| ≤ 30*ε)
    (hv : ∀ i b,|mindValue s i b ()| ≤ 1)
    (u q : Fin 13 → ℝ) (hu : u ∈ inputRange)
    (hq : ∀ i,q i ∈ ({0,1}:Set ℝ)) :
    (∀ i j,|assembledDrift (mind ε).drift u q s (.inl (i,j))| ≤ (93/10)*ε) ∧
    (∀ i b,|assembledDrift (mind ε).drift u q s
      (.inr (.inr (.inl (i,b,()))))| ≤ 54*ε) := by
  have hd (i : Fin 13) : |PageFamily.drive ε (u i) (q i) (mindValue s i)| ≤ 21/10 := by
    have hb := PageFamily.drive_bounds hε.le (hu.1 i).1 (hq i) (mindValue s i)
    exact abs_le.mpr ⟨by linarith [(hu.1 i).1],by linarith [(hu.1 i).2]⟩
  constructor
  · intro i j
    have hp := prediction_bound hε.le s hx hW i
    have he : |PageFamily.drive ε (u i) (q i) (mindValue s i)-
        ∑ l,mindRelation s i l*mindActivity s l| ≤ 4 := by
      have hh := (abs_sub _ _).trans (add_le_add (hd i) hp)
      linarith
    have hw0 : |mindRelation start.val i j| ≤ 1 := by
      simp only [start,mindRelation]
      split_ifs <;> norm_num
    have hwabs : |mindRelation s i j| ≤ 1+30*ε := by
      have hh := (abs_sub_le (mindRelation s i j) (mindRelation start.val i j) 0).trans
        (add_le_add (hW i j) (by simpa using hw0))
      simpa only [sub_zero,add_comm] using hh
    have hw : |mindTrace s j ()-mindRelation s i j| ≤ 21/10 := by
      have hh := (abs_sub _ _).trans (add_le_add
        (show |mindTrace s j ()| ≤ 1 by
          rw [abs_of_nonneg (hr j).1]; exact (hr j).2) hwabs)
      linarith
    have h1 : |((1/2:ℝ)*mindTrace s j ())*(PageFamily.drive ε (u i) (q i)
        (mindValue s i)-∑ l,mindRelation s i l*mindActivity s l)| ≤ 2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hr j).1]
      norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      nlinarith [mul_le_mul (show (1/2:ℝ)*mindTrace s j () ≤ 1/2 by
        linarith [(hr j).2]) he (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)]
    have h2 : |((1/2:ℝ)*mindActivity s i)*(mindTrace s j ()-mindRelation s i j)|
        ≤ 21/20 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hx i).1]
      norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      nlinarith [mul_le_mul (show (1/2:ℝ)*mindActivity s i ≤ 1/2 by
        linarith [(hx i).2]) hw (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)]
    have hb := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hg := gain_bounds hε (fun t b ↦ |assembledResidual (mind ε).drift u s t b|)
    dsimp only [assembledDrift,Sum.elim]
    rw [show (mind ε).drift.gain = gain ε from rfl,abs_mul,
      abs_of_nonneg (hε.le.trans hg.1),presence_eq]
    have hbeta : (mind ε).drift.β = (1/2:ℝ) := by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
    rw [hbeta]
    change |(1-(1/2:ℝ))*mindTrace s j ()*(PageFamily.drive ε (u i) (q i) (mindValue s i)-
      ∑ l,mindRelation s i l*mindActivity s l)+
      (1/2:ℝ)*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| * gain ε _ ≤ _
    norm_num only [show (1-(1/2:ℝ))=1/2 by norm_num]
    nlinarith [mul_le_mul hb hg.2.le (hε.le.trans hg.1)
      (by norm_num : (0:ℝ)≤2+21/20)]
  · intro i b
    have hp (c : Fin 2) : |u (if c=0 then 11 else 12)| ≤ 1 := by
      split_ifs <;> rw [abs_of_nonneg (hu.1 _).1]
      · exact hu.2.1
      · exact hu.2.2
    have hh := value_bound hε s hx hr hv u q 1 hp i b
    linarith

end
end MindFormal.RedundantPrice
