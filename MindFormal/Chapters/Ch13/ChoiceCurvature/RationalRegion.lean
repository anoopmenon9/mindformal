import MindFormal.Chapters.Ch13.ChoiceCurvature.Allais
import MindFormal.Chapters.Ch13.ChoiceCurvature.Comparisons
import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Curves
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ChoiceCurvature
noncomputable section
open DescriptionWeights DescriptionWeightsAlgebra Set
open scoped BigOperators

def w (p : ℝ) : ℝ := if p=0 then 0 else if p=1 then 1 else 2/25+7/10*p
def G (h : ℝ) : ℝ := F 1 1 (1/2) h
def L (h : ℝ) : ℝ := 2*G h
def ce (p h : ℝ) : ℝ := w p*h/(1+(1/2)*h*(1-w p))

theorem w_interior {p : ℝ} (hp : p ∈ Ioo 0 1) : w p = 2/25+7/10*p := by
  rw [w, ite_eq_right hp.1.ne', ite_eq_right (ne_of_lt hp.2)]

def descriptionZ (p : ℝ) : Fin 3 → ℝ := ![33/50+7*p/5,33/50+7*(1-p)/5,359/50]
def benchmarkZ (p : ℝ) : Fin 3 → ℝ := ![7*(1/20+(1/5)*p),7*(1/20+(1/5)*(1-p)),24/5]

def descriptionField (p : ℝ) (hp : p ∈ Icc 0 1) : Field (Fin 3) (1/10) where
  z := descriptionZ p
  nonneg := by intro i; fin_cases i <;> dsimp [descriptionZ] <;> nlinarith [hp.1,hp.2]

def benchmarkField (p : ℝ) (hp : p ∈ Icc 0 1) : Field (Fin 3) (1/10) where
  z := benchmarkZ p
  nonneg := by intro i; fin_cases i <;> dsimp [benchmarkZ] <;> nlinarith [hp.1,hp.2]

def certainField : Field (Fin 2) (1/10) where
  z := ![103/50,152/25]
  nonneg := by intro i; fin_cases i <;> norm_num

def impossibleField : Field (Fin 2) (1/10) where
  z := ![1/20,17/20]
  nonneg := by intro i; fin_cases i <;> norm_num

def amountField (h : ℝ) (hh : h ∈ Icc 0 (25/24)) : Field (Fin 2) (1/10) where
  z := ![1/20+21/40*h,17/20-h/40]
  nonneg := by intro i; fin_cases i <;> dsimp <;> nlinarith [hh.1,hh.2]

theorem description_feasible {p : ℝ} (hp : p ∈ Icc 0 1) :
    (benchmarkField p hp).total = 7 ∧ (descriptionField p hp).total = 10 ∧
    (descriptionField p hp).z 0 - (benchmarkField p hp).z 0 = 31/100 ∧
    (descriptionField p hp).z 1 - (benchmarkField p hp).z 1 = 31/100 ∧
    (descriptionField p hp).z 2 - (benchmarkField p hp).z 2 = 119/50 ∧
    (1/10:ℝ)+(descriptionField p hp).z 2 = 182/25 ∧
    (1/10:ℝ)+(benchmarkField p hp).z 2 = 49/10 ∧
    (descriptionField p hp).weight (1/5) (1/20) 0 = 2/25+7/10*p ∧
    (descriptionField p hp).weight (1/5) (1/20) 1 = 2/25+7/10*(1-p) := by
  have hfirst : 0 ≤ (33/50+7*p/5)/10-(1/20:ℝ) := by nlinarith [hp.1]
  have hsecond : 0 ≤ (33/50+7*(1-p)/5)/10-(1/20:ℝ) := by nlinarith [hp.2]
  have htot : (descriptionField p hp).total = 10 := by
    simp [Field.total, pool, descriptionField, descriptionZ, Fin.sum_univ_succ]
    ring
  refine ⟨?_,htot,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Field.total, pool, benchmarkField, benchmarkZ, Fin.sum_univ_succ]
    ring
  · dsimp [descriptionField,benchmarkField,descriptionZ,benchmarkZ]; ring
  · dsimp [descriptionField,benchmarkField,descriptionZ,benchmarkZ]; ring
  · norm_num [descriptionField,benchmarkField,descriptionZ,benchmarkZ]
  · norm_num [descriptionField,descriptionZ]
  · norm_num [benchmarkField,benchmarkZ]
  · rw [Field.weight_eq]
    change read (1/5) (1/20) (33/50+7*p/5) (descriptionField p hp).total = _
    rw [htot, read_active hfirst]
    ring
  · rw [Field.weight_eq]
    change read (1/5) (1/20) (33/50+7*(1-p)/5) (descriptionField p hp).total = _
    rw [htot, read_active hsecond]
    ring

theorem amount_feasible {h : ℝ} (hh : h ∈ Icc 0 (25/24)) :
    (amountField h hh).total = 1+h/2 ∧
    (1/10:ℝ)+(amountField h hh).z 1 = 19/20-h/40 ∧
    (1/10:ℝ) < 19/20-h/40 ∧
    2 * normalizedTarget (1/10) (1/20) (amountField h hh).z 0 = G h ∧
    4 * normalizedTarget (1/10) (1/20) (amountField h hh).z 0 = L h := by
  have htot : (amountField h hh).total = 1+h/2 := by
    simp [Field.total,pool,amountField,Fin.sum_univ_succ]
    ring
  have hd : (0:ℝ) < 1+(1/2)*h := by nlinarith [hh.1]
  have hg := calibrated_magnitude (γ := 2) (d := 21/40) (g := 1/20)
    (P := 1) (H := 1/2) (by norm_num) (by norm_num) hh.1 hd
  have he : 2 * normalizedTarget (1/10) (1/20) (amountField h hh).z 0 = G h := by
    change 2 * max ((1/20+21/40*h) / (amountField h hh).total - 1/20) 0 = _
    rw [htot]
    convert hg using 1 <;> norm_num [G]
    all_goals congr 1
    all_goals ring
  refine ⟨htot,?_,?_,he,?_⟩
  · dsimp [amountField]; ring
  · nlinarith [hh.2]
  · rw [L, ← he]; ring

/-- All inequalities are checked exactly in one common field and unit system.
The record contains conclusions only, never a supplied feasibility certificate. -/
structure RationalRegion : Prop where
  floor : (0:ℝ) < 1/10 ∧ (1/10:ℝ) < 49/10 ∧ (1/10:ℝ) < 182/25
  units : (200/600:ℝ)=1/3 ∧ (400/600:ℝ)=2/3 ∧ (600/600:ℝ)=1 ∧
    (100/2400:ℝ)=1/24 ∧ (2400/2400:ℝ)=1 ∧ (2500/2400:ℝ)=25/24
  fields : ∀ p (hp : p ∈ Icc 0 1),
    (benchmarkField p hp).total = 7 ∧ (descriptionField p hp).total = 10 ∧
    (descriptionField p hp).z 0 - (benchmarkField p hp).z 0 = 31/100 ∧
    (descriptionField p hp).z 1 - (benchmarkField p hp).z 1 = 31/100 ∧
    (descriptionField p hp).z 2 - (benchmarkField p hp).z 2 = 119/50 ∧
    (1/10:ℝ)+(descriptionField p hp).z 2 = 182/25 ∧
    (1/10:ℝ)+(benchmarkField p hp).z 2 = 49/10 ∧
    (descriptionField p hp).weight (1/5) (1/20) 0 = 2/25+7/10*p ∧
    (descriptionField p hp).weight (1/5) (1/20) 1 = 2/25+7/10*(1-p)
  calibration : intercept (1/5) (1/20) 7 3 (31/100) = 2/25 ∧
    DescriptionWeightsAlgebra.slope 7 3 = 7/10 ∧ crossing (1/5) (1/20) 3 (31/100) = 4/15 ∧
    (31/50:ℝ)+119/50=3
  complement : ∀ p, (2/25+7/10*p)+(2/25+7/10*(1-p)) = (43/50:ℝ)
  endpoints : w 0=0 ∧ w 1=1 ∧
    certainField.total = 206/25 ∧ certainField.weight (1/5) (1/20) 0 = 1 ∧
    (descriptionField 1 (by norm_num)).weight (1/5) (1/20) 0 = 39/50 ∧
    (10:ℝ)-206/25=44/25 ∧ (1:ℝ)-39/50=11/50 ∧
    impossibleField.weight (1/5) (1/20) 0 = 0
  weights : w (1/20)=23/200 ∧ w (19/20)=149/200 ∧
    w (1/3)=47/150 ∧ w (2/3)=41/75 ∧ w (1/3)<1/3 ∧ w (2/3)<2/3
  framing : G (1/3)-w (1/3)*G 1 = 121/1575 ∧
    L (2/3)-w (2/3)*L 1 = 61/225 ∧
    (0:ℝ)<121/1575 ∧ (0:ℝ)<61/225
  amounts : ∀ h (hh : h ∈ Icc 0 (25/24)),
    (amountField h hh).total = 1+h/2 ∧
    (1/10:ℝ)+(amountField h hh).z 1 = 19/20-h/40 ∧
    (1/10:ℝ)<19/20-h/40 ∧
    2*normalizedTarget (1/10) (1/20) (amountField h hh).z 0=G h ∧
    4*normalizedTarget (1/10) (1/20) (amountField h hh).z 0=L h
  cash : ratio 1 (1/2) (1/20) (1/24)=49/961 ∧
    ratio 1 (1/2) (19/20) (1/24)=931/979 ∧
    ce (1/20) (1/24)/(1/24)=368/3259 ∧
    ce (19/20) (1/24)/(1/24)=2384/3217 ∧
    G (ce (1/20) (1/24))=w (1/20)*G (1/24) ∧
    G (ce (19/20) (1/24))=w (19/20)*G (1/24) ∧
    L (ce (1/20) (1/24))=w (1/20)*L (1/24) ∧
    L (ce (19/20) (1/24))=w (19/20)*L (1/24) ∧
    (1/20:ℝ)<368/3259 ∧ (2384/3217:ℝ)<9/10
  allais : G (25/24)/G 1=75/73 ∧
    w (34/100)/w (33/100)=318/311 ∧
    (1-w (66/100))/w (33/100)=458/311 ∧
    1+(1-w (99/100))/w (33/100)=538/311 ∧
    (318/311:ℝ)<75/73 ∧ (75/73:ℝ)<458/311 ∧ (75/73:ℝ)<538/311 ∧
    fullSeparable (G 1) (G (25/24)) (w (33/100)) (w (66/100)) 0=10109/109500 ∧
    fullCumulative (G 1) (G (25/24)) (w (33/100)) (w (99/100)) 0=15949/109500 ∧
    reduced (G 1) (G (25/24)) (w (33/100)) (w (34/100)) 0=37/36500 ∧
    (0:ℝ)<37/36500 ∧ (0:ℝ)<10109/109500 ∧ (0:ℝ)<15949/109500

theorem rational_region : RationalRegion := by
  refine ⟨by norm_num,by norm_num,?_,?_,?_,?_,?_,?_,fun _ hh ↦ amount_feasible hh,?_,?_⟩
  · exact fun _ hp ↦ description_feasible hp
  · norm_num [intercept,DescriptionWeightsAlgebra.slope,crossing]
  · intro p; ring
  · norm_num [w,Field.total,Field.weight,normalizedTarget,pool,certainField,
      impossibleField,descriptionField,descriptionZ,Fin.sum_univ_succ]
  · norm_num [w]
  · norm_num [G,L,F,Prospect.branch,w]
  · norm_num [ratio,ce,w,G,L,F,Prospect.branch]
  · norm_num [G,F,Prospect.branch,w,fullSeparable,fullCumulative,reduced]

end
end MindFormal.ChoiceCurvature
