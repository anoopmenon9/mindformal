import MindTag
import MindFormal.Chapters.Ch17.A640Standards.WorkedNumerics

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.HeldStandards
noncomputable section
open Set A640Standards.HeldPool A640Standards.HeldPool.Worked

def correct (actual expected:Fin 2→Bool) : Prop := actual=expected
def maximum (u:Fin 2→ℝ) (a:Fin 2) : Prop := ∀ j,u j ≤ u a
def NashPair (u:Fin 2→Fin 2→ℝ) (a b:Fin 2) : Prop :=
  (∀ j,u j b ≤ u a b) ∧ (∀ j,u j a ≤ u b a)
def dominant (a:Fin 2) (i _j:Fin 2) : ℝ := if i=a then 1 else 0
def coordinate (i j:Fin 2) : ℝ := if i=j then 1 else 0
def anticordinate (i j:Fin 2) : ℝ := if i=j then 0 else 1

/-- RM1.19 consequence counterexamples. P: exactly the printed positive
held targets, time, awareness threshold and two interpretations. H: this
noise-free comparison. Steps: none. C: diffuse-only and focused-only exact
mask tests, both on the valid first conclusion, and neither for (0,1).
No finite noisy enclosure is asserted to prove an exact native equality. -/
@[clause "19.27" 75]
theorem result_logic_19_27_75_L642 :
    (∀ i:Fin 2,((1/5:ℝ) ≤ activity (1/10) 3 (rise 1 3) (exampleSupport i) ↔
      (![true,true]:Fin 2→Bool) i=true)) ∧
    (∀ i:Fin 2,((1/5:ℝ) ≤ activity (1/10) (9/2) (rise 1 3) (exampleSupport i) ↔
      (![true,false]:Fin 2→Bool) i=true)) ∧
    (correct ![true,true] ![true,true] ∧ ¬correct ![true,false] ![true,true]) ∧
    (correct ![true,false] ![true,false] ∧ ¬correct ![true,true] ![true,false]) ∧
    ((![true,true]:Fin 2→Bool) 0=true ∧ (![true,false]:Fin 2→Bool) 0=true) ∧
    (¬correct ![true,true] ![false,true] ∧ ¬correct ![true,false] ![false,true]) := by
  obtain ⟨hD1,hD2,hF1,hF2⟩:=example_bits
  refine ⟨?_,?_,by norm_num [correct,funext_iff,Fin.forall_fin_succ],
    by norm_num [correct,funext_iff,Fin.forall_fin_succ],by decide,
    by norm_num [correct,funext_iff,Fin.forall_fin_succ]⟩
  · intro i
    fin_cases i <;> norm_num [exampleSupport] at * <;> assumption
  · intro i
    fin_cases i <;> norm_num [exampleSupport] at * <;> assumption

/-- RM1.19 probability counterexamples, at two units fixed before each
comparison. P: the same two actual held activity vectors. H: each declared
fixed frequency pair/unit. Steps: none. C: each mode can be the uniquely
calibrated one; no single positive unit normalizes both, and chi=1
normalizes neither. Other supports and the floor remain in the full pool. -/
@[clause "19.27" 80]
theorem result_probability_19_27_80_L642 :
    let h:=rise 1 3
    let D:Fin 2→ℝ:=![h*(13/30),h*(7/30)]
    let F:Fin 2→ℝ:=![h*(23/90),h*(11/90)]
    (D 0/(2*h/3)=13/20 ∧ D 1/(2*h/3)=7/20) ∧
    ¬(F 0/(2*h/3)=13/20 ∧ F 1/(2*h/3)=7/20) ∧
    (F 0/(17*h/45)=23/34 ∧ F 1/(17*h/45)=11/34) ∧
    ¬(D 0/(17*h/45)=23/34 ∧ D 1/(17*h/45)=11/34) ∧
    (∀ χ:ℝ,0<χ → ¬((D 0+D 1)/χ=1 ∧ (F 0+F 1)/χ=1)) ∧
    (D 0+D 1≠1 ∧ F 0+F 1≠1) := by
  have hh:0<rise 1 3:=(rise_bounds (ν:=1) (H:=3) (by norm_num) (by norm_num)).1
  have hu:rise 1 3<1:=(rise_bounds (ν:=1) (H:=3) (by norm_num) (by norm_num)).2
  dsimp only
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have hne:rise 1 3≠0:=hh.ne'
  refine ⟨⟨by field_simp;ring,by field_simp;ring⟩,?_,
    ⟨by field_simp;ring,by field_simp;ring⟩,?_,?_,?_⟩
  · rintro ⟨h,_⟩
    field_simp at h
    nlinarith
  · rintro ⟨h,_⟩
    field_simp at h
    nlinarith
  · intro χ hχ h
    have h0:rise 1 3*(13/30)+rise 1 3*(7/30)=χ:=(div_eq_one_iff_eq hχ.ne').mp h.1
    have h1:rise 1 3*(23/90)+rise 1 3*(11/90)=χ:=(div_eq_one_iff_eq hχ.ne').mp h.2
    nlinarith
  · constructor <;> nlinarith

/-- RM1.19 probability counterexamples, at two units fixed before each
comparison. P: the same two actual held activity vectors. H: each declared
fixed frequency pair/unit. Steps: none. C: each mode can be the uniquely
calibrated one; no single positive unit normalizes both, and chi=1
normalizes neither. Other supports and the floor remain in the full pool. -/
@[clause "19.27" 75]
theorem result_probability_19_27_80_L642_clause_75 :
    let h:=rise 1 3
    let D:Fin 2→ℝ:=![h*(13/30),h*(7/30)]
    let F:Fin 2→ℝ:=![h*(23/90),h*(11/90)]
    (D 0/(2*h/3)=13/20 ∧ D 1/(2*h/3)=7/20) ∧
    ¬(F 0/(2*h/3)=13/20 ∧ F 1/(2*h/3)=7/20) ∧
    (F 0/(17*h/45)=23/34 ∧ F 1/(17*h/45)=11/34) ∧
    ¬(D 0/(17*h/45)=23/34 ∧ D 1/(17*h/45)=11/34) ∧
    (∀ χ:ℝ,0<χ → ¬((D 0+D 1)/χ=1 ∧ (F 0+F 1)/χ=1)) ∧
    (D 0+D 1≠1 ∧ F 0+F 1≠1) := by
  have hh:0<rise 1 3:=(rise_bounds (ν:=1) (H:=3) (by norm_num) (by norm_num)).1
  have hu:rise 1 3<1:=(rise_bounds (ν:=1) (H:=3) (by norm_num) (by norm_num)).2
  dsimp only
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have hne:rise 1 3≠0:=hh.ne'
  refine ⟨⟨by field_simp;ring,by field_simp;ring⟩,?_,
    ⟨by field_simp;ring,by field_simp;ring⟩,?_,?_,?_⟩
  · rintro ⟨h,_⟩
    field_simp at h
    nlinarith
  · rintro ⟨h,_⟩
    field_simp at h
    nlinarith
  · intro χ hχ h
    have h0:rise 1 3*(13/30)+rise 1 3*(7/30)=χ:=(div_eq_one_iff_eq hχ.ne').mp h.1
    have h1:rise 1 3*(23/90)+rise 1 3*(11/90)=χ:=(div_eq_one_iff_eq hχ.ne').mp h.2
    nlinarith
  · constructor <;> nlinarith

/-- RM1.19 utility counterexamples. P: the same first-act comparison:
diffuse chooses index1 (act2), focused index0 (act1), as example_winners
proves from both full first-hit races. H: a utility table fixed before the
comparison. Steps: none. C: maximizer-support membership has exactly the
two opposite inequalities, hence either mode alone or both at a tie. -/
@[clause "19.27" 81]
theorem result_utility_19_27_81_L642 (u:Fin 2→ℝ) :
    (maximum u 1 ↔ u 0 ≤ u 1) ∧ (maximum u 0 ↔ u 1 ≤ u 0) ∧
    (maximum (fun i:Fin 2 ↦ (i:ℝ)) 1 ∧ ¬maximum (fun i:Fin 2 ↦ (i:ℝ)) 0) ∧
    (maximum (fun i:Fin 2 ↦ -(i:ℝ)) 0 ∧ ¬maximum (fun i:Fin 2 ↦ -(i:ℝ)) 1) ∧
    (maximum (fun _:Fin 2 ↦ (0:ℝ)) 0 ∧ maximum (fun _:Fin 2 ↦ (0:ℝ)) 1) := by
  norm_num [maximum,Fin.forall_fin_succ]

/-- RM1.19 utility counterexamples. P: the same first-act comparison:
diffuse chooses index1 (act2), focused index0 (act1), as example_winners
proves from both full first-hit races. H: a utility table fixed before the
comparison. Steps: none. C: maximizer-support membership has exactly the
two opposite inequalities, hence either mode alone or both at a tie. -/
@[clause "19.27" 75]
theorem result_utility_19_27_81_L642_clause_75 (u:Fin 2→ℝ) :
    (maximum u 1 ↔ u 0 ≤ u 1) ∧ (maximum u 0 ↔ u 1 ≤ u 0) ∧
    (maximum (fun i:Fin 2 ↦ (i:ℝ)) 1 ∧ ¬maximum (fun i:Fin 2 ↦ (i:ℝ)) 0) ∧
    (maximum (fun i:Fin 2 ↦ -(i:ℝ)) 0 ∧ ¬maximum (fun i:Fin 2 ↦ -(i:ℝ)) 1) ∧
    (maximum (fun _:Fin 2 ↦ (0:ℝ)) 0 ∧ maximum (fun _:Fin 2 ↦ (0:ℝ)) 1) := by
  norm_num [maximum,Fin.forall_fin_succ]

/-- RM1.19 deterministic repeated two-player comparison. P: the same
declared actions (2,2) and (1,1), with no native independence or invariant
law inferred. H: each displayed payoff table fixed before comparison.
Steps: none. C: dominant-act2 diffuse only, dominant-act1 focused only,
coordination both, strict anti-coordination neither. These are exhaustive
unilateral menu checks, not a scalarization of the vector value writer. -/
@[clause "19.27" 82]
theorem result_game_19_27_82_L642 :
    (NashPair (dominant 1) 1 1 ∧ ¬NashPair (dominant 1) 0 0) ∧
    (NashPair (dominant 0) 0 0 ∧ ¬NashPair (dominant 0) 1 1) ∧
    (NashPair coordinate 0 0 ∧ NashPair coordinate 1 1) ∧
    (¬NashPair anticordinate 0 0 ∧ ¬NashPair anticordinate 1 1) := by
  norm_num [NashPair,dominant,coordinate,anticordinate,Fin.forall_fin_succ]

/-- RM1.19 deterministic repeated two-player comparison. P: the same
declared actions (2,2) and (1,1), with no native independence or invariant
law inferred. H: each displayed payoff table fixed before comparison.
Steps: none. C: dominant-act2 diffuse only, dominant-act1 focused only,
coordination both, strict anti-coordination neither. These are exhaustive
unilateral menu checks, not a scalarization of the vector value writer. -/
@[clause "19.27" 75]
theorem result_game_19_27_82_L642_clause_75 :
    (NashPair (dominant 1) 1 1 ∧ ¬NashPair (dominant 1) 0 0) ∧
    (NashPair (dominant 0) 0 0 ∧ ¬NashPair (dominant 0) 1 1) ∧
    (NashPair coordinate 0 0 ∧ NashPair coordinate 1 1) ∧
    (¬NashPair anticordinate 0 0 ∧ ¬NashPair anticordinate 1 1) := by
  norm_num [NashPair,dominant,coordinate,anticordinate,Fin.forall_fin_succ]

end
end MindFormal.A640SharedReports.HeldStandards
