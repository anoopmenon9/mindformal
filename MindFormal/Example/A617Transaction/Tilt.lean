import MindFormal.Example.A617Transaction.Consequential
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set ContentPermutation
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq

def contrastDirection : Coord → ℝ
  | .inr (.inr (.inl (i,b,_))) => if b=1 then (if i=1 then 1 else if i=2 then -1 else 0) else 0
  | _ => 0

def tilt (s : MindState (Fin 3) 2 Unit (Fin 2)) (z : ℝ) :
    MindState (Fin 3) 2 Unit (Fin 2) := s+z • contrastDirection

@[simp] theorem tilt_activity (s : MindState (Fin 3) 2 Unit (Fin 2)) (z : ℝ) :
    mindActivity (tilt s z)=mindActivity s := by
  funext i
  simp [mindActivity,tilt,contrastDirection]
@[simp] theorem tilt_trace (s : MindState (Fin 3) 2 Unit (Fin 2)) (z : ℝ) :
    mindTrace (tilt s z)=mindTrace s := by
  funext i l
  simp [mindTrace,tilt,contrastDirection]
@[simp] theorem tilt_relation (s : MindState (Fin 3) 2 Unit (Fin 2)) (z : ℝ) :
    mindRelation (tilt s z)=mindRelation s := by
  funext i j
  simp [mindRelation,tilt,contrastDirection]

theorem tilt_physical {s : MindState (Fin 3) 2 Unit (Fin 2)} (hs : PhysicalMindState s) (z : ℝ) :
    PhysicalMindState (tilt s z) := by simpa only [PhysicalMindState,tilt_activity,tilt_trace] using hs

theorem twin_coefficients {ε : ℝ} (s : MindState (Fin 3) 2 Unit (Fin 2))
    (hs : state swap s=s) (a : Unit) :
    assembledPresenceRate (mind ε).drift s 1-(mind ε).drift.presence (mindTrace s 1)/(mind ε).drift.τ a=
      assembledPresenceRate (mind ε).drift s 2-(mind ε).drift.presence (mindTrace s 2)/(mind ε).drift.τ a := by
  have hx : mindActivity s 2=mindActivity s 1 := congrFun hs (.inr (.inl 1))
  have hr : mindTrace s 2=mindTrace s 1 := funext fun l ↦ congrFun hs (.inr (.inr (.inr (1,l))))
  simp only [assembledPresenceRate,hr,hx]

set_option linter.flexible false in
/-- Antisymmetric value increments cancel in the complete forecast,
including dc(r) xdot's term. The global surprise gain is therefore unchanged. -/
theorem tilt_residual {ε : ℝ} (s : MindState (Fin 3) 2 Unit (Fin 2)) (z : ℝ)
    (hs : state swap s=s) (u : Fin 3 → ℝ) (a : Unit) (b : Fin 2) :
    assembledResidual (mind ε).drift u (tilt s z) a b=
      assembledResidual (mind ε).drift u s a b := by
  have hc := twin_coefficients (ε := ε) s hs a
  have hp (i : Fin 3) : assembledPresenceRate (mind ε).drift (tilt s z) i=
      assembledPresenceRate (mind ε).drift s i := by
    simp only [assembledPresenceRate,tilt_trace,tilt_activity]
  simp only [assembledResidual,hp,tilt_trace]
  fin_cases b
  · simp [mindValue,tilt,contrastDirection,Fin.sum_univ_succ]
  · simp [mindValue,tilt,contrastDirection,Fin.sum_univ_succ]
    rw [hc]
    ring

theorem tilt_drift {ε : ℝ} (s : MindState (Fin 3) 2 Unit (Fin 2)) (z : ℝ)
    (hs : state swap s=s) (u q : Fin 3 → ℝ) :
    assembledDrift (mind ε).drift u q (tilt s z)=assembledDrift (mind ε).drift u q s := by
  have hd (i : Fin 3) : (mind ε).drift.drive (u i) (q i) (mindValue (tilt s z) i)=
      (mind ε).drift.drive (u i) (q i) (mindValue s i) := rfl
  have hJ : assembledInputs (mind ε).drift u q (tilt s z)=assembledInputs (mind ε).drift u q s := by
    funext i
    simp [assembledInputs,tilt_trace,tilt_relation,tilt_activity,hd]
  have hR : assembledResidual (mind ε).drift u (tilt s z)=
      assembledResidual (mind ε).drift u s := by
    funext a b
    exact tilt_residual s z hs u a b
  funext c
  rcases c with ij | (i | (iba | il)) <;>
    simp only [assembledDrift,Sum.elim_inl,Sum.elim_inr,tilt_trace,tilt_relation,tilt_activity,
      hd,hJ,hR]

theorem tilt_contrast {s : MindState (Fin 3) 2 Unit (Fin 2)}
    (hs : state swap s=s) (z : ℝ) :
    mindValue (tilt s z) 1 1 ()-mindValue (tilt s z) 2 1 ()=2*z := by
  have hv : mindValue s 2 1 ()=mindValue s 1 1 () := congrFun hs (.inr (.inr (.inl (1,1,()))))
  simp only [mindValue,tilt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,contrastDirection,
    ite_true] at *
  norm_num at *
  linarith

end
end MindFormal.A617Transaction.Symmetric
