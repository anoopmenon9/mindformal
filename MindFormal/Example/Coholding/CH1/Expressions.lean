import MindFormal.Example.Coholding.CH1.Taylor
import MindFormal.Example.Coholding.CH1.QuadraticJet
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Expressions for the complete CH1 drift. The nonlinear drive, the
self-including target pool, both residual elements, both native value
rates, both relation writers and the full residual gain are retained. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory RExpr
open scoped BigOperators NNReal
variable {V : Type}

def ratioE (a : RExpr V) : RExpr V := .mul a (.inv (.add (.const 1) a))

def driveE (eps : RExpr V) (z : Coord → RExpr V) (u q : Fin 3 → RExpr V)
    (i : Fin 3) : RExpr V :=
  .add (.add (u i) (.mul (.mul eps eps) (q i)))
    (.mul (.mul (.mul eps eps) (ratioE (u i)))
      (.add (ratioE (.abs (z (.inr (.inr (.inl (i,0,())))))))
        (ratioE (.abs (z (.inr (.inr (.inl (i,1,())))))))))

def residualE (z : Coord → RExpr V) (u : Fin 3 → RExpr V) (b : Fin 2) : RExpr V :=
  .add (if b = 0 then .add (u 0) (u 1) else .add (.smul 2 (u 0)) (.smul 3 (u 1)))
    (.sumL (List.finRange 3) fun j ↦
      .mul (.sub (z (.inr (.inl j))) (.smul 2 (z (.inr (.inr (.inr (j,())))))))
        (z (.inr (.inr (.inl (j,b,()))))))

def gainE (z : Coord → RExpr V) (u : Fin 3 → RExpr V) : RExpr V :=
  .add (.const 1) (ratioE (.add (.abs (residualE z u 0)) (.abs (residualE z u 1))))

def predictionE (z : Coord → RExpr V) (i : Fin 3) : RExpr V :=
  .sumL (List.finRange 3) fun j ↦ .mul (z (.inl (i,j))) (z (.inr (.inl j)))

def inputE (eps : RExpr V) (z : Coord → RExpr V) (u q : Fin 3 → RExpr V)
    (i : Fin 3) : RExpr V :=
  .pos (.add (.add (driveE eps z u q i)
    (.mul (.mul eps eps) (z (.inr (.inr (.inr (i,()))))))) (predictionE z i))

def targetE (eps : RExpr V) (z : Coord → RExpr V) (u q : Fin 3 → RExpr V)
    (i : Fin 3) : RExpr V :=
  .pos (.sub (.mul (inputE eps z u q i)
    (.inv (.add (.const 1) (.sumL (List.finRange 3) (inputE eps z u q))))) (.smul (1/6) eps))

def driftE (eps : RExpr V) (z : Coord → RExpr V) (u q : Fin 3 → RExpr V) :
    Coord → RExpr V
  | .inl (i,j) => .mul
      (.add (.smul (1/2) (.mul (z (.inr (.inr (.inr (j,())))))
        (.sub (driveE eps z u q i) (predictionE z i))))
        (.smul (1/2) (.mul (z (.inr (.inl i)))
          (.sub (z (.inr (.inr (.inr (j,()))))) (z (.inl (i,j))))))) (gainE z u)
  | .inr (.inl i) => .sub (targetE eps z u q i) (z (.inr (.inl i)))
  | .inr (.inr (.inl (i,b,_))) =>
      .mul (.smul (if b = 0 then 1 else 2) (z (.inr (.inr (.inr (i,())))))) (residualE z u b)
  | .inr (.inr (.inr (i,_))) => .sub (z (.inr (.inl i))) (z (.inr (.inr (.inr (i,())))))

def rightInputE (joint : Bool) : Fin 3 → RExpr (Fin 2) :=
  ![.var 0,if joint then .var 0 else .const 0,.const 0]

def focusE : Fin 3 → RExpr (Fin 2) := ![.const 1,.const 0,.const 0]

def defectE (joint : Bool) (c : Coord) : RExpr (Fin 2) :=
  .sub (driftE (.var 0) (approximateE joint) (rightInputE joint) focusE c) (velocityE joint c)

def explicitResidual (u : Fin 3 → ℝ) (z : State) (b : Fin 2) : ℝ :=
  (if b = 0 then u 0+u 1 else 2*u 0+3*u 1)+
    ∑ j, (mindActivity z j-2*mindTrace z j ())*mindValue z j b ()

def explicitInput (ε : ℝ) (u q : Fin 3 → ℝ) (z : State) (i : Fin 3) : ℝ :=
  max ((u i+ε^2*q i+ε^2*Saturation.ratio (u i)*
    (Saturation.magnitude (mindValue z i 0 ())+Saturation.magnitude (mindValue z i 1 ())))+
      ε^2*mindTrace z i ()+∑ j, mindRelation z i j*mindActivity z j) 0

def explicitTarget (ε : ℝ) (u q : Fin 3 → ℝ) (z : State) (i : Fin 3) : ℝ :=
  max (explicitInput ε u q z i/(1+∑ j, explicitInput ε u q z j)-ε/6) 0

def explicitDrift (ε : ℝ) (u q : Fin 3 → ℝ) (z : State) : State := fun c ↦
  match c with
  | .inl (i,j) =>
      ((1/2)*mindTrace z j ()*((u i+ε^2*q i+ε^2*Saturation.ratio (u i)*
          (Saturation.magnitude (mindValue z i 0 ())+Saturation.magnitude (mindValue z i 1 ())))-
        ∑ l, mindRelation z i l*mindActivity z l)+
        (1/2)*mindActivity z i*(mindTrace z j ()-mindRelation z i j))*
      (1+Saturation.ratio (|explicitResidual u z 0|+|explicitResidual u z 1|))
  | .inr (.inl i) => explicitTarget ε u q z i-mindActivity z i
  | .inr (.inr (.inl (i,b,_))) =>
      (if b = 0 then 1 else 2)*mindTrace z i ()*explicitResidual u z b
  | .inr (.inr (.inr (i,_))) => mindActivity z i-mindTrace z i ()

theorem eval_driftE (eps : RExpr V) (z : Coord → RExpr V) (u q : Fin 3 → RExpr V)
    (ρ : V → ℝ) (c : Coord) :
    (driftE eps z u q c).eval ρ =
      explicitDrift (eps.eval ρ) (fun i ↦ (u i).eval ρ) (fun i ↦ (q i).eval ρ)
        (fun c ↦ (z c).eval ρ) c := by
  have hd (i : Fin 3) : (driveE eps z u q i).eval ρ =
      (u i).eval ρ+(eps.eval ρ)^2*(q i).eval ρ+(eps.eval ρ)^2*Saturation.ratio ((u i).eval ρ)*
        (Saturation.magnitude ((z (.inr (.inr (.inl (i,0,()))))).eval ρ)+
          Saturation.magnitude ((z (.inr (.inr (.inl (i,1,()))))).eval ρ)) := by
    simp [driveE,ratioE,RExpr.eval,Saturation.ratio,Saturation.magnitude,div_eq_mul_inv,pow_two]
  have hr (b : Fin 2) : (residualE z u b).eval ρ =
      explicitResidual (fun i ↦ (u i).eval ρ) (fun c ↦ (z c).eval ρ) b := by
    fin_cases b <;> simp [residualE,RExpr.eval,explicitResidual,RationalMind.listSum_finRange,
      mindActivity,mindTrace,mindValue,RExpr.smul]
  have hi (i : Fin 3) : (inputE eps z u q i).eval ρ =
      explicitInput (eps.eval ρ) (fun i ↦ (u i).eval ρ) (fun i ↦ (q i).eval ρ)
        (fun c ↦ (z c).eval ρ) i := by
    simp [inputE,hd,predictionE,RExpr.eval,explicitInput,RationalMind.listSum_finRange,
      mindRelation,mindActivity,mindTrace,mindValue,pow_two]
  have ht (i : Fin 3) : (targetE eps z u q i).eval ρ =
      explicitTarget (eps.eval ρ) (fun i ↦ (u i).eval ρ) (fun i ↦ (q i).eval ρ)
        (fun c ↦ (z c).eval ρ) i := by
    simp [targetE,RExpr.eval,RExpr.smul,hi,explicitTarget,RationalMind.listSum_finRange,
      div_eq_mul_inv]
    ring_nf
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩))
  · simp only [driftE,explicitDrift,RExpr.eval_sub,RExpr.eval,RExpr.smul,hd,predictionE,gainE,ratioE,hr,
      RExpr.eval_sumL,RationalMind.listSum_finRange,mindActivity,mindTrace,mindRelation,
      mindValue,Saturation.ratio,div_eq_mul_inv,Rat.cast_one]
    ring
  · simp [driftE,explicitDrift,ht,mindActivity]
  · fin_cases b <;> simp [driftE,explicitDrift,RExpr.eval,RExpr.smul,hr,mindTrace]
  · simp [driftE,explicitDrift,mindActivity,mindTrace]

/-- Connect the expression language to the admitted CH1 instance. The
presence derivative is the canonical derivative, not a supplied writer. -/
theorem explicit_drift (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (u q : Fin 3 → ℝ) (z : State) (hz : PhysicalMindState z) (c : Coord) :
    assembledDrift (mind joint ε hε hs e).drift u q z c = explicitDrift ε u q z c := by
  let d := (mind joint ε hε hs e).drift
  have hν : d.activity.ν = 1 := by norm_num [d,EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hσ : d.activity.σ = 1 := by norm_num [d,EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hgate : d.activity.g = (ε:ℝ)/6 := by norm_num [d,EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hβ : d.β = 1/2 := by norm_num [d,EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hτ : d.τ () = 1 := by norm_num [d,EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hrate (l : Unit) : d.rate l = 1 := by norm_num [d,EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hη (b : Fin 2) : d.η b = if b = 0 then 1 else 2 := by
    fin_cases b <;> norm_num [d,EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hdrive (i : Fin 3) : d.drive (u i) (q i) (mindValue z i) =
      drive ε (u i) (q i) (mindValue z i) := rfl
  have hp (r : Unit → ℝ) : d.presence r = r () :=
    (exact_coefficients joint ε hε hs e r 0).2.2.2.1
  have hR (r : Unit → ℝ) : d.residue r = (ε:ℝ)^2*r () :=
    (exact_coefficients joint ε hε hs e r 0).2.2.1
  have hresp (w : Fin 2 → ℝ) : d.response w = w :=
    (exact_coefficients joint ε hε hs e 0 w).2.2.2.2
  have hc (i : Fin 3) : d.presenceDerivative (mindTrace z i) () = 1 := by
    change ((data joint ε).drift (data_admissible joint ε hε hs)).presenceDerivative (mindTrace z i) () = _
    simpa only [data,Rat.cast_one] using
      (data joint ε).presenceDerivative_eq (data_admissible joint ε hε hs) (mindTrace z i) (hz.2 i) ()
  have hpr (i : Fin 3) : assembledPresenceRate d z i = mindActivity z i-mindTrace z i () := by
    simp only [assembledPresenceRate,Fintype.sum_unique,hrate,hc,one_mul]
  have hr (b : Fin 2) : assembledResidual d u z () b = explicitResidual u z b := by
    have hd : d.reward u b = if b = 0 then u 0+u 1 else 2*u 0+3*u 1 := by
      have hh := exact_delivery joint ε hε hs e u
      fin_cases b
      · simpa using hh.1
      · simpa using hh.2
    simp only [assembledResidual,hd,hpr,hp,hτ,div_one,explicitResidual]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (i : Fin 3) : assembledInputs d u q z i = explicitInput ε u q z i := by
    change max (rawInput (fun j ↦ drive ε (u j) (q j) (mindValue z j))
      (fun j ↦ d.residue (mindTrace z j)) (mindRelation z) (mindActivity z) i) 0 = _
    simp only [rawInput,hR,drive,explicitInput]
  have hg : d.gain (fun a b ↦ |assembledResidual d u z a b|) =
      1+Saturation.ratio (|explicitResidual u z 0|+|explicitResidual u z 1|) := by
    change gain (fun a b ↦ |assembledResidual d u z a b|) = _
    simp only [gain,abs_abs,hr]
  have ht (i : Fin 3) : normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q z) i =
      explicitTarget ε u q z i := by
    simp only [hσ,hgate,normalizedTarget,pool,hi,explicitTarget]
  change assembledDrift d u q z c = _
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩))
  · simp only [assembledDrift,Sum.elim_inl,hβ,hp,hg,hdrive]
    dsimp only [explicitDrift,drive]
    ring
  · simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hν,ht,one_mul]
    rfl
  · cases t
    change d.presence (mindTrace z i)*d.η b*d.response (assembledResidual d u z ()) b = _
    rw [hp,hresp,hr,hη]
    dsimp only [explicitDrift]
    ring
  · cases l
    simp only [assembledDrift,Sum.elim_inr,hrate,one_mul]
    rfl

end
end MindFormal.CoholdingCH1
