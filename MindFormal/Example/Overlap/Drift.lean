import MindFormal.Example.Overlap.Primitives
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! 05.10 (4),(19),(24): the complete writers and uniform triangular
coefficient bounds. There is no restriction on learned values. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def prediction (z : State) (i : Fin 18) : ℝ :=
  ∑ l, mindRelation z i l*mindActivity z l

def raw (u q : Fin 18 → ℝ) (z : State) (i : Fin 18) : ℝ :=
  drive (u i) (q i) (mindValue z i)+a*mindTrace z i ()+prediction z i

def writerRemainder (u q : Fin 18 → ℝ) (z : State) (i j : Fin 18) : ℝ :=
  (1/2)*mindTrace z j ()*(drive (u i) (q i) (mindValue z i)-u i-prediction z i)+
    (1/2)*mindActivity z i*(mindTrace z j ()-mindRelation z i j)

theorem presence_derivative (e : ℝ) (z : State) (hz : PhysicalMindState z) (i : Fin 18) :
    (mind e).drift.presenceDerivative (mindTrace z i) () = 1 := by
  have h := base.presenceDerivative_eq base_admissible (mindTrace z i) (hz.2 i) ()
  change canonicalPresenceGradient (base.toInstance base_admissible 0).presence
    (mindTrace z i) () = (base.presence () : ℝ) at h
  change canonicalPresenceGradient (base.toInstance base_admissible 0).presence
    (mindTrace z i) () = 1
  simpa only [base,CoholdingExample.rationalData,Rat.cast_one] using h

theorem presence_value (e : ℝ) (r : Unit → ℝ) : (mind e).drift.presence r = r () := by
  simp [mind,RationalMind.toInstance,EquationInstance.drift,base,CoholdingExample.rationalData]

theorem response_value (e : ℝ) (v : Fin 1 → ℝ) : (mind e).drift.response v 0 = v 0 := by
  simp [mind,RationalMind.toInstance,EquationInstance.drift,base,CoholdingExample.rationalData]

theorem complete_input (e : ℝ) (u q : Fin 18 → ℝ) (z : State) (i : Fin 18) :
    assembledInputs (mind e).drift u q z i = max (raw u q z i) 0 := by
  rfl

theorem complete_link (e : ℝ) (u q : Fin 18 → ℝ) (z : State) (i j : Fin 18) :
    assembledDrift (mind e).drift u q z (.inl (i,j)) =
      m*((1/2)*mindTrace z j ()*u i+writerRemainder u q z i j) := by
  simp [assembledDrift,mind,RationalMind.toInstance,EquationInstance.drift,
    base,CoholdingExample.rationalData,writerRemainder,prediction]
  ring

theorem complete_trace (e : ℝ) (u q : Fin 18 → ℝ) (z : State) (i : Fin 18) :
    assembledDrift (mind e).drift u q z (.inr (.inr (.inr (i,())))) =
      mindActivity z i-mindTrace z i () := by
  simp [assembledDrift,mind,RationalMind.toInstance,EquationInstance.drift,
    base,CoholdingExample.rationalData]

theorem complete_value (e : ℝ) (u q : Fin 18 → ℝ) (z : State)
    (hz : PhysicalMindState z) (i : Fin 18) :
    assembledDrift (mind e).drift u q z (.inr (.inr (.inl (i,0,())))) =
      mindTrace z i ()*(u 16+∑ j,
        (mindActivity z j-2*mindTrace z j ())*mindValue z j 0 ()) := by
  have hp (j : Fin 18) : assembledPresenceRate (mind e).drift z j =
      mindActivity z j-mindTrace z j () := by
    simp only [assembledPresenceRate,Fintype.sum_unique]
    rw [presence_derivative e z hz j]
    norm_num [mind,RationalMind.toInstance,EquationInstance.drift,base,CoholdingExample.rationalData]
  change (mind e).drift.presence (mindTrace z i)*(mind e).drift.η 0*
    (mind e).drift.response (assembledResidual (mind e).drift u z ()) 0 = _
  have hr := reward e u (0 : Fin 1)
  rw [presence_value,response_value]
  have heta : (mind e).drift.η 0 = 1 := by
    norm_num [mind,RationalMind.toInstance,EquationInstance.drift,base,CoholdingExample.rationalData]
  rw [heta,mul_one]
  congr 1
  unfold assembledResidual
  rw [hr]
  apply congrArg (u 16+·)
  apply Finset.sum_congr rfl
  intro j _
  have htau : (mind e).drift.τ () = 1 := by
    norm_num [mind,RationalMind.toInstance,EquationInstance.drift,base,CoholdingExample.rationalData]
  rw [hp,presence_value,htau,div_one]
  ring

/-- The first-exit box only bounds x,r,W. III's complete learned values
are unconstrained; their effect is paid by drive_bounds. -/
def teachingBox (z : State) : Prop := PhysicalMindState z ∧
  (∀ i, mindActivity z i ≤ 1) ∧ (∀ i, mindTrace z i () ≤ 1) ∧
  ∀ i j, |mindRelation z i j| ≤ K

theorem prediction_bound {z : State} (hz : teachingBox z) (i : Fin 18) :
    |prediction z i| ≤ n*K := by
  calc
    _ ≤ ∑ l, |mindRelation z i l*mindActivity z l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 18, K := Finset.sum_le_sum fun l _ ↦ by
      rw [abs_mul,abs_of_nonneg (hz.1.1 l)]
      simpa only [mul_one] using mul_le_mul (hz.2.2.2 i l) (hz.2.1 l)
        (hz.1.1 l) (by norm_num [K])
    _ = _ := by norm_num [n]

/-- The exact printed R*=79/2, retaining prediction and binding. -/
theorem remainder_bound {u q : Fin 18 → ℝ} {z : State}
    (hz : teachingBox z) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (i j : Fin 18) :
    |writerRemainder u q z i j| ≤ remainder := by
  have hd := drive_bounds (u := u i) (hq i) (mindValue z i)
  have hp := prediction_bound hz i
  have he : |drive (u i) (q i) (mindValue z i)-u i| ≤ 2 := by
    apply abs_le.mpr
    have ha := small_constants.1
    constructor <;> linarith [hd.1,hd.2]
  have he' : |drive (u i) (q i) (mindValue z i)-u i-prediction z i| ≤ 2+n*K :=
    (abs_sub _ _).trans (add_le_add he hp)
  have hr : |mindTrace z j ()-mindRelation z i j| ≤ 1+K :=
    (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (hz.1.2 j ())]; exact hz.2.2.1 j)
      (hz.2.2.2 i j))
  unfold writerRemainder
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (hz.1.2 j ()),abs_of_nonneg (hz.1.1 i)]
  norm_num only [abs_div,abs_one,abs_two]
  have h1 := mul_le_mul (hz.2.2.1 j) he' (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1)
  have h2 := mul_le_mul (hz.2.1 i) hr (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1)
  norm_num [n,K,remainder] at *
  nlinarith

theorem trace_velocity_bound {z : State} (hz : teachingBox z) (i : Fin 18) :
    |mindActivity z i-mindTrace z i ()| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hz.1.1 i,hz.2.2.1 i],by linarith [hz.2.1 i,hz.1.2 i ()]⟩

theorem test_writer_bound (e : ℝ) {u q : Fin 18 → ℝ} {z : State}
    (hz : teachingBox z) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (i j : Fin 18) :
    |assembledDrift (mind e).drift u q z (.inl (i,j))| ≤ m*Ftest := by
  rw [complete_link,abs_mul,abs_of_pos m_pos]
  apply mul_le_mul_of_nonneg_left _ m_pos.le
  apply (abs_add_le _ _).trans
  have hh : |(1/2)*mindTrace z j ()*u i| ≤ 1/2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hz.1.2 j ()),abs_of_nonneg (hu i).1]
    norm_num only [abs_div,abs_one,abs_two]
    nlinarith [mul_le_mul (hz.2.2.1 j) (hu i).2 (hu i).1 (by norm_num : (0 : ℝ) ≤ 1)]
  have hr := remainder_bound (u := u) hz hq i j
  norm_num [remainder,Ftest] at *
  linarith

end
end MindFormal.OverlapSource
