import MindFormal.Example.PageReductions.TellingCalendar
import MindFormal.Example.PageReductions.FadingWord
set_option linter.style.header false

/-! T1's labelled instantaneous-activity comparison. The actual finite-rate
matrix and read are enclosed separately by T2/T3. -/
namespace MindFormal.PageReductions.Telling
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators
variable {N : ℕ}

def antecedentTrace (rate a d s : ℝ) : ℝ :=
  a*(1-Real.exp (-rate*d))*Real.exp (-rate*d)*Real.exp (-rate*s)

/-- Exact D4 trace of the ordered p exposure during the following q phase. -/
theorem ordered_trace {rate d s : ℝ} (hr : 0 < rate) (hd : 0 ≤ d) (hs : 0 ≤ s) (a : ℝ) :
    expConv rate 0 (fun t ↦ stepJump d a t-stepJump (2*d) a t) (3*d+s) =
      antecedentTrace rate a d s := by
  rw [Fading.convolution_sub (stepJump_integrable _ _ _ _) (stepJump_integrable _ _ _ _),
    Fading.step_filter_le hr hd (by linarith),
    Fading.step_filter_le hr (by linarith) (by linarith)]
  have h1 : -rate*(3*d+s-d) = (-rate*d)+(-rate*d)+(-rate*s) := by ring
  have h2 : -rate*(3*d+s-2*d) = (-rate*d)+(-rate*s) := by ring
  rw [h1,h2,Real.exp_add,Real.exp_add,Real.exp_add]
  unfold antecedentTrace
  ring

/-- Exact D4 rise of q in its first presentation. -/
theorem consequent_trace {rate d s : ℝ} (hr : 0 < rate) (hd : 0 ≤ d)
    (hs : s ∈ Icc 0 d) (a : ℝ) :
    expConv rate 0 (fun t ↦ stepJump (3*d) a t-stepJump (4*d) a t) (3*d+s) =
      a*(1-Real.exp (-rate*s)) := by
  rw [Fading.convolution_sub (stepJump_integrable _ _ _ _) (stepJump_integrable _ _ _ _),
    Fading.step_filter_le hr (by linarith) (by linarith [hs.1]),
    expConv_stepJump hr (by linarith) (by linarith [hs.1])]
  have he : ¬4*d < 3*d+s := by linarith [hs.2]
  simp only [ite_eq_right he,sub_zero,add_sub_cancel_left]

/-- Substitution into the complete writer gives both original T1 equations.
The self-link remains in prediction and the binding loss remains in both rows. -/
theorem first_q_writer (P : Flat.Parameters N) (hsat : P.saturated = false)
    (z : MindState (Fin N) 1 Unit Unit) (u : Fin N → ℝ) (p q : Fin N)
    (a U d s : ℝ) (hx : ∀ i, mindActivity z i = if i = q then a else 0)
    (hrp : mindTrace z p () = antecedentTrace P.rate a d s)
    (hrq : mindTrace z q () = a * (1 - Real.exp (-P.rate * s))) (hu : u q = U) :
    let f := (1-P.β)*U+P.β*a
    (assembledDrift (canonicalPresenceData (Flat.mind P).drift) u 0 z (.inl (q,q)) =
      P.gain*a*(1-Real.exp (-P.rate*s))*(f-(1-P.β)*a*mindRelation z q q)-
        P.gain*P.β*a*mindRelation z q q) ∧
    (assembledDrift (canonicalPresenceData (Flat.mind P).drift) u 0 z (.inl (q,p)) =
      P.gain*antecedentTrace P.rate a d s*(f-(1-P.β)*a*mindRelation z q q)-
        P.gain*P.β*a*mindRelation z q p) := by
  have hpred : (∑ j, mindRelation z q j*mindActivity z j) = mindRelation z q q*a := by
    simp only [hx,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hq : mindActivity z q = a := by simp [hx]
  have he (j : Fin N) :
      assembledDrift (canonicalPresenceData (Flat.mind P).drift) u 0 z (.inl (q,j)) =
        ((1-P.β)*mindTrace z j ()*(U-mindRelation z q q*a)+
          P.β*a*(mindTrace z j ()-mindRelation z q j))*P.gain := by
    change ((1-P.β)*(Flat.mind P).drift.presence (mindTrace z j)*
      (u q+P.focus*0-∑ k, mindRelation z q k*mindActivity z k)+
      P.β*mindActivity z q*((Flat.mind P).drift.presence (mindTrace z j)-mindRelation z q
        j))*P.gain = _
    have hp (r : Unit → ℝ) : (Flat.mind P).drift.presence r = r () := by
      change PageFamily.presence P.saturated r = r ()
      rw [hsat]
      rfl
    simp only [hp,hu,hpred,hq,mul_zero,add_zero]
  dsimp only
  rw [he q,he p,hrp,hrq]
  constructor <;> ring

/-- The exact first-order forward dose for one ordered telling. -/
theorem first_forward_dose {rate : ℝ} (hr : 0 < rate) (a d gain f : ℝ) :
    (∫ s in (0:ℝ)..d, gain*f*antecedentTrace rate a d s) =
      gain*f*a/rate*Real.exp (-rate*d)*(1-Real.exp (-rate*d))^2 := by
  have hi : (∫ s in (0:ℝ)..d, Real.exp (-rate*s)) = (1-Real.exp (-rate*d))/rate := by
    have hd : ∀ s ∈ uIcc (0:ℝ) d,
        HasDerivAt (fun s ↦ -Real.exp (-rate*s)/rate) (Real.exp (-rate*s)) s := by
      intro s _
      convert ((((hasDerivAt_id s).const_mul (-rate)).exp).neg).div_const rate using 1 <;>
        simp only [id_eq, Pi.neg_apply]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s ↦ Real.exp (-rate*s)).intervalIntegrable _ _)]
    simp
    ring
  have hf : (fun s ↦ gain*f*antecedentTrace rate a d s) =
      fun s ↦ (gain*f*a*(1-Real.exp (-rate*d))*Real.exp (-rate*d))*Real.exp (-rate*s) := by
    funext s
    unfold antecedentTrace
    ring
  rw [hf,intervalIntegral.integral_const_mul,hi]
  ring

end
end MindFormal.PageReductions.Telling
