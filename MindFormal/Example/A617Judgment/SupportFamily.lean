import MindFormal.Example.PageFamily
import MindFormal.Tools.A617Judgment.SupportPrimitives
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Port (d : ℕ) := Fin (d+3)
abbrev Coord (d : ℕ) := CoordinateIndex (Port d) 2 Unit Unit

def optionPort {d : ℕ} (i : Fin d) : Port d := i.castAdd 3
def primaryPort (d : ℕ) (b : Fin 2) : Port d := ⟨d+b,by omega⟩
def backgroundPort (d : ℕ) : Port d := ⟨d+2,by omega⟩
def primarySet (d : ℕ) : Finset (Port d) := Finset.univ.image (primaryPort d)

theorem primaryPort_mem (d : ℕ) (b : Fin 2) : primaryPort d b ∈ primarySet d :=
  Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

structure Parameters (d : ℕ) where
  activity : ActivityParameters
  β : ℝ
  m : ℝ
  η : ℝ
  τ : ℝ
  rate : ℝ
  ε : ℝ
  Ls : ℝ
  cv : ℝ
  dp : ℝ
  R : ℝ
  quiet : ℝ
  sW : ℝ
  sv : ℝ
  attention : ℝ
  omega : ℝ
  on : Port d → ℝ
  pause : Bool → ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  m_pos : 0 < m
  η_pos : 0 < η
  τ_pos : 0 < τ
  rate_pos : 0 < rate
  ε_pos : 0 < ε
  Ls_pos : 0 < Ls
  cv_pos : 0 < cv
  dp_pos : 0 < dp
  R_pos : 0 < R
  quiet_pos : 0 < quiet
  quiet_lt_on : ∀ i, quiet < on i
  sW_pos : 0 < sW
  sv_pos : 0 < sv
  attention_pos : 0 < attention
  omega_pos : 0 < omega
  pause_pos : ∀ c, 0 < pause c

variable {d : ℕ} (P : Parameters d)
namespace Parameters

def deliveryMap : ({i // i ∈ primarySet d} → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  P.dp⁻¹ • LinearMap.pi (fun b ↦ LinearMap.proj ⟨primaryPort d b,primaryPort_mem d b⟩)

def fullDelivery : (Port d → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  P.dp⁻¹ • LinearMap.pi (fun b ↦ LinearMap.proj (primaryPort d b))

def outputMap : (ℝ × Values) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ Values+P.cv •
    ((ContinuousLinearMap.proj (R := ℝ) ()).comp
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ Values)))

theorem outputMap_apply (z : ℝ × Values) : P.outputMap z=z.1+P.cv*z.2 1 () := rfl

def loading (z : InstanceArguments (d + 3) 2 Unit Unit) (c j : Coord d) : ℝ :=
  match c with
  | .inl _ => if j=c then P.sW else 0
  | .inr (.inl i) => if j=c then activityNoise P.R P.quiet (P.on i) (z.2.1 i) else 0
  | .inr (.inr (.inl _)) => if j=c then P.sv else 0
  | .inr (.inr (.inr _)) => 0

/-- An admitted auxiliary primitive family, used only for unchanged fields. -/
def auxiliary : PageFamily.Parameters (d+3) where
  activity := P.activity
  a := 1
  m := P.m
  s := P.quiet
  rate := P.rate
  β := P.β
  awareness := 0
  attention := P.attention
  action := P.omega
  pause := P.pause
  outputs := fun i ↦ decide (i.val<d)
  saturated := false
  κ := 0
  a_pos := by norm_num
  m_pos := P.m_pos
  s_pos := P.quiet_pos
  rate_pos := P.rate_pos
  β_pos := P.β_pos
  β_lt_one := P.β_lt_one
  awareness_nonneg := le_rfl
  attention_nonneg := P.attention_pos.le
  action_nonneg := P.omega_pos.le
  pause_pos := P.pause_pos
  κ_nonnegative := fun _ _ _ ↦ le_rfl

/-- SH4 S12, with exactly two primary ports and both value elements live.
All arrays start separately at zero in the experiment constructor. -/
def mind : EquationInstance (d+3) 2 Unit Unit (Coord d) :=
  { PageFamily.mind P.auxiliary with
    η := fun _ ↦ P.η
    τ := fun _ ↦ P.τ
    primary := primarySet d
    drive := drive P.ε P.Ls
    residue := fun _ ↦ 0
    delivery := P.deliveryMap
    gain := fun _ ↦ P.m
    reads := {
      attention := ⟨fun z ↦ z.val.1,continuous_fst.comp continuous_subtype_val⟩
      output := ⟨fun z ↦ P.outputMap z.val,P.outputMap.continuous.comp continuous_subtype_val⟩
      outputs := fun i ↦ decide (i.val<d)
      awarenessBar := 0
      attentionBar := P.attention
      actionBar := P.omega }
    amplitude := P.loading }

theorem noise_nonzero (z : InstanceArguments (d + 3) 2 Unit Unit) :
    (∀ i, 0 < (mind P).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j, 0 < (mind P).amplitude z (.inl (i,j)) (.inl (i,j))) ∧
    (∀ i b, 0 < (mind P).amplitude z (.inr (.inr (.inl (i,b,()))))
      (.inr (.inr (.inl (i,b,()))))) := by
  refine ⟨fun i ↦ ?_,fun _ _ ↦ ?_,fun _ _ ↦ ?_⟩
  · simpa only [mind,loading,ite_true] using
      P.quiet_pos.trans_le (activityNoise_bounds (R := P.R) (u := z.2.1 i)
        (P.quiet_lt_on i).le).1
  · simpa only [mind,loading,ite_true] using P.sW_pos
  · simpa only [mind,loading,ite_true] using P.sv_pos

def noiseCeiling : ℝ := P.sW+P.sv+‖P.on‖

theorem noiseCeiling_pos : 0 < P.noiseCeiling := by
  dsimp only [noiseCeiling]
  linarith [P.sW_pos,P.sv_pos,norm_nonneg P.on]

theorem loading_bound (z : InstanceArguments (d + 3) 2 Unit Unit) (c j : Coord d) :
    |P.loading z c j| ≤ P.noiseCeiling := by
  have hon (i : Port d) : P.on i ≤ ‖P.on‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm P.on i)
  rcases c with c|(i|(c|c))
  · dsimp only [loading]
    split_ifs
    · rw [abs_of_pos P.sW_pos]
      dsimp only [noiseCeiling]
      linarith [P.sv_pos,norm_nonneg P.on]
    · simpa only [abs_zero] using P.noiseCeiling_pos.le
  · dsimp only [loading]
    split_ifs
    · have hh := activityNoise_bounds (R := P.R) (u := z.2.1 i) (P.quiet_lt_on i).le
      rw [abs_of_nonneg (P.quiet_pos.le.trans hh.1)]
      dsimp only [noiseCeiling]
      linarith [hon i,P.sW_pos,P.sv_pos]
    · simpa only [abs_zero] using P.noiseCeiling_pos.le
  · dsimp only [loading]
    split_ifs
    · rw [abs_of_pos P.sv_pos]
      dsimp only [noiseCeiling]
      linarith [P.sW_pos,norm_nonneg P.on]
    · simpa only [abs_zero] using P.noiseCeiling_pos.le
  · simpa only [loading,abs_zero] using P.noiseCeiling_pos.le

theorem loading_norm_bound (z : InstanceArguments (d + 3) 2 Unit Unit) :
    ‖P.loading z‖ ≤ P.noiseCeiling := by
  apply (pi_norm_le_iff_of_nonneg P.noiseCeiling_pos.le).mpr
  intro c
  apply (pi_norm_le_iff_of_nonneg P.noiseCeiling_pos.le).mpr
  intro j
  exact P.loading_bound z c j

theorem loading_locallyLipschitz : LocallyLipschitz P.loading := by
  apply localLipschitz_pi
  intro c
  apply localLipschitz_pi
  intro j
  rcases c with c|(i|(c|c))
  · exact LocallyLipschitz.const _
  · dsimp only [loading]
    split_ifs
    · exact (activityNoise_locallyLipschitz P.R P.quiet (P.on i)).comp
        ((LipschitzWith.eval i).comp
          (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)).locallyLipschitz
    · exact LocallyLipschitz.const _
  · exact LocallyLipschitz.const _
  · exact LocallyLipschitz.const _

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
