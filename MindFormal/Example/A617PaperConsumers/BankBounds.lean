import MindFormal.Example.A617PaperConsumers.BankRun
import MindFormal.Example.PageRoleBounds
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set
open scoped BigOperators

abbrev g : ℝ := 4 / 10 ^ 22
abbrev ν : ℝ := 10 ^ 100
abbrev traceRate : ℝ := 10 ^ 30
abbrev β : ℝ := 1 / 2

def roleRawError (X K : ℝ) : ℝ := 32 * K * X + 3 * ε
def roleTargetError (X K : ℝ) : ℝ := 33 * roleRawError X K
def roleLoss (X : ℝ) : ℝ := (1 - β) * 32 * X ^ 2 + β * X
def roleActivityError (X K V b t : ℝ) : ℝ := V / ν + t * (roleTargetError X K + 4 * b)
def roleLinkError (U X K V bx bw t : ℝ) : ℝ :=
  2 * m * (((1 - β) * U + 2 * β * X) * roleActivityError X K V bx t +
    4 * (1 - β) * X * ε * t + roleLoss X * K * t) + bw
def roleDoseBound (U X t : ℝ) : ℝ := 2 * m * X * ((1 - β) * U + β * X) * t

theorem prediction_bound (z : MindState (Fin 32) 2 (Fin 2) Unit) {W X : ℝ}
    (hx : ∀ i, |mindActivity z i| ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (i : Fin 32) :
    |∑ j, mindRelation z i j * mindActivity z j| ≤ 32 * W * X := by
  have hw : 0 ≤ W := (abs_nonneg _).trans (hW i i)
  have hx0 : 0 ≤ X := (abs_nonneg _).trans (hx i)
  calc
    _ ≤ ∑ j, |mindRelation z i j * mindActivity z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 32, W * X := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul (hW i j) (hx j) (abs_nonneg _) hw
    _ = _ := by simp; ring

theorem input_perturbation (s : ℝ)
    (z : MindState (Fin 32) 2 (Fin 2) Unit) (u u₀ q : Fin 32 → ℝ) {W X : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) (hret : ∀ i, |u i - u₀ i| ≤ ε)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 32) :
    |assembledInputs (canonicalPresenceData (mind s).drift) u q z i - u₀ i| ≤ roleRawError X W := by
  have hp := prediction_bound z (fun j ↦ by rw [abs_of_nonneg (hz.1 j)]; exact hx j) hW i
  have hd := drive_bounds ε_pos.le (hu i) (hq i) (mindValue z i)
  have he : |drive ε (u i) (q i) (mindValue z i) - u i| ≤ 2 * ε :=
    abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
  let p := ∑ j, mindRelation z i j * mindActivity z j
  have hraw : |drive ε (u i) (q i) (mindValue z i) + p - u₀ i| ≤ roleRawError X W := by
    rw [show drive ε (u i) (q i) (mindValue z i) + p - u₀ i =
      (drive ε (u i) (q i) (mindValue z i) - u i) + p + (u i - u₀ i) by ring]
    exact ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add he hp)) (hret i))).trans_eq
        (by dsimp [roleRawError]; ring)
  have hh := abs_max_sub_max_le_abs (drive ε (u i) (q i) (mindValue z i) + p) (u₀ i) 0
  rw [max_eq_left (show (0 : ℝ) ≤ u₀ i from hu₀ i)] at hh
  simpa [assembledInputs, canonicalPresenceData, mind, base, RationalMind.toInstance,
    EquationInstance.drift, positivePartTransform, oneContentDriftData, rawInput, p]
    using hh.trans hraw

theorem role_target_bound (s : ℝ) (z : MindState (Fin 32) 2 (Fin 2) Unit)
    (u u₀ q : Fin 32 → ℝ) {W X : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀)
    (hret : ∀ i, |u i - u₀ i| ≤ ε) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 32) :
    |normalizedTarget 1 g (assembledInputs (canonicalPresenceData (mind s).drift) u q z) i -
      normalizedTarget 1 g u₀ i| ≤ roleTargetError X W := by
  let J := assembledInputs (canonicalPresenceData (mind s).drift) u q z
  have hp j := input_perturbation s z u u₀ q hz hx hW hu hu₀ hret hq j
  have hn : 0 ≤ roleRawError X W := (abs_nonneg _).trans (hp i)
  have hl := normalizedTarget_lipschitz (g := g) (by norm_num : (0 : ℝ) < 1) J u₀
    (fun j ↦ le_max_right _ _) hu₀ i
  have hs : (∑ j, |J j - u₀ j|) ≤ 32 * roleRawError X W := by
    simpa using
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hp j)
  apply hl.trans
  dsimp [roleTargetError]
  norm_num only [one_div, inv_one, one_mul]
  linarith

theorem role_budgets_nonneg {U X Kw V bx bw t : ℝ}
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hKw : 0 ≤ Kw) (hV : 0 ≤ V)
    (hbx : 0 ≤ bx) (hbw : 0 ≤ bw) (ht : 0 ≤ t) :
    0 ≤ roleTargetError X Kw ∧ 0 ≤ roleActivityError X Kw V bx t ∧
    0 ≤ roleLinkError U X Kw V bx bw t ∧ 0 ≤ roleDoseBound U X t := by
  dsimp [roleTargetError, roleRawError, roleActivityError, roleLinkError, roleLoss, roleDoseBound,
      β, ν]
  have := m_pos.le; have := ε_pos.le
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem role_budgets_mono {U X Kw V V' bx bw a t : ℝ}
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hKw : 0 ≤ Kw) (hbx : 0 ≤ bx)
    (hV : V ≤ V') (hat : a ≤ t) :
    roleActivityError X Kw V bx a ≤ roleActivityError X Kw V' bx t ∧
    roleLinkError U X Kw V bx bw a ≤ roleLinkError U X Kw V' bx bw t ∧
    roleDoseBound U X a ≤ roleDoseBound U X t := by
  have hm := m_pos.le; have he := ε_pos.le
  have hd : 0 ≤ roleTargetError X Kw := by dsimp [roleTargetError, roleRawError]; positivity
  have hl : 0 ≤ roleLoss X := by dsimp [roleLoss, β]; positivity
  have hx : roleActivityError X Kw V bx a ≤ roleActivityError X Kw V' bx t := by
    dsimp [roleActivityError, ν]; gcongr
  refine ⟨hx, ?_, ?_⟩
  · dsimp [roleLinkError, β]; gcongr
  · dsimp [roleDoseBound, β]; gcongr

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
