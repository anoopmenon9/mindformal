import MindFormal.Chapters.Ch11.RoleScores
set_option linter.style.header false

/-! PG1.12: a ready blank dissipates the original activity and releases its clock. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Finite scalar feedback with a common linear upper bound dissipates at
rate ν(1-k). The centered original drivers supply the printed 4b allowance. -/
theorem scalar_feedback_blank {I : Type*} [Finite I] (H : ℝ) (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : I → C(HorizonTime H, ℝ)) (q : ℝ → I → ℝ)
    {X k c b : ℝ} (hX : 0 ≤ X) (hk : 0 ≤ k) (hk1 : k < 1)
    (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hd : ∀ i, ScalarDynamics hH (x i) (w i)
      (fun t ↦ ν * (q t i - (x i).IccExtend hH t)))
    (hstart : ∀ i, x i ⟨0, le_rfl, hH⟩ ≤ X)
    (hnoise : ∀ i t, |w i t - w i ⟨0, le_rfl, hH⟩| ≤ b)
    (htarget : ∀ t : HorizonTime H, 0 < (t : ℝ) → ∀ Y : ℝ,
      (∀ i, x i t ≤ Y) → ∀ i, q t i ≤ k*Y+c) :
    ∀ t : HorizonTime H, ∀ i,
      x i t ≤ X*Real.exp (-(ν : ℝ)*(1-k)*t)+(c+4*b)/(1-k) := by
  intro t i
  apply le_of_forall_pos_le_add
  intro ε hε
  let A := (c+4*b)/(1-k)
  let δ := (1-k)*ε/2
  let C := A+ε-2*b-δ
  let ρ : ℝ≥0 := ⟨ν*(1-k), mul_nonneg ν.coe_nonneg (by linarith)⟩
  let Y := fun s : ℝ ↦ X*Real.exp (-(ν : ℝ)*(1-k)*s)+A+ε
  have hdpos : 0 < 1-k := by linarith
  have hA : A*(1-k) = c+4*b := by dsimp [A]; exact div_mul_cancel₀ _ hdpos.ne'
  have hA4 : 4*b ≤ A := by nlinarith [mul_nonneg hk hb]
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδle : δ ≤ ε/2 := by dsimp [δ]; nlinarith
  have hC : 0 ≤ C := by dsimp [C]; linarith
  let z := scalarReference (H := H) ρ C (X+C)
  have hz := scalarReference_dynamics hH ρ hC (add_nonneg hX hC)
  have hzval (r : HorizonTime H) : z r = Y r-2*b-δ := by
    change C+(X+C-C)*Real.exp (-((ν : ℝ)*(1-k))*r) =
      X*Real.exp (-(ν : ℝ)*(1-k)*r)+A+ε-2*b-δ
    rw [neg_mul]
    dsimp only [C]
    ring_nf
  have hy0 : Y 0 = X+A+ε := by simp [Y]
  let f := fun s : ℝ≥0 ↦ fun j : I ↦ (x j).IccExtend hH s-Y s
  have hcont : ∀ j, Continuous fun s ↦ f s j := by
    intro j
    dsimp [f, Y]
    fun_prop
  have hf0 : ∀ j, f 0 j ≤ (0 : ℝ) := by
    intro j
    dsimp only [f]
    rw [show (x j).IccExtend hH (0 : ℝ≥0) = x j ⟨0, le_rfl, hH⟩ from
      Set.IccExtend_val hH (x j) ⟨0, le_rfl, hH⟩]
    change x j ⟨0, le_rfl, hH⟩-Y 0 ≤ 0
    rw [hy0]
    linarith [hstart j]
  have hstrict : ∀ r : ℝ≥0, r ≤ ⟨H, hH⟩ →
      (∀ s : ℝ≥0, s ≤ r → ∀ j, f s j ≤ 0) →
      ∀ s : ℝ≥0, s ≤ r → ∀ j, f s j < 0 := by
    intro r hr hprefix s hs j
    let e : HorizonTime H := ⟨s, s.property, by exact_mod_cast hs.trans hr⟩
    have heval : (x j).IccExtend hH s = x j e :=
      Set.IccExtend_val hH (x j) e
    have hcomp := scalar_dissipative_comparison hH (x j) z (w j) 0 _ _
      (hd j) hz e hb (by
        rw [hzval]
        change x j ⟨0, le_rfl, hH⟩-(Y 0-2*b-δ) ≤ b
        rw [hy0]
        linarith [hstart j]) (by
        intro v _
        simpa only [ContinuousMap.zero_apply, sub_self, sub_zero] using hnoise j v) (by
        intro v hv hzx
        rw [show (x j).IccExtend hH v = x j v from
          Set.IccExtend_val hH (x j) v]
        change (ν : ℝ)*(q v j-x j v) ≤ (ρ : ℝ)*(C-z v)
        by_cases hv0 : (v : ℝ) = 0
        · have heq : v = ⟨0, le_rfl, hH⟩ := Subtype.ext hv0
          rw [heq, hzval] at hzx
          change Y 0-2*b-δ ≤ x j ⟨0, le_rfl, hH⟩ at hzx
          rw [hy0] at hzx
          linarith [hstart j]
        · have hq := htarget v (lt_of_le_of_ne v.property.1 (Ne.symm hv0)) (Y v) (by
            intro l
            have hp := hprefix ⟨v, v.property.1⟩ (by
              change (v : ℝ) ≤ r
              exact le_trans (show (v : ℝ) ≤ s from hv) (by exact_mod_cast hs)) l
            change (x l).IccExtend hH (v : ℝ)-Y (v : ℝ) ≤ 0 at hp
            have hev : (x l).IccExtend hH (v : ℝ) = x l v :=
              Set.IccExtend_val hH (x l) v
            linarith) j
          apply le_trans (mul_le_mul_of_nonneg_left
            (sub_le_sub hq hzx) ν.coe_nonneg)
          rw [hzval]
          change (ν : ℝ)*(k*Y v+c-(Y v-2*b-δ)) ≤
            (ν : ℝ)*(1-k)*(C-(Y v-2*b-δ))
          dsimp only [C, Y, δ]
          have hm : k*(X*Real.exp (-(ν : ℝ)*(1-k)*v)+A+ε)+c-
              (X*Real.exp (-(ν : ℝ)*(1-k)*v)+A+ε-2*b-(1-k)*ε/2) ≤
              (1-k)*(A+ε-2*b-(1-k)*ε/2-
                (X*Real.exp (-(ν : ℝ)*(1-k)*v)+A+ε-2*b-(1-k)*ε/2)) := by
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hm ν.coe_nonneg])
    rw [hzval] at hcomp
    change (x j).IccExtend hH (s : ℝ)-Y (s : ℝ) < 0
    change x j e-(Y s-2*b-δ) ≤ 2*b at hcomp
    linarith
  have hh := continuous_prefix_barrier f (fun _ ↦ 0) hcont hf0 hstrict
    ⟨t, t.property.1⟩ (by exact t.property.2) i
  change (x i).IccExtend hH (t : ℝ)-Y (t : ℝ) < 0 at hh
  have hev : (x i).IccExtend hH (t : ℝ) = x i t := Set.IccExtend_val hH (x i) t
  change x i t ≤ Y t
  linarith

/-- The feedback estimate on any selected finite set of original activity coordinates.
The target hypothesis is local algebra, discharged by the page blank formula. -/
theorem PhysicalGlobalData.activity_selected_feedback {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
    {J : Type*} [Finite J] (index : J → Fin N)
    {a t X k c b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hX : 0 ≤ X) (hk : 0 ≤ k) (hk1 : k < 1) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hstart : ∀ i, mindActivity (G.state a) (index i) ≤ X)
    (hnoise : ∀ r ∈ Icc a t, ∀ i,
      |G.driver r.toNNReal (.inr (.inl (index i))) -
        G.driver a.toNNReal (.inr (.inl (index i)))| ≤ b)
    (htarget : ∀ r ∈ Ioc a t, ∀ Y : ℝ, (∀ i, mindActivity (G.state r) (index i) ≤ Y) →
      ∀ i, G.target (index i) r ≤ k*Y+c) :
    ∀ i, mindActivity (G.state t) (index i) ≤
      X*Real.exp (-G.data.activity.ν*(1-k)*(t-a))+(c+4*b)/(1-k) := by
  let H : ℝ≥0 := ⟨t, ha.trans hat⟩
  let cut : HorizonTime (H : ℝ) := ⟨a, ha, hat⟩
  let ν : ℝ≥0 := ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩
  let x : J → C(HorizonTime (t-a), ℝ) := fun i ↦
    shiftPath cut (pathCoordinate ((G.toFinite H).response
    (G.toFinite H).coupledHistory) (.inr (.inl (index i))))
  let w : J → C(HorizonTime (t-a), ℝ) := fun i ↦
    shiftPath cut (pathCoordinate (G.toFinite H).driver (.inr (.inl (index i))))
  have hx (i) (r : HorizonTime (t-a)) : x i r = mindActivity (G.state (a+r)) (index i) :=
    G.shift_activity H cut (index i) r
  have hw (i) (r : HorizonTime (t-a)) :
      w i r = G.driver (a+r).toNNReal (.inr (.inl (index i))) := G.shift_driver H cut (index i) r
  have hd : ∀ i, ScalarDynamics (sub_nonneg.mpr hat) (x i) (w i)
      (fun r ↦ ν*(G.target (index i) (a+r)-(x i).IccExtend (sub_nonneg.mpr hat) r)) :=
    fun i ↦ G.activity_window_dynamics H cut (index i)
  have hh := scalar_feedback_blank (t-a) (sub_nonneg.mpr hat) ν x w
    (fun r i ↦ G.target (index i) (a+r)) hX hk hk1 hc hb hd (by
      intro i
      rw [hx]
      simpa only [add_zero] using hstart i) (by
      intro i r
      rw [hw, hw]
      change |G.driver (a+r).toNNReal (.inr (.inl (index i))) -
        G.driver (a+0).toNNReal (.inr (.inl (index i)))| ≤ b
      rw [add_zero]
      exact hnoise (a+r) ⟨by linarith [r.property.1], by linarith [r.property.2]⟩ i) (by
      intro r hr Y hy i
      exact htarget (a+r) ⟨by linarith, by linarith [r.property.2]⟩ Y
        (fun j ↦ by simpa only [hx] using hy j) i)
  intro i
  have he := hh ⟨t-a, sub_nonneg.mpr hat, le_rfl⟩ i
  rw [hx] at he
  change mindActivity (G.state (a+(t-a))) (index i) ≤
    X*Real.exp (-G.data.activity.ν*(1-k)*(t-a))+(c+4*b)/(1-k) at he
  simpa only [add_sub_cancel] using he

/-- The scalar feedback estimate on a window of the original physical run.
The target hypothesis is local algebra, discharged by the page blank formula. -/
theorem PhysicalGlobalData.activity_feedback_blank {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ)
    {a t X k c b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hX : 0 ≤ X) (hk : 0 ≤ k) (hk1 : k < 1) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ X)
    (hnoise : ∀ r ∈ Icc a t, ∀ i,
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ r ∈ Ioc a t, ∀ Y : ℝ, (∀ i, mindActivity (G.state r) i ≤ Y) →
      ∀ i, G.target i r ≤ k*Y+c) :
    ∀ i, mindActivity (G.state t) i ≤
      X*Real.exp (-G.data.activity.ν*(1-k)*(t-a))+(c+4*b)/(1-k) := by
  exact G.activity_selected_feedback id ha hat hX hk hk1 hc hb hstart hnoise htarget

namespace Page
open PageFamily
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

/-- PG1.12 on the original run. The initial and trace caps are derived
from the global activity innovation; the relation cap is discharged by PG1.7. -/
theorem role_blank_bound {a t X K bx b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hK : 0 ≤ K) (hbx : 0 ≤ bx) (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * bx ≤ X) (hk : N * K / P.activity.σ < 1)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hrestart : ∀ s ∈ Icc a t, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i)) - (G).driver a.toNNReal (.inr (.inl i))| ≤ b)
    (hcap : ∀ s ∈ Ioc a t, ∀ i j, |mindRelation ((G).state s) i j| ≤ K)
    (hinput : ∀ s ∈ Ioc a t, ∀ i, (G).input s i ≤ P.a) :
    ∀ i, mindActivity ((G).state t) i ≤ roleBlankBound P X K b (t-a) := by
  have hcaps := role_activity_trace_caps P B hB H W ω hbx hX hnoise
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have haP := P.a_pos.le
  have hσ := P.activity.σ_pos.le
  exact (G).activity_feedback_blank ha hat hX0 (by positivity) hk (by positivity) hb
    (fun i ↦ (hcaps a ⟨ha,hat⟩ i).1.2) hrestart (by
      intro s hs Y hy i
      exact role_blank_target_upper P ((G).state s) ((G).input s) ((G).pulse s) hK
        ((G).realPath s).property hy (fun j ↦ (hcaps s ⟨ha.trans hs.1.le,hs.2⟩ j).2.2)
        (hcap s hs) (fun j ↦ ⟨(G).input_nonneg s j,hinput s hs j⟩) ((G).pulse_mem s) i)

end Page

end
end MindFormal
