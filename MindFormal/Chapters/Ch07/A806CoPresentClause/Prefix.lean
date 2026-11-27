import MindFormal.Chapters.Ch07.A804CoPresentRepair.Transfer

set_option linter.style.header false

/-! (C6)'s corridor on a formation prefix [0,c] of a longer run, with the box test
at the formation length c: 2b exp(2Lc) < δ keeps the empty-record response within
δ of the comparison through c; nothing is assumed after c. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory CoholdingCertificate AccessibleOutcome
open scoped NNReal BigOperators

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem formation_quiet_prefix (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ)) (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val)
    {L δ b : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hb : 0 ≤ b) (c : HorizonTime H)
    (hlocal : ∀ t : HorizonTime H, t ≤ c → ∀ z : PhysicalState N n T Λ, ‖z.val - y t‖ ≤ δ →
      ‖assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0 z.val -
        assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0 (y t)‖ ≤
          L * ‖z.val - y t‖)
    (hdriver : ∀ t, t ≤ c → ‖D.driver t - referenceInnovation D y hy t‖ ≤ b)
    (hclose : 2 * b * Real.exp (2 * L * c) < δ) :
    ∀ t, t ≤ c → ‖D.response (emptyClocks N) t - y t‖ < δ := by
  let z := emptyClocks N
  let x := D.response z
  let f := quietForcing D x
  let g := quietForcing D y
  obtain ⟨hx₀, hxphys, hf₀, hx₁⟩ := physical_response_spec D z
  have hf : IntervalIntegrable f volume 0 (H : ℝ) := by
    change IntervalIntegrable (fun t ↦ assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) t) 0
      ((D.response z).IccExtend H.coe_nonneg t)) volume 0 (H : ℝ)
    simpa only [z, emptyClocks, empty_pulse] using hf₀
  have hx : reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = x := by
    change reflectedForcing H.coe_nonneg mindFloor
      (fun t ↦ assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0
        ((D.response z).IccExtend H.coe_nonneg t)) hf D.start.val D.driver = D.response z
    simpa only [z, emptyClocks, empty_pulse] using hx₁
  have hfg (T' : HorizonTime H) (hT' : T' ≤ c) (hin : ∀ s, s ≤ T' → ‖x s - y s‖ ≤ δ)
      (s : HorizonTime H) (hs : s ≤ T') : ‖f s - g s‖ ≤ L * ‖x s - y s‖ + 0 := by
    dsimp only [f, g, quietForcing]
    rw [show x.IccExtend H.coe_nonneg s = x s from Set.IccExtend_val H.coe_nonneg x s,
      show y.IccExtend H.coe_nonneg s = y s from Set.IccExtend_val H.coe_nonneg y s, add_zero]
    exact hlocal s (hs.trans hT') ⟨x s, hxphys s⟩ (hin s hs)
  have hpre (T' : HorizonTime H) (hT' : T' ≤ c) (hin : ∀ s, s ≤ T' → ‖x s - y s‖ ≤ δ) :
      ∀ t, t ≤ T' → ‖x t - y t‖ ≤ 2 * (0 + b + 0) * Real.exp (2 * L * (t : ℝ)) :=
    reflectedForcing_corridor_prefix H.coe_nonneg mindFloor f g hf
      (quietForcing_integrable D y hy) D.start.val D.start.val D.driver
      (referenceInnovation D y hy) x y hx (reference_equation D y hy) le_rfl hb hL le_rfl
      (by simp) T' (fun s hs ↦ hdriver s (hs.trans hT')) (fun _ ↦ 0) intervalIntegrable_const
      (by intro _; simp) (hfg T' hT' hin)
  have hexp (t : HorizonTime H) (ht : t ≤ c) :
      2 * (0 + b + 0) * Real.exp (2 * L * (t : ℝ)) < δ := by
    have : Real.exp (2 * L * (t : ℝ)) ≤ Real.exp (2 * L * c) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by linarith))
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 2 * (0 + b + 0))
    linarith
  -- the stopped path
  let stop : C(HorizonTime H, HorizonTime H) :=
    ⟨fun s ↦ ⟨min (s : ℝ) c, le_min s.property.1 c.property.1,
      (min_le_left _ _).trans s.property.2⟩, by fun_prop⟩
  let p : C(HorizonTime H, MindState (Fin N) n T Λ) := (x - y).comp stop
  have hstop0 : stop ⟨0, le_rfl, H.coe_nonneg⟩ = ⟨0, le_rfl, H.coe_nonneg⟩ :=
    Subtype.ext (by simp [stop, c.property.1])
  have hp0 : ‖p ⟨0, le_rfl, H.coe_nonneg⟩‖ < δ := by
    change ‖(x - y) (stop _)‖ < δ
    rw [hstop0]
    change ‖x _ - y _‖ < δ
    rw [hx₀, hy₀, sub_self, norm_zero]; exact hδ
  have hinside : ∀ s, s ≤ c → ‖x s - y s‖ < δ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hsc, hs⟩ := hcon
    have hps : δ ≤ ‖p s‖ := by
      change δ ≤ ‖(x - y) (stop s)‖
      have : stop s = s := Subtype.ext (by simp [stop, min_eq_left (show (s : ℝ) ≤ c from hsc)])
      rw [this]; exact hs
    obtain ⟨T₁, -, hT₁, hpreT⟩ := continuousPath_first_exit H.coe_nonneg p hp0 ⟨s, hps⟩
    let T₂ := stop T₁
    have hT₂c : T₂ ≤ c := by change min (T₁ : ℝ) c ≤ c; exact min_le_right _ _
    have hin : ∀ u, u ≤ T₂ → ‖x u - y u‖ ≤ δ := by
      intro u hu
      have hu1 : (u : ℝ) ≤ T₁ := hu.trans (min_le_left _ _)
      have hu2 : (u : ℝ) ≤ c := hu.trans (min_le_right _ _)
      have hsu : stop u = u := Subtype.ext (by simp [stop, min_eq_left hu2])
      have := hpreT u hu1
      change ‖(x - y) (stop u)‖ ≤ δ at this
      rwa [hsu] at this
    have hb2 := hpre T₂ hT₂c hin T₂ le_rfl
    have heq : ‖x T₂ - y T₂‖ = δ := by
      change ‖(x - y) (stop T₁)‖ = δ at hT₁; exact hT₁
    linarith [hexp T₂ hT₂c]
  intro t ht
  exact hinside t ht

end
end MindFormal.A798CoPresentRecruit
