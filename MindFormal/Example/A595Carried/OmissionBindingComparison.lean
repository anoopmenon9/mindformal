import MindFormal.Example.A595Carried.OmissionBinding

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A finite quantitative parameter estimate for the complete acquired
reference. Its input, both absent native races and all coordinate bounds
are derived independently for each binding share. -/
theorem binding_reference_bound {N : ℕ} (P : Parameters) (D : Display N)
    (H : ℝ≥0) (hH : 0 < H) (hsmall : (N + 1) * (4 * P.m * H) ≤ 1)
    (β : ℝ) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∀ t ∈ Icc (0 : ℝ) H,
      ‖(reference (P.withBinding β hβ) D).state t-(reference P D).state t‖ ≤
        (2*(P.m*(N+3)*H)*Real.exp
          (2*(fullBoxLipschitz (reference P D).data (reference P D).regular 1 1 : ℝ)*H))*|β-P.β| := by
  let Q := P.withBinding β hβ
  let G := reference Q D
  let R := reference P D
  let L : ℝ := fullBoxLipschitz R.data R.regular 1 1
  let Δ : ℝ := P.m*(N+3)*|β-P.β|
  have hm := P.m_pos
  have hN : (0 : ℝ)≤N := Nat.cast_nonneg _
  have hHr : (0 : ℝ)<H := hH
  have hK : 4*P.m*H ≤ 1 := by nlinarith
  have hg := reference_relation_cap Q D H hH hsmall
  have hr := reference_relation_cap P D H hH hsmall
  have hbox (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : ‖G.state t‖ ≤ 1 ∧ ‖R.state t‖ ≤ 1 :=
    ⟨reference_norm Q D ht.1 (fun i j ↦ (hg t ht i j).le.trans hK),
      reference_norm P D ht.1 (fun i j ↦ (hr t ht i j).le.trans hK)⟩
  have hfield (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      ‖assembledDrift G.data (G.input t) (G.pulse t) (G.state t)-
        assembledDrift R.data (R.input t) (R.pulse t) (R.state t)‖ ≤
          L*‖G.state t-R.state t‖+Δ := by
    have hu : 0 ≤ D.input t := fun i ↦ (D.bounds t i).1
    have hu1 : ‖D.input t‖ ≤ 1 := D.program.bounded (t,emptyHistory _)
    have hq0 : ∀ i : Fin N,(0 : Fin N → ℝ) i ∈ ({0,1} : Set ℝ) := by simp
    have hxG (i : Fin N) : mindActivity (G.state t) i ∈ Icc (0 : ℝ) 1 :=
      ⟨((reference_caps Q D t ht.1).1 i).1,
        ((reference_caps Q D t ht.1).1 i).2.trans (by nlinarith [sq_nonneg Q.m])⟩
    have hβd := binding_field_bound P β hβ (G.state t) (D.input t)
      (D.bounds t) hxG (reference_caps Q D t ht.1).2
      (fun i j ↦ (hg t ht i j).le.trans hK)
    have hstate := physicalDrift_box_difference R.data R.regular
      (by norm_num : (0 : ℝ)≤1) (by norm_num : (0 : ℝ)≤1)
      (D.input t) 0 (D.input t) 0 (G.state t) (R.state t)
      hu1 (by norm_num) (hbox t ht).1 hu1 (by norm_num) (hbox t ht).2
      hu hu hq0 hq0 (G.realPath t).property.2 (R.realPath t).property.2
    simp only [sub_self,norm_zero,zero_add,add_zero] at hstate
    rw [reference_input Q D ht.1,reference_input P D ht.1,
      reference_pulse Q D t ht.1,reference_pulse P D t ht.1]
    have htri := dist_triangle
      (assembledDrift G.data (D.input t) 0 (G.state t))
      (assembledDrift R.data (D.input t) 0 (G.state t))
      (assembledDrift R.data (D.input t) 0 (R.state t))
    simp only [dist_eq_norm] at htri
    have hh := htri.trans (add_le_add hβd hstate)
    simpa only [L,Δ,add_comm] using hh
  have hh := global_forcing_comparison G R
    (by rw [reference_initial,reference_initial]) rfl H
    (L := L) (Δ := Δ) (b := 0)
    (fullBoxLipschitz R.data R.regular 1 1).coe_nonneg
    (by dsimp only [Δ]; positivity) le_rfl hfield
    (fun _ _ ↦ by change ‖(0 : State N)‖ ≤ 0; simp)
  intro t ht
  have htL := mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ 2*L by positivity)
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htL)
    (show 0 ≤ 2*(0+Δ*H) by dsimp only [Δ]; positivity)
  have hb := (hh t ht).trans he
  dsimp only [G,R,L,Δ] at hb
  convert hb using 1
  ring

end
end MindFormal.A595Carried.Omission
