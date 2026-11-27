import MindFormal.Run.A641Awareness.PositivePrefix
import MindFormal.Tools.DampedHistory
import Mathlib.Topology.Order.LeftRightNhds

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A strict complete-target order on a derived initial prefix gives a
strict actual activity order when the original additive innovations match.
The native minimal floor is retained and proved inactive on a smaller
prefix by the positive entering activities. -/
theorem native_activity_strict_of_targets
    (R S : PhysicalGlobalData N n T Λ) (i : Fin N) (ν : ℝ) (hν : 0 < ν)
    (TR TS : ℝ → ℝ) (hTR : Continuous TR) (hTS : Continuous TS)
    (H : ℝ) (hH : 0 < H)
    (driftR : ∀ s ∈ Ioo 0 H,
      assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inr (.inl i))=
        ν*(TR s-mindActivity (R.state s) i))
    (driftS : ∀ s ∈ Ioo 0 H,
      assembledDrift S.data (S.input s) (S.pulse s) (S.state s) (.inr (.inl i))=
        ν*(TS s-mindActivity (S.state s) i))
    (entering : mindActivity (R.state 0) i=mindActivity (S.state 0) i)
    (positiveR : 0 < mindActivity (R.state 0) i)
    (positiveS : 0 < mindActivity (S.state 0) i)
    (driver : ∀ t,R.driver t (.inr (.inl i))=S.driver t (.inr (.inl i)))
    (ordered : ∀ s ∈ Ioo 0 H,TS s < TR s) :
    ∃ δ : ℝ,0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      mindActivity (S.state t) i < mindActivity (R.state t) i := by
  obtain ⟨a,ha,hpa⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    (native_push_flat_near_zero R i positiveR)
  obtain ⟨b,hb,hpb⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    (native_push_flat_near_zero S i positiveS)
  let δ := min H (min a b)
  have hδ : 0 < δ := lt_min hH (lt_min ha hb)
  refine ⟨δ,hδ,fun t ht ↦ ?_⟩
  have htH : t < H := ht.2.trans_le (min_le_left _ _)
  have hta : t < a := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htb : t < b := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcR : Continuous (fun s ↦ mindActivity (R.state s) i) :=
    (continuous_apply (.inr (.inl i) : CoordinateIndex (Fin N) n T Λ)).comp R.state.continuous
  have hcS : Continuous (fun s ↦ mindActivity (S.state s) i) :=
    (continuous_apply (.inr (.inl i) : CoordinateIndex (Fin N) n T Λ)).comp S.state.continuous
  have eqn (D : PhysicalGlobalData N n T Λ) (TD : ℝ → ℝ)
      (hd : ∀ s ∈ Ioo 0 H,
        assembledDrift D.data (D.input s) (D.pulse s) (D.state s) (.inr (.inl i))=
          ν*(TD s-mindActivity (D.state s) i))
      (hp : ∀ s ∈ Icc 0 t,D.realPush s i=0) (s : ℝ) (hs : s ∈ Icc 0 t) :
      mindActivity (D.state s) i=mindActivity (D.state 0) i+
        (∫ w in (0:ℝ)..s,ν*(TD w-mindActivity (D.state w) i))+
          D.driver s.toNNReal (.inr (.inl i)) := by
    have hh := physicalGlobal_coordinate_equation D s hs.1 (.inr (.inl i))
    have hi : (∫ w in (0:ℝ)..s,
        assembledDrift D.data (D.input w) (D.pulse w) (D.state w) (.inr (.inl i)))=
        ∫ w in (0:ℝ)..s,ν*(TD w-mindActivity (D.state w) i) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs.1
      intro w hw
      exact hd w ⟨hw.1,(hw.2.trans_le hs.2).trans htH⟩
    rw [hi] at hh
    change mindActivity (D.state s) i=_ at hh
    simpa only [mindActivity,hp s hs,add_zero] using hh
  let x (s : ℝ) := mindActivity (R.state s) i-mindActivity (S.state s) i
  let U (s : ℝ) := TR s-TS s
  have hx0 : x 0=0 := sub_eq_zero.mpr entering
  have hu : Continuous U := hTR.sub hTS
  have hxeq (s : ℝ) (hs : s ∈ Icc 0 t) :
      x s=x 0+(∫ w in (0:ℝ)..s,ν*(U w-x w))+(0:ℝ) := by
    have hR := eqn R TR driftR (fun w hw ↦ hpa ⟨hw.1,hw.2.trans_lt hta⟩) s hs
    have hS := eqn S TS driftS (fun w hw ↦ hpb ⟨hw.1,hw.2.trans_lt htb⟩) s hs
    rw [driver] at hR
    have hi := intervalIntegral.integral_sub (μ:=volume)
      ((hTR.sub hcR).const_mul ν |>.intervalIntegrable 0 s)
      ((hTS.sub hcS).const_mul ν |>.intervalIntegrable 0 s)
    change (∫ w in (0:ℝ)..s,ν*(TR w-mindActivity (R.state w) i)-
      ν*(TS w-mindActivity (S.state w) i))=
      (∫ w in (0:ℝ)..s,ν*(TR w-mindActivity (R.state w) i))-
      (∫ w in (0:ℝ)..s,ν*(TS w-mindActivity (S.state w) i)) at hi
    have he : (fun w ↦ ν*(TR w-mindActivity (R.state w) i)-
        ν*(TS w-mindActivity (S.state w) i))=(fun w ↦ ν*(U w-x w)) := by
      funext w
      dsimp [U,x]
      ring
    rw [he] at hi
    dsimp [x]
    linarith only [hR,hS,hi]
  have hx := damped_history_from_origin hν ht.1.le x (fun _ ↦ 0) U
    (hcR.sub hcS).continuousOn continuousOn_const rfl (hu.intervalIntegrable _ _) hxeq
  have hip : 0 < ∫ w in (0:ℝ)..t,Real.exp (ν*w)*U w := by
    apply intervalIntegral.integral_pos ht.1
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu).continuousOn
    · intro w hw
      exact (mul_pos (Real.exp_pos _) (sub_pos.mpr (ordered w ⟨hw.1,hw.2.trans_lt htH⟩))).le
    · exact ⟨t,⟨ht.1.le,le_rfl⟩,
        mul_pos (Real.exp_pos _) (sub_pos.mpr (ordered t ⟨ht.1,htH⟩))⟩
  have hxp : 0 < x t := by
    rw [hx]
    simpa only [hx0,expConv,sub_zero,zero_add,add_zero] using
      mul_pos (Real.exp_pos (-ν*t)) (mul_pos hν hip)
  exact sub_pos.mp hxp

end
end MindFormal.A641Awareness
