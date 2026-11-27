import MindFormal.Example.PageReductions.PreparationSymmetry
import MindFormal.Example.PageReductions.ScalarContrast
set_option linter.style.header false

/-! The diagonal/off-diagonal step in TR3 R3. Permutation symmetry alone
does not identify these entries; subtracting the complete writer does. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory
variable {N : ℕ}

theorem relation_difference (P : Flat.Parameters N)
    (z : MindState (Fin N) 1 Unit Unit) (u q : Fin N → ℝ) (i j k : Fin N)
    (hr : mindTrace z j = mindTrace z k) :
    assembledDrift (canonicalPresenceData (Flat.mind P).drift) u q z (.inl (i,j))-
      assembledDrift (canonicalPresenceData (Flat.mind P).drift) u q z (.inl (i,k)) =
        (-P.gain*P.β*mindActivity z i)*(mindRelation z i j-mindRelation z i k) := by
  change (((1-P.β)*(Flat.mind P).drift.presence (mindTrace z j)*
      ((Flat.mind P).drift.drive (u i) (q i) (mindValue z i)-
        ∑ l, mindRelation z i l*mindActivity z l)+
      P.β*mindActivity z i*((Flat.mind P).drift.presence (mindTrace z j)-mindRelation z i
        j))*P.gain)-
    (((1-P.β)*(Flat.mind P).drift.presence (mindTrace z k)*
      ((Flat.mind P).drift.drive (u i) (q i) (mindValue z i)-
        ∑ l, mindRelation z i l*mindActivity z l)+
      P.β*mindActivity z i*((Flat.mind P).drift.presence (mindTrace z k)-mindRelation z i
        k))*P.gain) = _
  rw [hr]
  ring

/-- Equal-column traces and shared innovations force equality of all
mutual entries in a row, including its diagonal, from the plain start.
There is no independent-noise fixed-time freshness assertion. -/
theorem row_equal (P : Flat.Parameters N) (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift) {H : ℝ} (hH : 0 ≤ H)
    (i j k : Fin N) (hstart : mindRelation (R.state 0) i j = mindRelation (R.state 0) i k)
    (hr : ∀ t ∈ Icc 0 H, mindTrace (R.state t) j = mindTrace (R.state t) k)
    (hw : ∀ t ∈ Icc 0 H, R.driver t.toNNReal (.inl (i, j)) = R.driver t.toNNReal (.inl (i, k))) :
    mindRelation (R.state H) i j = mindRelation (R.state H) i k := by
  let w := fun t ↦ mindRelation (R.state t) i j-mindRelation (R.state t) i k
  let a := fun t ↦ -P.gain*P.β*mindActivity (R.state t) i
  have hc : Continuous w := by unfold w mindRelation; fun_prop
  have ha : Continuous a := by unfold a mindActivity; fun_prop
  have he : ∀ t ∈ Icc 0 H, w t = w 0+∫ s in (0:ℝ)..t, a s*w s := by
    intro t ht
    have hj := physicalGlobal_coordinate_equation R t ht.1 (.inl (i,j))
    have hk := physicalGlobal_coordinate_equation R t ht.1 (.inl (i,k))
    have hi := intervalIntegral.integral_sub
      (physicalGlobal_drift_coordinate_integrable R (.inl (i,j)) le_rfl ht.1)
      (physicalGlobal_drift_coordinate_integrable R (.inl (i,k)) le_rfl ht.1)
    have hf : (∫ s in (0:ℝ)..t, a s*w s) =
        (∫ s in (0:ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inl (i,j)))-
        ∫ s in (0:ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inl (i,k))
          := by
      rw [← hi]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      dsimp only [Pi.sub_apply]
      rw [hd, relation_difference P _ _ _ i j k (hr s ⟨hs.1,hs.2.trans ht.2⟩)]
    rw [hf]
    simp only [add_zero] at hj hk
    rw [hw t ht] at hj
    dsimp only [w, mindRelation]
    linarith
  have hh := contrast_integral_solution hH hc ha he
  have hz : w 0 = 0 := sub_eq_zero.mpr hstart
  rw [hz, zero_mul] at hh
  exact sub_eq_zero.mp hh

end
end MindFormal.PageReductions.Preparation
