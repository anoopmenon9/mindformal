import MindFormal.Example.A617Market.Prepared.Values

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming

def noiseRadius : ℝ := 1/1000000

structure SharpTube {ε K : ℝ} (R : RecordedPath ε K) : Prop where
  relation : ∀ t ∈ Icc 0 (10:ℝ),∀ i j,
    |mindRelation (R.state t) i j| ≤ relationError ε noiseRadius
  activity : ∀ t ∈ Icc 0 (10:ℝ),∀ i,
    |mindActivity (R.state t) i-referencePresence i| ≤ presenceError ε noiseRadius
  trace : ∀ t ∈ Icc 0 (10:ℝ),∀ i,
    |mindTrace (R.state t) i ()-referencePresence i| ≤ presenceError ε noiseRadius
  value : ∀ t ∈ Icc 0 (10:ℝ),∀ i d,
    |mindValue (R.state t) i d ()-mindValue (reference K t) i d ()| ≤ valueError ε noiseRadius

/-- Q0.4 on the actual complete physical path. The weighted first exit is
strictly closed with the PRINTED raw radius 10^-6 and every 0<epsilon<=10^-12.
Only the activities have a physical reflection; all stopping bounds below
are proof devices for the signed unbounded relation and value equations. -/
theorem RecordedPath.sharp_tube {ε K : ℝ} (R : RecordedPath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/1000000000000) (hK : 0 ≤ K) (hK1 : K ≤ 4/5)
    (noise : NoiseBound R noiseRadius) : SharpTube R := by
  have hεsmall : ε ≤ 1/100 := by linarith
  have hKsmall : K ≤ 1 := by linarith
  have hb : 0 ≤ noiseRadius := by norm_num [noiseRadius]
  have he : presenceError ε noiseRadius ≤ 1/1000 := by
    dsimp only [presenceError,noiseRadius]
    linarith
  have hw : 100*relationError ε noiseRadius < 1 := by
    dsimp only [relationError,noiseRadius]
    linarith
  have hex : 2*presenceError ε noiseRadius < 1 := by
    dsimp only [presenceError,noiseRadius]
    linarith
  have hev : valueError ε noiseRadius < 1 := by
    dsimp only [valueError,presenceError,noiseRadius]
    linarith
  let x : C(HorizonTime (10:ℝ),MindState Content 2 Unit Unit) :=
    ⟨fun t ↦ R.state t,R.state_continuous.comp continuous_subtype_val⟩
  let y : C(HorizonTime (10:ℝ),MindState Content 2 Unit Unit) :=
    ⟨fun t ↦ reference K t,(reference_continuous K).comp continuous_subtype_val⟩
  have makeBox (T : HorizonTime (10:ℝ))
      (hpre : ∀ t : HorizonTime (10:ℝ),t ≤ T →
        ‖scaledState (R.state t)-scaledState (reference K t)‖ ≤ 1) : StopBounds R T := by
    have hh (t : ℝ) (ht : t ∈ Icc 0 (T:ℝ)) :=
      scaled_box (R.state t) (reference K t)
        (hpre ⟨t,ht.1,ht.2.trans T.property.2⟩ ht.2)
        (reference_relations K t) (fun i ↦ (reference_presence K t i).1)
        (fun i ↦ (reference_presence K t i).2)
        (reference_values_bound hK hK1 ht.1)
        (R.state_physical ⟨ht.1,by linarith [ht.2,T.property.2]⟩)
    exact ⟨fun t ht ↦ (hh t ht).1,fun t ht ↦ (hh t ht).2.1,
      fun t ht ↦ (hh t ht).2.2.1,fun t ht ↦ (hh t ht).2.2.2⟩
  have hclose := close_first_exit (δ:=1) (by norm_num : (0:ℝ) ≤ 10)
    (scaledPath x) (scaledPath y) (by
      change ‖scaledState (R.state 0)-scaledState (reference K 0)‖ < 1
      rw [R.state_zero,reference_zero,sub_self,norm_zero]
      norm_num) (by
      intro T hpre
      have box := makeBox T hpre
      change ‖scaledState (R.state T)-scaledState (reference K T)‖ < 1
      apply scaled_error (w:=relationError ε noiseRadius)
        (ex:=presenceError ε noiseRadius) (ev:=valueError ε noiseRadius)
      · intro i j
        rw [reference_relations,sub_zero]
        exact R.relation_estimate hε hεsmall hK hKsmall T.property box noise
          ⟨T.property.1,le_rfl⟩ i j
      · intro i
        rw [(reference_presence K T i).1]
        exact R.activity_estimate hε hεsmall hb hK hKsmall T.property box noise
          ⟨T.property.1,le_rfl⟩ i
      · intro i
        rw [(reference_presence K T i).2]
        exact R.trace_estimate hε hεsmall hb hK hKsmall T.property box noise
          ⟨T.property.1,le_rfl⟩ i
      · exact R.value_estimate hε hεsmall hb hK hKsmall T.property box noise he
          ⟨T.property.1,le_rfl⟩
      · exact hw
      · exact hex
      · exact hev)
  have box : StopBounds R 10 := makeBox ⟨10,by norm_num⟩ (fun t _ ↦ (hclose t).le)
  exact ⟨fun t ht ↦ R.relation_estimate hε hεsmall hK hKsmall (by norm_num) box noise ht,
    fun t ht ↦ R.activity_estimate hε hεsmall hb hK hKsmall (by norm_num) box noise ht,
    fun t ht ↦ R.trace_estimate hε hεsmall hb hK hKsmall (by norm_num) box noise ht,
    fun t ht ↦ R.value_estimate hε hεsmall hb hK hKsmall (by norm_num) box noise he ht⟩

end
end MindFormal.A617Market.Prepared
