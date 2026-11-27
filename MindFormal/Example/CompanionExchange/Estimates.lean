import MindFormal.Example.CompanionExchange.Path

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ReceiptTiming A617Market.Prepared CountableContinuationRepair
attribute [local instance] Classical.decEq Classical.propDecidable

def relationError (ε b : ℝ) := 30*ε+b
def presenceRadius (ε b : ℝ) := 630*ε+22*b
def valueRadius (ε b : ℝ) := 340*presenceRadius ε b+2*b

structure StopBounds {ε K : ℝ} (R : ExchangePath ε K) (T : ℝ) : Prop where
  relation : ∀ t ∈ Icc 0 T,∀ i j,|mindRelation (R.state t) i j| ≤ 1/100
  activity : ∀ t ∈ Icc 0 T,∀ i,0 ≤ mindActivity (R.state t) i ∧ mindActivity (R.state t) i ≤ 1
  trace : ∀ t ∈ Icc 0 T,∀ i,0 ≤ mindTrace (R.state t) i () ∧ mindTrace (R.state t) i () ≤ 1
  value : ∀ t ∈ Icc 0 T,∀ i d,|mindValue (R.state t) i d ()| ≤ 3

def NoiseBound {ε K : ℝ} (R : ExchangePath ε K) (b : ℝ) :=
  ∀ t ∈ Icc 0 (10:ℝ),∀ c,|R.noise t c| ≤ b

theorem ExchangePath.relation_estimate {ε K b T : ℝ} (R : ExchangePath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/100)
    (_hK : 0 ≤ K) (_hK1 : K ≤ 1) (hT : T ∈ Icc 0 (10:ℝ))
    (box : StopBounds R T) (noise : NoiseBound R b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i j : Content) :
    |mindRelation (R.state t) i j| ≤ relationError ε b := by
  have ht10 : t ∈ Icc 0 (10:ℝ) := ⟨ht.1,ht.2.trans hT.2⟩
  have eqn := R.coordinate_equation (.inl (i,j)) rfl ⟨ht.1,by linarith [ht10.2]⟩
  have hforce (s : ℝ) (hs : s ∈ Icc 0 t) : |R.drift s (.inl (i,j))| ≤ 3*ε := by
    have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    rw [R.drift_factored hε ⟨hs.1,by linarith [hsT.2,hT.2]⟩]
    exact complete_relation_bound hε hε1 _ _ _ _
      (R.input_bounds hε.le (by linarith) s).1 (R.pulse_bounds s)
      (box.activity s hsT) (box.trace s hsT) (box.relation s hsT) i j
  have hi := R.coordinate_integrable (.inl (i,j)) ⟨ht.1,by linarith [ht10.2]⟩
  have hint : |∫ s in (0:ℝ)..t,R.drift s (.inl (i,j))| ≤ t*(3*ε) := by
    calc
      _ ≤ ∫ s in (0:ℝ)..t,|R.drift s (.inl (i,j))| :=
        intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _s in (0:ℝ)..t,3*ε :=
        intervalIntegral.integral_mono_on ht.1 hi.norm intervalIntegrable_const hforce
      _ = _ := by simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hz : entering.val (.inl (i,j))=0 := rfl
  change |R.state t (.inl (i,j))| ≤ _
  rw [eqn,hz,zero_add]
  have hh := (abs_add_le _ _).trans (add_le_add hint (noise t ht10 (.inl (i,j))))
  dsimp only [relationError]
  nlinarith [ht10.2]

theorem ExchangePath.target_estimate {ε K b T : ℝ} (R : ExchangePath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/100)
    (hK : 0 ≤ K) (hK1 : K ≤ 1) (hT : T ∈ Icc 0 (10:ℝ))
    (box : StopBounds R T) (noise : NoiseBound R b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Content) :
    |R.sharp.target i t-referencePresence i| ≤ 512*ε+16*b := by
  rw [R.target_factored hε ⟨ht.1,ht.2.trans hT.2⟩]
  have hu := R.input_bounds hε.le (by linarith) t
  have hh := complete_target_bound hε.le _ _ _ _ hu.1 hu.2 (R.pulse_bounds t)
    (box.activity t ht) (box.trace t ht)
    (fun i j ↦ R.relation_estimate hε hε1 hK hK1 hT box noise ht i j) i
  dsimp only [relationError] at hh
  linarith

theorem ExchangePath.activity_estimate {ε K b T : ℝ} (R : ExchangePath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/100) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hK1 : K ≤ 1) (hT : T ∈ Icc 0 (10:ℝ))
    (box : StopBounds R T) (noise : NoiseBound R b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Content) :
    |mindActivity (R.state t) i-referencePresence i| ≤ presenceRadius ε b := by
  have ht10 : t ∈ Icc 0 (10 : ℝ) := ⟨ht.1, ht.2.trans hT.2⟩
  have hν : R.sharp.data.activity.ν = 1 := by
    rw [R.data]
    norm_num [ReceiptTiming.mind, EquationInstance.drift, RationalMind.toInstance,
      ReceiptTiming.data]
  have hx0 : mindActivity (R.sharp.state 0) i = referencePresence i := by
    rw [R.initial]
    rfl
  have hc := expConv_constant_error (ν := 1) (by norm_num) ht.1
    (show 0 ≤ 512*ε+16*b by positivity) (R.sharp.target i)
    (R.sharp.target_integrable i ht.1)
    (fun s hs ↦ R.target_estimate hε hε1 hK hK1 hT box noise
      ⟨hs.1, hs.2.trans ht.2⟩ i)
  have hn := R.sharp.activity_near_targetConv i (t1 := t)
    (fun s hs ↦ by
      rw [← R.noise_id s ⟨hs.1, by linarith [hs.2, ht10.2]⟩]
      exact noise s ⟨hs.1, hs.2.trans ht10.2⟩ _) t ⟨ht.1, le_rfl⟩
  unfold SharpPath.targetConv at hn
  rw [hν, hx0] at hn
  have hh := (abs_sub_le (mindActivity (R.state t) i)
    (expConv 1 (referencePresence i) (R.sharp.target i) t) (referencePresence i)).trans
      (add_le_add hn hc)
  exact hh.trans (by dsimp only [presenceRadius]; nlinarith)

theorem ExchangePath.trace_estimate {ε K b T : ℝ} (R : ExchangePath ε K)
    (hε : 0 < ε) (hε1 : ε ≤ 1/100) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hK1 : K ≤ 1) (hT : T ∈ Icc 0 (10:ℝ))
    (box : StopBounds R T) (noise : NoiseBound R b)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Content) :
    |mindTrace (R.state t) i ()-referencePresence i| ≤ presenceRadius ε b := by
  have hr : R.sharp.data.rate () = 1 := by
    rw [R.data]
    norm_num [ReceiptTiming.mind, EquationInstance.drift, RationalMind.toInstance,
      ReceiptTiming.data]
  have hz : mindTrace (R.sharp.state 0) i () = referencePresence i := by
    rw [R.initial]
    rfl
  change |mindTrace (R.sharp.state t) i () - referencePresence i| ≤ _
  rw [A695LearningValue.Direct.sharp_trace_expConv R.sharp i () ht.1, hr, hz]
  exact expConv_constant_error (by norm_num) ht.1 (by
    dsimp only [presenceRadius]; positivity) _
    (((continuous_apply _).comp R.state_continuous).intervalIntegrable _ _)
    (fun s hs ↦ R.activity_estimate hε hε1 hb hK hK1 hT box noise
      ⟨hs.1, hs.2.trans ht.2⟩ i)

end
end MindFormal.CompanionExchange
