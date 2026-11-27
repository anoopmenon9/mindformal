import MindFormal.Example.RedundantPrice.Paths

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {ε : ℝ} (hε : 0 < ε) (expanded : Bool)
  (R : PhysicalGlobalData 13 2 Unit Unit)
  (hdata : R.data=(mind ε).drift) (hstart : R.state 0=start.val)
  (hb : ∀ t ∈ Icc (0:ℝ) horizon,InCorridorBox start.val 1 1 (30*ε) (4/5) (R.state t))
  (hn : ∀ t ∈ Icc (0:ℝ) horizon,∀ c,|R.driver t.toNNReal c| ≤ ε)
  (hu : ∀ t ∈ Icc (0:ℝ) horizon,R.input t=presentation expanded none)

include hb hu in
theorem actual_surprise (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (b : Fin 2) :
    |assembledResidual (mind ε).drift (R.input t) (R.state t) () b| ≤ 105/4 := by
  obtain ⟨hx,hr,_,hv⟩ := box_coefficients ε _ (hb t ht)
  have hp (c : Fin 2) : |R.input t (if c=0 then 11 else 12)| ≤ 1/4 := by
    rw [hu t ht]
    fin_cases c <;> norm_num [presentation]
  have hh := residual_bound ε _ hx hr hv (R.input t) (1/4) hp b
  linarith

include hε hdata hstart hb hn hu in
theorem values_strict (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 13) (b : Fin 2) :
    |mindValue (R.state t) i b ()-mindValue start.val i b ()| < 159*ε := by
  have hc := R.coord_bound (.inr (.inr (.inl (i,b,())))) rfl ht.1
    (K := (105/2)*ε) (by
      intro s hs
      have hsH : s ∈ Icc (0:ℝ) horizon := ⟨hs.1.le,hs.2.le.trans ht.2⟩
      obtain ⟨hx,hr,_,hv⟩ := box_coefficients ε _ (hb s hsH)
      rw [hdata]
      have hp (c : Fin 2) : |R.input s (if c=0 then 11 else 12)| ≤ 1/4 := by
        rw [hu s hsH]
        fin_cases c <;> norm_num [presentation]
      have hh := value_bound hε _ hx hr hv (R.input s) (R.pulse s) (1/4) hp i b
      linarith)
  rw [hstart] at hc
  change |mindValue (R.state t) i b ()-mindValue start.val i b ()| ≤ _ at hc
  have hh := hn t ht (.inr (.inr (.inl (i,b,()))))
  have ht3 : t < 3 := ht.2.trans_lt horizon_lt_three
  nlinarith

include hε hdata hstart hb hn hu in
theorem relations_strict (hsmall : ε ≤ 1/10000000) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) horizon) (i j : Fin 13) :
    |mindRelation (R.state t) i j-mindRelation start.val i j| < (289/10)*ε ∧
    |mindRelation (R.state t) i j-mindRelation start.val i j| < 30*ε := by
  have hc := R.coord_bound (.inl (i,j)) rfl ht.1 (K := (93/10)*ε) (by
    intro s hs
    have hsH : s ∈ Icc (0:ℝ) horizon := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    obtain ⟨hx,hr,hW,hv⟩ := box_coefficients ε _ (hb s hsH)
    rw [hdata]
    exact (writer_bounds hε hsmall _ hx hr hW hv (R.input s) (R.pulse s)
      (by rw [hu s hsH]; exact presentation_mem expanded none) (R.pulse_mem s)).1 i j)
  rw [hstart] at hc
  change |mindRelation (R.state t) i j-mindRelation start.val i j| ≤ _ at hc
  have hh := hn t ht (.inl (i,j))
  have ht3 : t < 3 := ht.2.trans_lt horizon_lt_three
  constructor <;> nlinarith

include hb in
theorem base_target_integrable (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 13) :
    IntervalIntegrable (fun s ↦ baseTarget expanded (mindActivity (R.state s) 2) i)
      volume 0 t := by
  have hx : Continuous (fun s ↦ mindActivity (R.state s) 2) :=
    (continuous_apply _).comp R.state.continuous
  have hnum : Continuous (fun s ↦
      baseInputs (presentation expanded none) (mindActivity (R.state s) 2) i) := by
    dsimp only [baseInputs]
    split_ifs <;> fun_prop
  have hpool : Continuous (fun s ↦ basePool expanded (mindActivity (R.state s) 2)) := by
    unfold basePool
    fun_prop
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1]
  have hdiv : ContinuousOn (fun s ↦
      baseInputs (presentation expanded none) (mindActivity (R.state s) 2) i /
        basePool expanded (mindActivity (R.state s) 2)) (Icc (0:ℝ) t) :=
    hnum.continuousOn.div hpool.continuousOn (by
    intro s hs
    have hh := base_pool_bounds expanded ((box_coefficients ε _
      (hb s ⟨hs.1,hs.2.trans ht.2⟩)).1 2)
    exact ne_of_gt (by linarith [hh.1]))
  simpa only [baseTarget,normalizedTarget,base_pool,Pi.sub_apply] using
    (hdiv.sub (continuousOn_const (c := (1/20:ℝ)))).sup
      (continuousOn_const (c := (0:ℝ)))

include hε hdata hstart hb hn hu in
/-- The live-cue reference includes the existing unit link. Its complete target
error and aggregate innovation imply the source's 11036ε activity allowance. -/
theorem actual_activity_error (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 13) :
    |mindActivity (R.state t) i-expConv 1 (mindActivity start.val i)
      (fun s ↦ baseTarget expanded (mindActivity (R.state s) 2) i) t| ≤ 11036*ε := by
  have hi := base_target_integrable expanded R hb t ht i
  have ha := R.target_integrable i ht.1
  have he : ∀ s ∈ Icc (0:ℝ) t,
      |R.target i s-baseTarget expanded (mindActivity (R.state s) 2) i| ≤ 11032*ε :=
    fun s hs ↦ actual_target_error hε expanded R hdata hb hu s ⟨hs.1,hs.2.trans ht.2⟩ i
  have hn' := R.activity_near_targetConv i
    (fun s hs ↦ hn s ⟨hs.1,hs.2.trans ht.2⟩ _) t ⟨ht.1,le_rfl⟩
  have hc := expConv_sub_le R.data.activity.ν_pos ht.1 ha hi
    (x₀ := mindActivity (R.state 0) i) (xb₀ := mindActivity start.val i)
    (d₀ := 0) (by rw [hstart]; simp)
  have hd := (expConv_bounds (ν := R.data.activity.ν) (x₀ := 0)
    R.data.activity.ν_pos ht.1 (by rfl) (ha.sub hi).abs
    (fun _ _ ↦ abs_nonneg _) he).2
  rw [expConv_eq] at hd
  simp only [mul_zero,zero_add,max_eq_right (by positivity : 0 ≤ 11032*ε)] at hd
  have hx := (abs_sub_le (mindActivity (R.state t) i) (R.targetConv i t)
    (expConv R.data.activity.ν (mindActivity start.val i)
      (fun s ↦ baseTarget expanded (mindActivity (R.state s) 2) i) t)).trans
        (add_le_add hn' hc)
  rw [actual_rate R hdata] at hx hd
  linarith

include hε hdata hstart hn in
/-- Activity and trace artificial upper faces also have strict clearance;
the native reflected solver continues on its original global physical path. -/
theorem activities_strict (hsmall : ε ≤ 1/10000000) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 13) :
    mindActivity (R.state t) i < 1 ∧ mindTrace (R.state t) i () < 1 := by
  have hx0 (j : Fin 13) : mindActivity (R.state 0) j ≤ 1/2 := by
    rw [hstart]
    dsimp [start,mindActivity]
    split_ifs <;> norm_num
  have hr0 (j : Fin 13) (l : Unit) : mindTrace (R.state 0) j l ≤ 19/20+2*ε := by
    rw [hstart]
    dsimp [start,mindTrace]
    split_ifs <;> linarith
  have hg : R.data.activity.g=(1/20:ℝ) := by
    rw [hdata]
    norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  have hact (s : ℝ) (hs : s ∈ Icc (0:ℝ) horizon) (j : Fin 13) :
      mindActivity (R.state s) j ≤ 19/20+2*ε := by
    have he := R.activity_near_targetConv j
      (fun u hu ↦ hn u ⟨hu.1,hu.2.trans hs.2⟩ _) s ⟨hs.1,le_rfl⟩
    have hc := R.targetConv_le j hs.1
    rw [hg,max_eq_right (by linarith [hx0 j])] at hc
    linarith [(abs_le.mp he).2]
  have hr := R.trace_le ht.1 (X := 19/20+2*ε) (Xr := 19/20+2*ε) le_rfl hr0
    (fun s hs j ↦ hact s ⟨hs.1,hs.2.trans ht.2⟩ j) i ()
  exact ⟨by linarith [hact t ht i],by linarith⟩

end
end MindFormal.RedundantPrice
