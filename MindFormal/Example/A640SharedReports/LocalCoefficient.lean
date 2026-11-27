import MindFormal.Example.A640SharedReports.NativeRows
import MindFormal.Tools.A617Judgment.SupportQueryWriterBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A coefficient calculation on an artificial neighbourhood, with every
coordinate present. It supplies no bound on an unknown trajectory. -/
theorem native_local_difference (floor flip:Bool) {epsilon:ℝ} (he:0≤epsilon) (he1:epsilon≤1)
    (u q:Fin 3→ℝ) (hu:0≤u) (hu3:∀ i,u i≤3) (hq:∀ i,q i∈({0,1}:Set ℝ))
    (z y:State) (hz:PhysicalMindState z) (hy:PhysicalMindState y)
    (hyx:∀ i,|mindActivity y i|≤1) (hyr:∀ i,|mindTrace y i ()|≤1)
    (hyw:∀ i j,|mindRelation y i j|≤1) (hyv:∀ i b,mindValue y i b ()=0)
    (hd:‖z-y‖≤1/1000000):
    ‖assembledDrift (nativeData floor flip epsilon) u q z-
      assembledDrift (comparisonData floor) u 0 y‖≤100000000*‖z-y‖+100000000*epsilon:=by
  let e:=‖z-y‖
  have he0:0≤e:=norm_nonneg _
  have hm0:=teachingGain_positive.le
  have hc (c:Coord):|z c-y c|≤e:=by
    simpa only [e,Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (z-y) c
  have hx:∀ i,|mindActivity z i|≤2:=by
    intro i
    have hh:=abs_add_le (mindActivity z i-mindActivity y i) (mindActivity y i)
    rw [sub_add_cancel] at hh
    have hh':=hc (.inr (.inl i))
    change |mindActivity z i-mindActivity y i|≤e at hh'
    linarith [hyx i]
  have hxd:∀ i,|mindActivity z i-mindActivity y i|≤e:=fun i ↦ hc (.inr (.inl i))
  have hrd:∀ i,|mindTrace z i ()-mindTrace y i ()|≤e:=fun i ↦ hc (.inr (.inr (.inr (i,()))))
  have hr:∀ i,|mindTrace z i ()|≤2:=by
    intro i
    have hh:=abs_add_le (mindTrace z i ()-mindTrace y i ()) (mindTrace y i ())
    rw [sub_add_cancel] at hh
    have hh':=hc (.inr (.inr (.inr (i,()))))
    change |mindTrace z i ()-mindTrace y i ()|≤e at hh'
    linarith [hyr i]
  have hv:∀ i b,|mindValue z i b ()|≤e:=by
    intro i b
    have hh:=hc (.inr (.inr (.inl (i,b,()))))
    change |mindValue z i b ()-mindValue y i b ()|≤e at hh
    simpa only [hyv,sub_zero] using hh
  have hud:∀ i,|nativeDrive epsilon u q z i-u i|≤7*epsilon:=by
    intro i
    have hh:=drive_bounds he (hu i) (hq i) (mindValue z i)
    change |drive epsilon (u i) (q i) (mindValue z i)-u i|≤_
    rw [abs_of_nonneg (sub_nonneg.mpr hh.1)]
    nlinarith [mul_le_mul_of_nonneg_left (hu3 i) he]
  have hgn:=native_gain_bounds floor flip he u z
  have hgn0:0≤nativeGain floor flip epsilon u z:=teachingGain_positive.le.trans hgn.1
  have hgn3:nativeGain floor flip epsilon u z≤3*teachingGain:=by
    nlinarith [teachingGain_positive]
  have hgnd:|nativeGain floor flip epsilon u z-teachingGain|≤2*teachingGain*epsilon:=by
    rw [abs_of_nonneg (sub_nonneg.mpr hgn.1)]
    nlinarith
  have hrel (i j:Fin 3):
      |assembledDrift (nativeData floor flip epsilon) u q z (.inl (i,j))-
        assembledDrift (comparisonData floor) u 0 y (.inl (i,j))|≤e+epsilon:=by
    rw [native_relation]
    have hcomp:assembledDrift (comparisonData floor) u 0 y (.inl (i,j))=
        relationWriter (1/2) teachingGain u (mindActivity y) (fun k ↦ mindTrace y k ()) (mindRelation y) i j:=by
      rw [comparison_relation,relationWriter_expanded]
      ring
    rw [hcomp]
    have hdist:=relationWriter_distance (β:=1/2) (m:=nativeGain floor flip epsilon u z)
      (X:=2) (A:=1) (δ:=e) (dw:=e) (du:=7*epsilon) (Ub:=3) (K:=1)
      (by norm_num) (by norm_num) hgn0 (by norm_num) he0 he0 (by positivity)
      (by norm_num) (by norm_num)
      (nativeDrive epsilon u q z) u (mindActivity z) (fun k ↦ mindTrace z k ())
      (mindActivity y) (fun k ↦ mindTrace y k ()) (mindRelation z) (mindRelation y)
      hx hr hyx (fun k ↦ hc (.inr (.inl k)))
      (fun k ↦ hc (.inr (.inr (.inr (k,()))))) (fun k l ↦ hc (.inl (k,l))) hyw hud
      (fun k ↦ by rw [abs_of_nonneg (hu k)];exact hu3 k) i j
    norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hdist
    have hbound:=query_relation_bound (β:=1/2) (m:=1) (X:=1) (K:=1) (E:=3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      u (mindActivity y) (fun k ↦ mindTrace y k ()) (mindRelation y)
      (fun k ↦ by rw [abs_of_nonneg (hu k)];exact hu3 k) hyx hyr hyw i j
    norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hbound
    have hid:relationWriter (1/2) (nativeGain floor flip epsilon u z) u (mindActivity y)
        (fun k ↦ mindTrace y k ()) (mindRelation y) i j-
        relationWriter (1/2) teachingGain u (mindActivity y) (fun k ↦ mindTrace y k ()) (mindRelation y) i j=
        (nativeGain floor flip epsilon u z-teachingGain)*
          relationWriter (1/2) 1 u (mindActivity y) (fun k ↦ mindTrace y k ()) (mindRelation y) i j:=by
      unfold relationWriter;ring
    have hgain:|relationWriter (1/2) (nativeGain floor flip epsilon u z) u (mindActivity y)
        (fun k ↦ mindTrace y k ()) (mindRelation y) i j-
        relationWriter (1/2) teachingGain u (mindActivity y) (fun k ↦ mindTrace y k ()) (mindRelation y) i j|
        ≤8*teachingGain*epsilon:=by
      rw [hid,abs_mul]
      have hh:=mul_le_mul hgnd hbound (abs_nonneg _) (by positivity : (0:ℝ)≤2*teachingGain*epsilon)
      nlinarith only [hh]
    have ht:=abs_sub_le
      (relationWriter (1/2) (nativeGain floor flip epsilon u z) (nativeDrive epsilon u q z)
        (mindActivity z) (fun k ↦ mindTrace z k ()) (mindRelation z) i j)
      (relationWriter (1/2) (nativeGain floor flip epsilon u z) u
        (mindActivity y) (fun k ↦ mindTrace y k ()) (mindRelation y) i j)
      (relationWriter (1/2) teachingGain u (mindActivity y) (fun k ↦ mindTrace y k ()) (mindRelation y) i j)
    have hp:=mul_le_mul_of_nonneg_right hgn3 (show 0≤7*epsilon+15*e by positivity)
    have hm:=mul_le_mul_of_nonneg_right teachingGain_upper.le (show 0≤29*epsilon+45*e by positivity)
    nlinarith
  have htar (i:Fin 3):
      |fullTarget (if floor then 12 else 1) (nativeDrive epsilon u q z) (mindActivity z) (mindRelation z) i-
        fullTarget (if floor then 12 else 1) u (mindActivity y) (mindRelation y) i|≤36*e+21*epsilon:=by
    let σ:ℝ:=if floor then 12 else 1
    have hσ:0<σ:=by cases floor <;> norm_num [σ]
    have hσ1:1≤σ:=by cases floor <;> norm_num [σ]
    have hh1:=full_target_input_distance hσ (show 0≤7*epsilon by positivity)
      (fullInputs (nativeDrive epsilon u q z) (mindActivity z) (mindRelation z))
      (fullInputs u (mindActivity z) (mindRelation z))
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      (fun k ↦ by
        apply (abs_max_sub_max_le_abs _ _ 0).trans
        simpa only [add_sub_add_right_eq_sub] using hud k) i
    have hh2:=full_target_bank_distance hσ he0 (by norm_num : (0:ℝ)≤2)
      u (mindActivity z) (mindRelation z) (mindRelation y) hx (fun k l ↦ hc (.inl (k,l))) i
    have hh3:=full_target_activity_distance hσ (by norm_num : (0:ℝ)≤1)
      u (mindActivity z) (mindActivity y) (mindRelation y) hyw i
    have hxnorm:‖mindActivity z-mindActivity y‖≤e:=by
      apply (pi_norm_le_iff_of_nonneg he0).mpr
      exact fun k ↦ hc (.inr (.inl k))
    have h1:3*(7*epsilon)/σ≤21*epsilon:=by
      apply (div_le_iff₀ hσ).mpr
      nlinarith [mul_le_mul_of_nonneg_left hσ1 (show 0≤21*epsilon by positivity)]
    have h2:12*e*2/σ≤24*e:=by
      apply (div_le_iff₀ hσ).mpr
      nlinarith [mul_le_mul_of_nonneg_left hσ1 (show 0≤24*e by positivity)]
    have h3:(12*1/σ)*‖mindActivity z-mindActivity y‖≤12*e:=by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hσ).mpr
      nlinarith [mul_le_mul_of_nonneg_left hσ1 (show 0≤12*e by positivity)]
    exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans
      (add_le_add (hh1.trans h1) (hh2.trans h2))) (hh3.trans h3)) |>.trans_eq (by ring)
  have hval (i:Fin 3) (b:Fin 2):
      |assembledDrift (nativeData floor flip epsilon) u q z (.inr (.inr (.inl (i,b,()))))-
        assembledDrift (comparisonData floor) u 0 y (.inr (.inr (.inl (i,b,()))))|≤48000024*e+4*epsilon:=by
    rw [native_value_row floor flip epsilon u q z hz,comparison_value_row floor u 0 y hy]
    have hzero:valueWriter (if b=0 then 1 else 2) 1000000 1 0 (mindActivity y)
        (fun j ↦ mindTrace y j ()) (fun j b ↦ mindValue y j b ()) i b=0:=by
      simp [valueWriter,hyv]
    rw [hzero,sub_zero]
    have hblank:=blank_value_bound (η:=nativeEta flip b) (lr:=1000000) (τ:=1)
      (X:=2) (R:=2) (V:=e) (native_eta_bounds flip b).1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) he0 (mindActivity z) (fun j ↦ mindTrace z j ())
      (fun j b ↦ mindValue z j b ()) hx hr hv i b
    norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hblank
    have hrew:=mul_le_mul (mul_le_mul_of_nonneg_left (hr i) (native_eta_bounds flip b).1)
      (native_reward_bound he u hu b) (abs_nonneg _)
      (mul_nonneg (native_eta_bounds flip b).1 (by norm_num : (0:ℝ)≤2))
    have hid:valueWriter (nativeEta flip b) 1000000 1 (nativeReward epsilon u)
        (mindActivity z) (fun j ↦ mindTrace z j ()) (fun j b ↦ mindValue z j b ()) i b=
        nativeEta flip b*mindTrace z i ()*nativeReward epsilon u b+
        valueWriter (nativeEta flip b) 1000000 1 0 (mindActivity z)
          (fun j ↦ mindTrace z j ()) (fun j b ↦ mindValue z j b ()) i b:=by
      unfold valueWriter;simp only [Pi.zero_apply,mul_zero,zero_add];ring
    rw [hid]
    have hb:=abs_add_le (nativeEta flip b*mindTrace z i ()*nativeReward epsilon u b)
      (valueWriter (nativeEta flip b) 1000000 1 0 (mindActivity z)
        (fun j ↦ mindTrace z j ()) (fun j b ↦ mindValue z j b ()) i b)
    simp only [abs_mul,abs_of_nonneg (native_eta_bounds flip b).1] at hb
    nlinarith [mul_le_mul_of_nonneg_right (native_eta_bounds flip b).2 he,
      mul_le_mul_of_nonneg_right (native_eta_bounds flip b).2 he0]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤100000000*e+100000000*epsilon)).mpr
  simp only [Real.norm_eq_abs,Pi.sub_apply]
  rintro (⟨i,j⟩ | (i | (⟨i,b,⟨⟩⟩ | ⟨i,⟨⟩⟩)))
  · exact (hrel i j).trans (by nlinarith)
  · have hn:assembledDrift (nativeData floor flip epsilon) u q z (.inr (.inl i))=
        1000000*(fullTarget (if floor then 12 else 1) (nativeDrive epsilon u q z)
          (mindActivity z) (mindRelation z) i-mindActivity z i):=by
      simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,native_inputs]
      cases floor <;> norm_num [nativeData,data,RationalMind.toInstance,EquationInstance.drift,withFunctions,fullTarget]
    have hyrow:assembledDrift (comparisonData floor) u 0 y (.inr (.inl i))=
        1000000*(fullTarget (if floor then 12 else 1) u (mindActivity y) (mindRelation y) i-mindActivity y i):=by
      simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl]
      rw [show assembledInputs (comparisonData floor) u 0 y=fullInputs u (mindActivity y) (mindRelation y)
        from funext (comparison_inputs floor u 0 y)]
      rw [comparison_sigma,comparison_g]
      cases floor <;> norm_num [comparisonData,data,RationalMind.toInstance,
        RationalMind.drift,EquationInstance.drift,fullTarget]
    rw [hn,hyrow,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000000)]
    have hh:=abs_sub (fullTarget (if floor then 12 else 1) (nativeDrive epsilon u q z)
        (mindActivity z) (mindRelation z) i-
      fullTarget (if floor then 12 else 1) u (mindActivity y) (mindRelation y) i)
      (mindActivity z i-mindActivity y i)
    have hid:(fullTarget (if floor then 12 else 1) (nativeDrive epsilon u q z)
        (mindActivity z) (mindRelation z) i-mindActivity z i)-
      (fullTarget (if floor then 12 else 1) u (mindActivity y) (mindRelation y) i-mindActivity y i)=
      (fullTarget (if floor then 12 else 1) (nativeDrive epsilon u q z)
        (mindActivity z) (mindRelation z) i-
      fullTarget (if floor then 12 else 1) u (mindActivity y) (mindRelation y) i)-
      (mindActivity z i-mindActivity y i):=by ring
    rw [hid]
    nlinarith [htar i,hxd i]
  · exact (hval i b).trans (by nlinarith)
  · change |1000000*(mindActivity z i-mindTrace z i ())-
        1000000*(mindActivity y i-mindTrace y i ())|≤_
    have hh:=abs_sub (mindActivity z i-mindActivity y i) (mindTrace z i ()-mindTrace y i ())
    have hid:1000000*(mindActivity z i-mindTrace z i ())-
        1000000*(mindActivity y i-mindTrace y i ())=
      1000000*((mindActivity z i-mindActivity y i)-(mindTrace z i ()-mindTrace y i ())):=by ring
    rw [hid,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000000)]
    nlinarith [hxd i,hrd i]

end
end MindFormal.A640SharedReports.Source
