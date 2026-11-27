import MindFormal.Chapters.Ch11.PageConsequences.CoholdTransfer
import MindFormal.Chapters.Ch11.PageConsequences.Unavailable
import MindFormal.Chapters.Ch11.PageConsequences.NativeBills
import MindFormal.Chapters.Ch07Concepts.UnfedBlank
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- TR2's never-driven receiver remains absent in the original zero-noise
comparison, through all display switches. Integral equations retain the full
pool, both writers and reflection; no differentiability at a cut is assumed. -/
theorem negative_invariant {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hsat : P.saturated=false) (hres : P.residue=0) (H : ℝ≥0)
    (h : Fin N) {X : ℝ} (hX : 0 ≤ X)
    (caps : ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      mindActivity (G.state t) i ≤ X ∧ mindTrace (G.state t) i () ≤ X)
    (unfed : ∀ t ∈ Icc (0:ℝ) H, G.input t h=0 ∧ G.pulse t h=0)
    (entry : mindActivity (G.state 0) h=0 ∧ ∀ j,mindRelation (G.state 0) h j=0)
    (noise : ∀ t ∈ Icc (0:ℝ) H,
      G.driver t.toNNReal (.inr (.inl h))=0 ∧ ∀ j,G.driver t.toNNReal (.inl (h,j))=0) :
    ∀ t ∈ Icc (0:ℝ) H, mindActivity (G.state t) h=0 ∧
      ∀ j,mindRelation (G.state t) h j=0 := by
  let rnorm := fun t ↦ ‖mindRelation (G.state t) h‖
  let g := fun t ↦ rnorm t+mindActivity (G.state t) h
  let A := G.data.activity.ν*((N:ℝ)*X/P.activity.σ)
  let B := P.gain*(PageReductions.Flat.loss P X+P.β*X)
  have hgc : Continuous g := by unfold g rnorm mindRelation mindActivity; fun_prop
  have hrc : Continuous rnorm := by unfold rnorm mindRelation; fun_prop
  have eps : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have β := P.β_pos.le
  have ell := P.gain_pos.le
  have hσ := P.activity.σ_pos
  have hν := G.data.activity.ν_pos
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B,PageReductions.Flat.loss]; positivity
  have hn (t) : 0 ≤ g t := add_nonneg (norm_nonneg _) ((G.realPath t).property.1 h)
  have target (t) (ht : t ∈ Icc (0:ℝ) H) :
      G.target h t ≤ (N:ℝ)*X/P.activity.σ*g t := by
    have pred := PageReductions.Flat.prediction_bound (G.state t) (fun i ↦
      abs_le.mpr ⟨by
        have hx : 0 ≤ mindActivity (G.state t) i := (G.realPath t).property.1 i
        linarith, (caps t ht i).1⟩) h (fun j ↦ norm_le_pi_norm (mindRelation (G.state t) h) j)
    let J := assembledInputs G.data (G.input t) (G.pulse t) (G.state t)
    have hJ (i) : 0 ≤ J i := by
      dsimp [J]
      rw [hd]
      exact le_max_right _ _
    have hs : P.activity.σ ≤ pool P.activity.σ J :=
      le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ hJ i))
    have hj : J h ≤ (N:ℝ)*rnorm t*X := by
      dsimp only [J]
      rw [hd]
      change max (PageReductions.Flat.drive P.focus (G.input t h) (G.pulse t h)
        (mindValue (G.state t) h)+P.residue*mindTrace (G.state t) h ()+
        ∑ j,mindRelation (G.state t) h j*mindActivity (G.state t) j) 0 ≤ _
      simp only [(unfed t ht).1,(unfed t ht).2,PageReductions.Flat.drive,hres,
        mul_zero,zero_mul,add_zero,zero_add]
      exact max_le ((le_abs_self _).trans pred) (by dsimp [rnorm]; positivity)
    have share : J h/pool P.activity.σ J ≤ (N:ℝ)*rnorm t*X/P.activity.σ :=
      (div_le_div_of_nonneg_left (hJ h) P.activity.σ_pos hs).trans
        (div_le_div_of_nonneg_right hj P.activity.σ_pos.le)
    have low := div_nonneg (hJ h) ((P.activity.σ_pos.trans_le hs).le)
    have base : G.target h t ≤ J h/pool P.activity.σ J := by
      unfold PhysicalGlobalData.target
      have ha : G.data.activity=P.activity := by rw [hd]; rfl
      rw [ha]
      exact max_le (by linarith [P.activity.g_pos]) low
    have gx : rnorm t ≤ g t := le_add_of_nonneg_right ((G.realPath t).property.1 h)
    have scale : 0 ≤ (N:ℝ)*X/P.activity.σ := by positivity
    apply base.trans (share.trans ?_)
    convert mul_le_mul_of_nonneg_left gx scale using 1 ; ring
  have rowDrift (t) (ht : t ∈ Icc (0:ℝ) H) (j) :
      |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (h,j))| ≤ B*g t := by
    have pred := PageReductions.Flat.prediction_bound (G.state t) (fun i ↦
      abs_le.mpr ⟨by
        have hx : 0 ≤ mindActivity (G.state t) i := (G.realPath t).property.1 i
        linarith, (caps t ht i).1⟩) h (fun k ↦ norm_le_pi_norm (mindRelation (G.state t) h) k)
    have rx : |mindTrace (G.state t) j ()| ≤ X :=
      abs_le.mpr ⟨by
        have hr : 0 ≤ mindTrace (G.state t) j () := (G.realPath t).property.2 j ()
        linarith, (caps t ht j).2⟩
    have wx : |mindRelation (G.state t) h j| ≤ rnorm t := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (mindRelation (G.state t) h) j
    have hx0 : 0 ≤ mindActivity (G.state t) h := (G.realPath t).property.1 h
    have hxX := (caps t ht h).1
    rw [hd]
    change |((1-P.β)*PageFamily.presence P.saturated (mindTrace (G.state t) j)*
      (PageReductions.Flat.drive P.focus (G.input t h) (G.pulse t h) (mindValue (G.state t) h)-
        ∑ k,mindRelation (G.state t) h k*mindActivity (G.state t) k)+
      P.β*mindActivity (G.state t) h*(PageFamily.presence P.saturated (mindTrace (G.state t) j)-
        mindRelation (G.state t) h j))*P.gain| ≤ _
    simp only [PageFamily.presence,hsat,Bool.false_eq_true,ite_false,
      (unfed t ht).1,(unfed t ht).2,PageReductions.Flat.drive,mul_zero,add_zero,zero_sub]
    rw [abs_mul,abs_of_nonneg ell]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) ell).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg eps,abs_neg,
      abs_of_nonneg β,abs_of_nonneg hx0]
    have sub : |mindTrace (G.state t) j ()-mindRelation (G.state t) h j| ≤ X+rnorm t := by
      have hh : |mindTrace (G.state t) j ()-mindRelation (G.state t) h j| ≤
          |mindTrace (G.state t) j ()|+|mindRelation (G.state t) h j| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (mindTrace (G.state t) j ())
          (mindRelation (G.state t) h j)
      linarith only [hh,rx,wx]
    have b1 := mul_le_mul (mul_le_mul_of_nonneg_left rx eps) pred (abs_nonneg _) (by positivity)
    have b2 := mul_le_mul_of_nonneg_left sub (mul_nonneg β hx0)
    have b3 := mul_le_mul_of_nonneg_right hxX (norm_nonneg (mindRelation (G.state t) h))
    have b4 := mul_le_mul_of_nonneg_right hxX hX
    have extra : 0 ≤ P.gain*PageReductions.Flat.loss P X*mindActivity (G.state t) h := by
      apply mul_nonneg _ hx0
      dsimp [PageReductions.Flat.loss]
      positivity
    have extraR : 0 ≤ P.gain*P.β*X*rnorm t := by dsimp [rnorm]; positivity
    dsimp [B,g,rnorm,PageReductions.Flat.loss] at *
    nlinarith only [mul_le_mul_of_nonneg_right (add_le_add b1 b2) ell,
      mul_nonneg (mul_nonneg ell β) (sub_nonneg.mpr b3),
      mul_nonneg (mul_nonneg ell β) (sub_nonneg.mpr b4),extra,extraR]
  have bounds (t) (ht : t ∈ Icc (0:ℝ) H) : g t ≤ (A+B)*∫ s in (0:ℝ)..t,g s := by
    have integ : IntervalIntegrable g volume 0 t := hgc.intervalIntegrable 0 t
    have integral_nonneg : 0 ≤ ∫ s in (0:ℝ)..t,g s :=
      intervalIntegral.integral_nonneg ht.1 (fun s _ ↦ hn s)
    have row : rnorm t ≤ B*∫ s in (0:ℝ)..t,g s := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB integral_nonneg)).mpr
      intro j
      rw [Real.norm_eq_abs]
      have he := physicalGlobal_increment G (.inl (h,j)) rfl le_rfl ht.1
      change mindRelation (G.state t) h j-mindRelation (G.state 0) h j=_ at he
      simp only [G.driver_zero,Pi.zero_apply,Real.toNNReal_zero,(noise t ht).2 j,
        entry.2 j,sub_zero,sub_self,add_zero] at he
      change mindRelation (G.state t) h j = _ at he
      rw [he]
      apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      have hi := intervalIntegral.integral_mono_on ht.1
        (physicalGlobal_drift_coordinate_integrable G (.inl (h,j)) le_rfl ht.1).abs
        (integ.const_mul B) (fun s hs ↦ rowDrift s ⟨hs.1,hs.2.trans ht.2⟩ j)
      simpa only [intervalIntegral.integral_const_mul] using hi
    have act : mindActivity (G.state t) h ≤ A*∫ s in (0:ℝ)..t,g s := by
      have close := PageReductions.Query.activity_convolution_from G h le_rfl H.coe_nonneg le_rfl
        (b := 0) (by
          intro s hs
          simp only [zero_add] at hs
          rw [(noise s hs).1,(noise 0 ⟨le_rfl,H.coe_nonneg⟩).1,sub_self,abs_zero]) t ht
      simp only [zero_add,entry.1,mul_zero] at close
      have ce : mindActivity (G.state t) h=expConv G.data.activity.ν 0 (fun r ↦ G.target h r) t
        := by
        have hh := abs_le.mp close
        linarith
      rw [ce,expConv_eq]
      simp only [mul_zero]
      have hi : (∫ s in (0:ℝ)..t,Real.exp (-G.data.activity.ν*(t-s))*G.target h s) ≤
          ((N:ℝ)*X/P.activity.σ)*∫ s in (0:ℝ)..t,g s := by
        have targetInt := (G.target_integrable h ht.1)
        have hi := intervalIntegral.integral_mono_on ht.1
          (targetInt.continuousOn_mul (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp
            (-G.data.activity.ν*(t-s))) (uIcc 0 t))) (integ.const_mul ((N:ℝ)*X/P.activity.σ))
          (fun s hs ↦ by
            have e1 : Real.exp (-G.data.activity.ν*(t-s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos,hs.2])
            exact (mul_le_of_le_one_left (G.target_bounds h s).1 e1).trans
              (target s ⟨hs.1,hs.2.trans ht.2⟩))
        simpa only [intervalIntegral.integral_const_mul] using hi
      have he := mul_le_mul_of_nonneg_left hi G.data.activity.ν_pos.le
      dsimp only [A]
      rw [← mul_assoc] at he
      convert he using 1 ; ring
    dsimp only [g]
    nlinarith only [row,act]
  have zeroBound := pathwise_integral_gronwall (A := 0) le_rfl (add_nonneg hA hB)
    g hgc (fun t _ ↦ hn t) (by intro t ht; simpa only [zero_add] using bounds t ht)
  intro t ht
  have hz : g t=0 := le_antisymm (by simpa using zeroBound t ht) (hn t)
  have hx0 : 0 ≤ mindActivity (G.state t) h := (G.realPath t).property.1 h
  have hw0 := norm_nonneg (mindRelation (G.state t) h)
  have rzero : mindRelation (G.state t) h=0 := norm_eq_zero.mp (by
    dsimp [g,rnorm] at hz
    linarith)
  refine ⟨by dsimp [g,rnorm] at hz; linarith,?_⟩
  intro j
  exact congrFun rzero j

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- No bounded-path premise is needed for the comparison invariant: every
finite segment of the continuous complete physical path has such a cap. -/
theorem negative_comparison {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hsat : P.saturated=false) (hres : P.residue=0) (H : ℝ≥0) (h : Fin N)
    (unfed : ∀ t ∈ Icc (0:ℝ) H,G.input t h=0 ∧ G.pulse t h=0)
    (entry : mindActivity (G.state 0) h=0 ∧ ∀ j,mindRelation (G.state 0) h j=0)
    (noise : ∀ t ∈ Icc (0:ℝ) H,G.driver t.toNNReal (.inr (.inl h))=0 ∧
      ∀ j,G.driver t.toNNReal (.inl (h,j))=0) :
    ∀ t ∈ Icc (0:ℝ) H,mindActivity (G.state t) h=0 ∧ ∀ j,mindRelation (G.state t) h j=0 := by
  let f := fun t ↦ max ‖mindActivity (G.state t)‖ ‖fun i ↦ mindTrace (G.state t) i ()‖
  have hc : Continuous f := by unfold f mindActivity mindTrace; fun_prop
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  apply negative_invariant P G hd hsat hres H h (le_max_right K 0) ?_ unfed entry noise
  intro t ht i
  have bound : f t ≤ K := hK ⟨t,ht,rfl⟩
  constructor
  · exact (le_abs_self _).trans ((norm_le_pi_norm (mindActivity (G.state t)) i).trans
      ((le_max_left _ _).trans (bound.trans (le_max_left K 0))))
  · exact (le_abs_self _).trans ((norm_le_pi_norm (fun i ↦ mindTrace (G.state t) i ()) i).trans
      ((le_max_right _ _).trans (bound.trans (le_max_left K 0))))

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- If two requested answers are exclusive under the same physical
experiment, their accuracies cannot both exceed one half. Relabeling a task
adds no physical distinction or operation to that experiment. -/
theorem negative_exclusive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Set Ω) (_hA : MeasurableSet A) (hB : MeasurableSet B)
    (exclusive : Disjoint A B) : μ.real A ≤ 1/2 ∨ μ.real B ≤ 1/2 := by
  have hu := measureReal_union (μ := μ) exclusive hB
  have hb := measureReal_le_one (μ := μ) (s := A∪B)
  rw [hu] at hb
  by_contra hn
  push Not at hn
  linarith [hn.1,hn.2]

open PageReductions.Query

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- The zero-start, zero-row comparison has the printed full query pool
and negative settled/finite receiver margins. A token's spelling cannot
change either expression. -/
theorem negative_margins {N : ℕ} (σ g α ν h : ℝ) (hσ : 0 ≤ σ) (p q : Fin N)
    (hq : q ≠ p) :
    pool σ (raw σ (fun _ _ ↦ 0) p (fun _ ↦ 0))=2*σ ∧
    raw σ (fun _ _ ↦ 0) p (fun _ ↦ 0) q-
      (g+α)*pool σ (raw σ (fun _ _ ↦ 0) p (fun _ ↦ 0))= -2*σ*(g+α) ∧
    referenceActivity ν 0 0 h-α= -α := by
  have he (i : Fin N) : max (if i=p then σ else 0) 0=(if i=p then σ else 0) := by
    split_ifs <;> simp [hσ]
  have algebra : σ+σ=2*σ ∧ (g+α)*(σ+σ)=2*σ*(g+α) := ⟨by ring,by ring⟩
  simpa [raw,pool,hq,he,Finset.sum_ite_eq',Finset.mem_univ,referenceActivity] using algebra

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- Exact absent-row query: contraction constructs its zero receiver; the finite
original read needs EQ below awareness, without an unnecessary expansion error. -/
theorem negative_read (P : PageReductions.Flat.Parameters N) (hsat : P.saturated = false)
    (hres : P.residue = 0) (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (a h : ℝ≥0) (G : Fin N → Fin N → ℝ) (p : Fin N)
    {X K0 K1 Δ M bx bw : ℝ} (hX : 1 - P.activity.g ≤ X)
    (hK1 : 0 ≤ K1) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N P.activity.σ M < 1)
    (hstart : ∀ i j, |mindRelation (R.state a) i j| ≤ K0)
    (happrox : ∀ i j, |mindRelation (R.state a) i j - G i j| ≤ Δ)
    (hx : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hr : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindTrace (R.state r) i () ≤ X)
    (hu : ∀ r ∈ Ioc (a : ℝ) (a + h), R.input r =
      fun i ↦ if i = p then P.activity.σ else 0)
    (hpulse : ∀ r ∈ Ioc (a : ℝ) (a + h), R.pulse r = 0)
    (hnoise : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a (.inr (.inl i))| ≤ bx)
    (hw : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i j,
      |R.driver r.toNNReal (.inl (i, j)) - R.driver a (.inl (i, j))| ≤ bw)
    (hclose : K0 + P.gain * h * force P P.activity.σ X K1 + bw < K1)
    (q : Fin N) (hq : q ≠ p) (zeroRow : ∀ j,G q j=0) :
    PageReductions.Query.queryError P X K1 Δ M bx bw h < P.awareness →
    mindActivity (R.state (a+h)) q < P.awareness := by
  intro margin
  obtain ⟨_,y,hy,hyb,_,he⟩ := query_closed P hsat hres R hd a h G p hX hK1 hΔ hM hbx hbw
    hG hrow hL hstart happrox hx hr hu hpulse hnoise hw hclose
  have hyq := congrFun hy q
  have zero : y q=0 := by
    simpa [field,normalizedTarget,raw,zeroRow,hq,P.activity.g_pos.le] using hyq.symm
  have hh := he h ⟨h.coe_nonneg,le_rfl⟩ q
  rw [zero,sub_zero] at hh
  have hh' := (le_abs_self _).trans hh
  exact hh'.trans_lt margin

end
end MindFormal.PageConsequences
