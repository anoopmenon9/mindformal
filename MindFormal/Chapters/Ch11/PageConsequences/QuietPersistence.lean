import MindFormal.Chapters.Ch11.PageConsequences.CoholdCaps
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The separately prepared quiet holding window in TR2. Complete II closes
its own relation cap; I, D4 and native IV prove the activity/trace envelopes
and absence of new focus. Innovations are restarted at the entering time. -/
theorem quiet_persistence {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (hsat : P.saturated=false) (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hreads : G.reads=(PageReductions.Flat.mind P).reads)
    (a h : ℝ≥0) (q p : Fin N) (X K0 K bx bw Q0 R0 w0 : ℝ)
    (hbx : 0 ≤ bx) (hbw : 0 ≤ bw) (hK : 0 ≤ K)
    (hQ : 0 < Q0) (hR : 0 < R0) (hw0 : 0 ≤ w0)
    (hbar : X < P.attention) (hX : 1-P.activity.g+2*bx ≤ X)
    (xstart : ∀ i, mindActivity (G.state a) i+2*bx ≤ X)
    (rstart : ∀ i, mindTrace (G.state a) i () ≤ X)
    (Wstart : ∀ i j, |mindRelation (G.state a) i j| ≤ K0)
    (Qstart : Q0 ≤ mindActivity (G.state a) q)
    (Rstart : R0 ≤ mindTrace (G.state a) p ())
    (wstart : w0 ≤ mindRelation (G.state a) q p)
    (noenter : G.pulse a=0)
    (input : ∀ t ∈ Ioc (a:ℝ) (a+h), G.input t=0)
    (nx : ∀ t ∈ Icc (a:ℝ) (a+h), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i))-G.driver a (.inr (.inl i))| ≤ bx)
    (nW : ∀ t ∈ Icc (a:ℝ) (a+h), ∀ i j,
      |G.driver t.toNNReal (.inl (i,j))-G.driver a (.inl (i,j))| ≤ bw)
    (close : K0+P.gain*h*PageReductions.Query.force P 0 X K+bw < K) :
    let Qmin := Q0*Real.exp (-P.activity.ν*h)-4*bx
    let Rmin := R0*Real.exp (-P.rate*h)
    let Smax := N*K*X
    let Fmin := P.gain*Rmin*(P.β*Qmin-(1-P.β)*Smax)
    let amax := P.gain*((1-P.β)*X^2+P.β*X)
    (∀ t ∈ Icc (a:ℝ) (a+h), G.pulse t=0 ∧
      (∀ i, mindActivity (G.state t) i ≤ X ∧ mindTrace (G.state t) i () ≤ X) ∧
      (∀ i j, |mindRelation (G.state t) i j| < K)) ∧
    (0 < Qmin → 0 < P.β*Qmin-(1-P.β)*Smax →
      ∀ t ∈ Icc (a:ℝ) (a+h),
        w0*Real.exp (-amax*(t-a))+(Fmin/amax)*(1-Real.exp (-amax*(t-a)))-2*bw ≤
          mindRelation (G.state t) q p) := by
  classical
  intro Qmin Rmin Smax Fmin amax
  have hX0 : 0 < X := by linarith [P.activity.g_lt_one]
  have cap := cohold_caps P hsat G hd hreads a h le_rfl hbx hbw hK hbar hX
    xstart rstart Wstart noenter (by intro t ht i; rw [input t ht]; rfl) nx nW close
  have hx := fun t ht i ↦ ((cap t ht).2.1 i).1
  have hr := fun t ht i ↦ ((cap t ht).2.1 i).2
  have quiet := fun t ht ↦ (cap t ht).1
  have hW := fun t ht i j ↦ (cap t ht).2.2 i j
  refine ⟨fun t ht ↦ ⟨quiet t ht,fun i ↦ ⟨hx t ht i,hr t ht i⟩,hW t ht⟩,?_⟩
  intro hQmin hF t ht
  have heps : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hA : 0 < amax := by
    dsimp [amax]
    exact mul_pos P.gain_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg heps (sq_nonneg X)) (mul_pos P.β_pos hX0))
  let forcing := fun s ↦ P.gain*mindTrace (G.state s) p ()*
    (P.β*mindActivity (G.state s) q-(1-P.β)*
      ∑ j ∈ Finset.univ.erase p,mindRelation (G.state s) q j*mindActivity (G.state s) j)
  let loss := fun s ↦ P.gain*((1-P.β)*mindTrace (G.state s) p ()*
    mindActivity (G.state s) p+P.β*mindActivity (G.state s) q)
  apply relation_forcing_lower G q p a.coe_nonneg ht.1 hw0 hA
    (by
      dsimp only [Fmin,Rmin]
      exact mul_nonneg
        (mul_nonneg P.gain_pos.le (mul_nonneg hR.le (Real.exp_pos _).le)) hF.le) wstart forcing
          loss
  · intro s hs
    rw [hd,persistence_split P hsat,quiet s ⟨hs.1.le,hs.2.trans ht.2⟩,
      input s ⟨hs.1,hs.2.trans ht.2⟩]
    dsimp [forcing,loss]
    simp only [mul_zero,add_zero]
    ring
  · intro s hs
    have hsH : s ∈ Icc (a:ℝ) (a+h) := ⟨hs.1,hs.2.trans ht.2⟩
    have hqlo := activity_decay_lower G q a.coe_nonneg hs.1 Qstart
      (fun r hr ↦ by simpa using nx r ⟨hr.1,hr.2.trans hsH.2⟩ q)
    have hν : G.data.activity.ν=P.activity.ν := by rw [hd]; rfl
    rw [hν] at hqlo
    have hex : Real.exp (-P.activity.ν*h) ≤ Real.exp (-P.activity.ν*(s-a)) :=
      Real.exp_le_exp.mpr (by nlinarith [P.activity.ν_pos,hsH.2])
    have hqmin : Qmin ≤ mindActivity (G.state s) q := by
      dsimp [Qmin]; nlinarith [mul_le_mul_of_nonneg_left hex hQ.le]
    have hrlo := (physical_trace_window G p () a.coe_nonneg hs.1
      (fun r hr ↦ hx r ⟨hr.1,hr.2.trans hsH.2⟩ p)).1
    have hrate : G.data.rate ()=P.rate := by rw [hd]; rfl
    rw [hrate] at hrlo
    have hrmin : Rmin ≤ mindTrace (G.state s) p () := by
      have he := Real.exp_le_exp.mpr (show -P.rate*h ≤ -P.rate*(s-a) by
        nlinarith [P.rate_pos,hsH.2])
      have hh := mul_le_mul Rstart he (Real.exp_pos _).le
        (le_trans hR.le Rstart)
      dsimp [Rmin]; linarith
    have hsum : (∑ j ∈ Finset.univ.erase p,
      mindRelation (G.state s) q j*mindActivity (G.state s) j) ≤ Smax := by
      calc
        _ ≤ ∑ j ∈ Finset.univ.erase p, |mindRelation (G.state s) q j*mindActivity (G.state s) j|
          :=
          Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ j, K*X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Finset.univ)
          (fun _ _ _ ↦ mul_nonneg hK hX0.le) |>.trans' (Finset.sum_le_sum (fun j _ ↦ by
            have hxn : 0 ≤ mindActivity (G.state s) j := (G.realPath s).property.1 j
            rw [abs_mul,abs_of_nonneg hxn]
            exact mul_le_mul (hW s hsH q j).le (hx s hsH j)
              ((G.realPath s).property.1 j) hK))
        _ = Smax := by simp [Smax]; ring
    have hbrace : P.β*Qmin-(1-P.β)*Smax ≤ P.β*mindActivity (G.state s) q-
      (1-P.β)*∑ j ∈ Finset.univ.erase p,mindRelation (G.state s) q j*mindActivity (G.state s) j
        := by
      nlinarith [mul_le_mul_of_nonneg_left hqmin P.β_pos.le,
        mul_le_mul_of_nonneg_left hsum heps]
    dsimp only [Fmin,forcing]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrmin P.gain_pos.le) hbrace hF.le
      (mul_nonneg P.gain_pos.le ((G.realPath s).property.2 p ()))
  · intro s _
    dsimp [loss]
    exact mul_nonneg P.gain_pos.le (add_nonneg
      (mul_nonneg (mul_nonneg heps ((G.realPath s).property.2 p ())) ((G.realPath s).property.1
        p))
      (mul_nonneg P.β_pos.le ((G.realPath s).property.1 q)))
  · intro s hs
    have hsH : s ∈ Icc (a:ℝ) (a+h) := ⟨hs.1,hs.2.trans ht.2⟩
    have hm := mul_le_mul (hr s hsH p) (hx s hsH p) ((G.realPath s).property.1 p) hX0.le
    have hm' := mul_le_mul_of_nonneg_left hm heps
    have hq' := mul_le_mul_of_nonneg_left (hx s hsH q) P.β_pos.le
    dsimp only [loss,amax]
    apply mul_le_mul_of_nonneg_left _ P.gain_pos.le
    nlinarith
  · intro s hs
    simpa using nW s ⟨hs.1,hs.2.trans ht.2⟩ q p

end
end MindFormal.PageConsequences
