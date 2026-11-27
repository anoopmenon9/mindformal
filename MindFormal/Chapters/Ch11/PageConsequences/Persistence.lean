import MindFormal.Example.PageReductions.QueryRelation
import MindFormal.Example.PageReductions.FlatQuiet
import MindFormal.Example.PageReductions.FlatNoise
import MindFormal.Run.TraceWindowBounds
import MindFormal.Chapters.Ch11.PageConsequences.Cohold
import MindFormal.Chapters.Ch02.ProbeActivityBounds
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- A restarted activity lower envelope uses the actual nonnegative target
and the actual monotone floor push. The left endpoint is never reset. -/
theorem activity_decay_lower {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) {a t Q b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hQ : Q ≤ mindActivity (G.state a) i)
    (noise : ∀ s ∈ Icc a t,
      |G.driver s.toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    Q*Real.exp (-G.data.activity.ν*(t-a))-2*b ≤ mindActivity (G.state t) i := by
  let y := fun s : ℝ ↦ Q*Real.exp (-G.data.activity.ν*(s-a))
  let yd := fun s : ℝ ↦ -G.data.activity.ν*y s
  have hy (s : ℝ) : HasDerivAt y (yd s) s := by
    convert (((hasDerivAt_id s).sub_const a).const_mul (-G.data.activity.ν)).exp.const_mul Q
      using 1 <;>
      dsimp only [yd,y,id_eq] ; ring
  have hyc : Continuous y := by dsimp [y]; fun_prop
  have hyd : Continuous yd := by dsimp [yd]; fun_prop
  let drift := fun s ↦ G.data.activity.ν*(G.target i s-mindActivity (G.state s) i)
  have hi : IntervalIntegrable drift volume a t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) ha hat
  have hb := barrier_upper_le hat (fun s ↦ y s-mindActivity (G.state s) i)
    (fun s ↦ yd s-drift s) (fun _ ↦ 0)
    (fun s ↦ -(G.driver s.toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i))))
    (hyc.continuousOn.sub ((continuous_apply _).comp G.state.continuous).continuousOn)
    ((hyd.intervalIntegrable a t).sub hi) intervalIntegrable_const (fun _ _ ↦ le_rfl)
    (fun s hs ↦ by rw [abs_neg]; exact noise s hs) (by
      intro s hs _
      have hyint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hy z)
        (hyd.intervalIntegrable s t)
      have hinc := G.activity_increment i (ha.trans hs.1) hs.2
      have href := physicalGlobal_reflection_field G i
      have hp := href.2.2.1 (mem_Ici.mpr (ha.trans hs.1))
        (mem_Ici.mpr (ha.trans hat)) hs.2
      have hisub := intervalIntegral.integral_sub (hyd.intervalIntegrable s t)
        (hi.mono_set (by
          rw [uIcc_of_le hs.2,uIcc_of_le hat]
          exact Icc_subset_Icc hs.1 le_rfl))
      rw [hisub,hyint]
      dsimp only [drift] at *
      linarith) (by
      intro s _ hs
      have hn := (G.target_bounds i s).1
      dsimp only [yd,drift] at *
      nlinarith [G.data.activity.ν_pos]) (by simpa [y] using hQ)
  simp only [intervalIntegral.integral_zero] at hb
  dsimp only [y] at hb
  linarith

/-- The comparison for II needs only the complete scalar forcing and loss
bounds. Its two-noise cost follows by a barrier, including signed links. -/
theorem relation_forcing_lower {N : ℕ} (G : PhysicalGlobalData N 1 Unit Unit)
    (q p : Fin N) {a t w0 F A b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hw0 : 0 ≤ w0) (hA : 0 < A) (hF : 0 ≤ F)
    (start : w0 ≤ mindRelation (G.state a) q p)
    (forcing loss : ℝ → ℝ)
    (split : ∀ s ∈ Ioc a t,
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (q,p)) =
        forcing s-loss s*mindRelation (G.state s) q p)
    (force : ∀ s ∈ Icc a t, F ≤ forcing s)
    (loss0 : ∀ s ∈ Icc a t, 0 ≤ loss s)
    (lossA : ∀ s ∈ Icc a t, loss s ≤ A)
    (noise : ∀ s ∈ Icc a t,
      |G.driver s.toNNReal (.inl (q,p))-G.driver a.toNNReal (.inl (q,p))| ≤ b) :
    w0*Real.exp (-A*(t-a))+(F/A)*(1-Real.exp (-A*(t-a)))-2*b ≤
      mindRelation (G.state t) q p := by
  let y := fun s : ℝ ↦ w0*Real.exp (-A*(s-a))+(F/A)*(1-Real.exp (-A*(s-a)))
  let yd := fun s : ℝ ↦ F-A*y s
  have hy (s : ℝ) : HasDerivAt y (yd s) s := by
    have he := (((hasDerivAt_id s).sub_const a).const_mul (-A)).exp
    convert (he.const_mul w0).add ((hasDerivAt_const s (1:ℝ)).sub he |>.const_mul (F/A)) using 1
    · funext z
      dsimp only [y,id_eq,Pi.add_apply,Pi.sub_apply]
    · dsimp only [yd,y,id_eq]
      field_simp [hA.ne']
      ring
  have hyc : Continuous y := by dsimp [y]; fun_prop
  have hyd : Continuous yd := by dsimp [yd]; fun_prop
  let drift := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (q,p))
  have hi := physicalGlobal_drift_coordinate_integrable G (.inl (q,p)) ha hat
  have hb := barrier_upper_le hat (fun s ↦ y s-mindRelation (G.state s) q p)
    (fun s ↦ yd s-drift s) (fun _ ↦ 0)
    (fun s ↦ -(G.driver s.toNNReal (.inl (q,p))-G.driver a.toNNReal (.inl (q,p))))
    (hyc.continuousOn.sub ((continuous_apply _).comp G.state.continuous).continuousOn)
    ((hyd.intervalIntegrable a t).sub hi) intervalIntegrable_const (fun _ _ ↦ le_rfl)
    (fun s hs ↦ by rw [abs_neg]; exact noise s hs) (by
      intro s hs _
      have hyint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hy z)
        (hyd.intervalIntegrable s t)
      have hinc := physicalGlobal_increment G (.inl (q,p)) rfl (ha.trans hs.1) hs.2
      have hisub := intervalIntegral.integral_sub (hyd.intervalIntegrable s t)
        (hi.mono_set (by
          rw [uIcc_of_le hs.2,uIcc_of_le hat]
          exact Icc_subset_Icc hs.1 le_rfl))
      rw [hisub,hyint]
      change mindRelation (G.state t) q p-mindRelation (G.state s) q p=_ at hinc
      linarith) (by
      intro s hs hpos
      have hsa : a < s := by
        by_contra hn
        have he : s=a := le_antisymm (le_of_not_gt hn) hs.1
        subst s
        have hz : y a=w0 := by simp [y]
        rw [hz] at hpos
        linarith
      have hy0 : 0 ≤ y s := by
        dsimp [y]
        have he : Real.exp (-A*(s-a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        positivity
      have hm := mul_le_mul_of_nonneg_left (by linarith : mindRelation (G.state s) q p ≤ y s)
        (loss0 s hs)
      have hn := mul_le_mul_of_nonneg_right (lossA s hs) hy0
      dsimp only [yd,drift]
      rw [split s ⟨hsa,hs.2⟩]
      linarith [force s hs]) (by simpa [y] using start)
  simp only [intervalIntegral.integral_zero] at hb
  dsimp only [y] at hb
  linarith

/-- Exact separation of the queried sender from all other predictors.
The effective drive, both II writers and the sender trace remain explicit. -/
theorem persistence_split {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (hsat : P.saturated=false) (z : MindState (Fin N) 1 Unit Unit)
    (u focus : Fin N → ℝ) (q p : Fin N) :
    assembledDrift (canonicalPresenceData (PageReductions.Flat.mind P).drift) u focus z (.inl
      (q,p)) =
      P.gain*mindTrace z p ()*((1-P.β)*
        (u q+P.focus*focus q-∑ j ∈ Finset.univ.erase p,mindRelation z q j*mindActivity z j)+
          P.β*mindActivity z q)-
      P.gain*((1-P.β)*mindTrace z p ()*mindActivity z p+P.β*mindActivity z q)*mindRelation z q p
        := by
  classical
  have he := Finset.sum_erase_add (s := Finset.univ)
    (f := fun j ↦ mindRelation z q j*mindActivity z j) (Finset.mem_univ p)
  change ((1-P.β)*(PageReductions.Flat.mind P).drift.presence (mindTrace z p)*
    (u q+P.focus*focus q-∑ j,mindRelation z q j*mindActivity z j)+
    P.β*mindActivity z q*((PageReductions.Flat.mind P).drift.presence (mindTrace z p)-
      mindRelation z q p))*P.gain=_
  change ((1-P.β)*PageFamily.presence P.saturated (mindTrace z p)*
    (u q+P.focus*focus q-∑ j,mindRelation z q j*mindActivity z j)+
    P.β*mindActivity z q*(PageFamily.presence P.saturated (mindTrace z p)-
      mindRelation z q p))*P.gain=_
  simp only [hsat,PageFamily.presence,Bool.false_eq_true,ite_false]
  rw [← he]
  ring

end
end MindFormal.PageConsequences
