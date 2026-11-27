import MindFormal.Run.RestartedActivity
import MindFormal.Tools.ForcedCorridor
import MindFormal.Equations.NativeRaceCertificate
import Mathlib.Topology.Order.IntermediateValue

set_option linter.style.header false

/-! A deterministic native IV/V transfer on one complete physical history.
The activity inequalities are premises of this helper, not a peg witness.
They must be proved on the same experiment's positive-mass event. -/
namespace MindFormal.PegAttempt
noncomputable section
open Set
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Every quiet coordinate stays below 1+2b on its original innovation
tube. The full self-including activity target is used only through its
universal bound, so no relation, value or focus coordinate is frozen. -/
theorem quiet_activity (R : PhysicalGlobalData N n T Λ) (i : Fin N) (H : ℝ≥0)
    {b : ℝ} (hb : 0 ≤ b) (hstart : mindActivity (R.state 0) i ≤ 1)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H,
      |R.driver t.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc (0 : ℝ) H, mindActivity (R.state t) i ≤ 1 + 2*b := by
  intro t ht
  have henc := R.activity_from_bounds i (a := 0) (t := t) (lo := 0) (hi := 1)
    (b := b) le_rfl ht.1 le_rfl (by norm_num) (by norm_num) hb
    (fun r _ ↦ ⟨(R.target_bounds i r).1,
      (R.target_bounds i r).2.le.trans (by linarith [R.data.activity.g_pos])⟩)
    (fun r hr ↦ by simpa only [Real.toNNReal_zero, R.driver_zero, Pi.zero_apply,
      sub_zero] using hnoise r ⟨hr.1,hr.2.trans ht.2⟩)
  have he : referenceActivity R.data.activity.ν 1 (mindActivity (R.state 0) i) t ≤ 1 := by
    unfold referenceActivity
    have hexp := Real.exp_pos (-R.data.activity.ν*t)
    nlinarith
  simp only [sub_zero] at henc
  linarith [henc.2]

/-- With the actual reads equal to activity, the two strict native
thresholds force thought before attempted action. All competing labels
are checked on the whole eligible interval; no act is assigned. -/
theorem thought_before_attempt (R : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hfocus : ∀ t i, R.reads.guards true (R.realPath t) i =
      mindActivity (R.state t) i - p)
    (hact : ∀ t i, R.reads.guards false (R.realPath t) i =
      if R.reads.outputs i then mindActivity (R.state t) i - q else -1)
    (hw : R.reads.outputs w = true)
    (hstart : mindActivity (R.state 0) w < p)
    (hrivals : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, i ≠ w →
      mindActivity (R.state t) i < p)
    (hrise : q ≤ mindActivity (R.state H) w) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ H ∧
      ((R.native H true).search 0).event = some (s,w) ∧
      ((R.native H false).search 0).event = some (t,w) ∧
      0 < mindActivity (R.state s) w := by
  have hquiet (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) (hi : i ≠ w) :
      R.reads.guards false (R.realPath t) i < 0 := by
    rw [hact]
    split_ifs <;> linarith [hrivals t ht i hi]
  have hqual : 0 ≤ R.reads.guards false (R.realPath H) w := by
    simp only [hact, hw, ite_true]
    linarith
  obtain ⟨t, ht, he⟩ := native_first_certificate ((R.native H false).search 0) w
    (L := 0) (U := H)
    (by rw [NativeSchedule.initial_release]; exact H.property) le_rfl
    (fun t h0 ht _ ↦ False.elim (not_lt_of_ge (by
      simpa only [NativeSchedule.initial_release] using h0) ht)) hqual (by
      intro t ht i hi hgi
      exact False.elim ((not_lt_of_ge hgi) (hquiet t ht i hi)))
  have hxt : q ≤ mindActivity (R.state t) w := by
    have hq := (((R.native H false).search 0).attained t w he).2.2
    simp only [hact, hw, ite_true] at hq
    linarith
  have hc : Continuous (fun t : ℝ ↦ mindActivity (R.state t) w) := by
    unfold mindActivity
    fun_prop
  obtain ⟨u, hu, hxu⟩ := intermediate_value_Icc ht.1 hc.continuousOn
    (show p ∈ Icc (mindActivity (R.state 0) w) (mindActivity (R.state t) w) from
      ⟨hstart.le, hpq.le.trans hxt⟩)
  change mindActivity (R.state u) w = p at hxu
  have hut : u < t := lt_of_le_of_ne hu.2 (by
    intro heq
    subst u
    linarith)
  have hqu : 0 ≤ R.reads.guards true (R.realPath u) w := by
    simp only [hfocus, hxu, sub_self, le_refl]
  obtain ⟨s, hs, hse⟩ := native_first_certificate ((R.native H true).search 0) w
    (L := 0) (U := u)
    (by rw [NativeSchedule.initial_release]; exact hu.1) (hu.2.trans ht.2)
    (fun t h0 ht _ ↦ False.elim (not_lt_of_ge (by
      simpa only [NativeSchedule.initial_release] using h0) ht)) hqu (by
      intro a ha i hi hgi
      rw [hfocus] at hgi
      have hri := hrivals a ⟨ha.1, ha.2.trans (hu.2.trans ht.2)⟩ i hi
      linarith)
  have hxs : p ≤ mindActivity (R.state s) w := by
    have hq := (((R.native H true).search 0).attained s w hse).2.2
    rw [hfocus] at hq
    linarith
  exact ⟨s,t,hs.1,hs.2.trans_lt hut,ht.2,hse,he,hp.trans_le hxs⟩

end
end MindFormal.PegAttempt
