import MindFormal.Chapters.Ch11.PageConsequences.CoholdTransfer
import MindFormal.Chapters.Ch02.ListLearningBounds
import MindFormal.Tools.StepConvolution
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

private theorem decay_integral_bound {ν H : ℝ} (hν : 0 < ν) (_hH : 0 ≤ H) :
    (∫ s in (0:ℝ)..H, Real.exp (-ν*s)) ≤ 1/ν := by
  have hd (s : ℝ) : HasDerivAt (fun t ↦ Real.exp (-ν*t)/(-ν)) (Real.exp (-ν*s)) s := by
    simpa [hν.ne'] using (((hasDerivAt_id s).const_mul (-ν)).exp.div_const (-ν))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous fun s ↦ Real.exp (-ν*s)).intervalIntegrable 0 H)
  rw [he]
  simp only [mul_zero,Real.exp_zero]
  have hp := Real.exp_pos (-ν*H)
  apply (le_div_iff₀ hν).mpr
  field_simp
  nlinarith [show 0 < Real.exp (-(ν*H)) by positivity]

private theorem cohold_trace_window {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (q : ℝ≥0) (i : Fin N) (l : Λ) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state (q+t)) i l=expConv (G.data.rate l) (mindTrace (G.state q) i l)
      (fun s ↦ mindActivity (G.state (q+s)) i) t := by
  have hc : Continuous (fun s : ℝ ↦ mindTrace (G.state (q+s)) i l) := by
    unfold mindTrace
    fun_prop
  have hx : Continuous (fun s : ℝ ↦ mindActivity (G.state (q+s)) i) := by
    unfold mindActivity
    fun_prop
  have heq : ∀ s ∈ Icc (0:ℝ) t, mindTrace (G.state (q+s)) i l=mindTrace (G.state q) i l+
      ∫ u in (0:ℝ)..s,G.data.rate l*(mindActivity (G.state (q+u)) i-mindTrace (G.state (q+u)) i
        l) := by
    intro s hs
    have he := physicalGlobal_increment G (.inr (.inr (.inr (i,l)))) rfl q.coe_nonneg
      (by linarith [hs.1] : (q:ℝ) ≤ q+s)
    have hd0 (u : ℝ≥0) : G.driver u (.inr (.inr (.inr (i,l))))=0 := G.driver_trace u i l
    rw [hd0,hd0] at he
    simp only [assembledDrift,Sum.elim_inr,sub_self,add_zero] at he
    have shift := intervalIntegral.integral_comp_add_left
      (fun u ↦ G.data.rate l*(mindActivity (G.state u) i-mindTrace (G.state u) i l))
      (q:ℝ) (a := 0) (b := s)
    simp only [add_zero] at shift
    change mindTrace (G.state (q+s)) i l-mindTrace (G.state q) i l=_ at he
    rw [← shift] at he
    linarith
  have he := trace_retention ht (fun s ↦ mindActivity (G.state (q+s)) i)
    (fun s ↦ mindTrace (G.state (q+s)) i l) (hx.intervalIntegrable 0 t) hc.continuousOn
    (by simpa only [add_zero] using heq)
  rw [he,expConv_eq]
  simp only [add_zero]
  ring

/-- P1's entering activity and D4 trace relaxation, on the original physical
run. The integrated discrepancy is computed from the path and bounded from
entering errors, the complete target error and the activity innovation bill. -/
theorem cohold_relaxation {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (l : Λ) (hl : 0 < G.data.rate l)
    (q H : ℝ≥0) (a : Fin N → ℝ) {δx δr dT bx : ℝ}
    (hx : 0 ≤ δx) (hr : 0 ≤ δr) (hT : 0 ≤ dT) (hb : 0 ≤ bx)
    (entryX : ∀ i, |mindActivity (G.state q) i-a i| ≤ δx)
    (entryR : ∀ i, |mindTrace (G.state q) i l-a i| ≤ δr)
    (target : ∀ t ∈ Ioc (0:ℝ) H, ∀ i, |G.target i (q+t)-a i| ≤ dT)
    (noise : ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      |G.driver (q+t).toNNReal (.inr (.inl i))-G.driver q (.inr (.inl i))| ≤ bx) :
    (∫ t in (0:ℝ)..(H:ℝ), ‖mindActivity (G.state (q+t))-a‖+
      ‖(fun i ↦ mindTrace (G.state (q+t)) i l)-a‖) ≤
      2*δx/G.data.activity.ν+δr/G.data.rate l+2*H*(dT+4*bx) := by
  let φ := fun t ↦ ‖mindActivity (G.state (q+t))-a‖
  let ψ := fun t ↦ expConv (G.data.rate l) 0 φ t
  let r := fun t ↦ ‖(fun i ↦ mindTrace (G.state (q+t)) i l)-a‖
  have hc : Continuous φ := by unfold φ mindActivity; fun_prop
  have rc : Continuous r := by unfold r mindTrace; fun_prop
  have φnn (t) : 0 ≤ φ t := norm_nonneg _
  have ψnn (t) (ht : 0 ≤ t) : 0 ≤ ψ t := by
    dsimp [ψ,expConv]
    have hi : 0 ≤ ∫ s in (0:ℝ)..t, Real.exp (G.data.rate l*s)*φ s :=
      intervalIntegral.integral_nonneg ht (fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (φnn s))
    positivity
  have ψi : IntervalIntegrable ψ volume 0 H :=
    (expConv_integral (ν := G.data.rate l) (x₀ := 0) H.coe_nonneg
      (hc.intervalIntegrable 0 H)).1.continuousOn.intervalIntegrable
  have ac := PageReductions.Query.query_enclosure G q.coe_nonneg H.coe_nonneg hT le_rfl
    (by norm_num : (0:ℝ) < 1) hb hx a entryX (by
      intro t ht i
      have ht' : t-q ∈ Icc (0:ℝ) H := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
      simpa only [add_sub_cancel,Real.toNNReal_coe] using noise (t-q) ht' i)
    (by
      intro t ht i
      have ht' : t-q ∈ Ioc (0:ℝ) H := ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩
      simpa only [add_sub_cancel,zero_mul,add_zero] using target (t-q) ht' i)
  have ab (t) (ht : t ∈ Icc (0:ℝ) H) :
      φ t ≤ δx*Real.exp (-G.data.activity.ν*t)+(dT+4*bx) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simpa [φ] using ac t ht i
  have ai : (∫ t in (0:ℝ)..(H:ℝ), φ t) ≤ δx/G.data.activity.ν+H*(dT+4*bx) := by
    have he := intervalIntegral.integral_mono_on (μ := volume) H.coe_nonneg
      (hc.intervalIntegrable 0 H)
      ((by fun_prop : Continuous fun t ↦ δx*Real.exp
        (-G.data.activity.ν*t)+(dT+4*bx)).intervalIntegrable 0 H) ab
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t ↦ δx*Real.exp (-G.data.activity.ν*t)).intervalIntegrable
        0 H)
intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul] at he
    have hh := mul_le_mul_of_nonneg_left (decay_integral_bound G.data.activity.ν_pos
      H.coe_nonneg) hx
    calc
      _ ≤ δx*(∫ t in (0:ℝ)..(H:ℝ),Real.exp (-G.data.activity.ν*t))+H*(dT+4*bx) := he
      _ ≤ δx*(1/G.data.activity.ν)+H*(dT+4*bx) := add_le_add hh le_rfl
      _ = _ := by ring
  have ri (t) (ht : t ∈ Icc (0:ℝ) H) :
      r t ≤ δr*Real.exp (-G.data.rate l*t)+ψ t := by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hr (Real.exp_pos _).le) (ψnn t
      ht.1))).mpr
    intro i
    change |mindTrace (G.state (q+t)) i l-a i| ≤ _
    rw [cohold_trace_window G q i l ht.1]
    have he := PageReductions.Query.convolution_enclosure hl ht.1
      (fun s ↦ mindActivity (G.state (q+s)) i) φ
      ((by unfold mindActivity; fun_prop : Continuous fun s ↦ mindActivity (G.state (q+s))
        i).intervalIntegrable 0 t)
      (hc.intervalIntegrable 0 t) (entryR i) (by
        filter_upwards [] with s hs
        exact norm_le_pi_norm (mindActivity (G.state (q+s))-a) i)
    apply he.trans_eq
    dsimp [ψ,expConv]
    ring
  have psiBound : (∫ t in (0:ℝ)..(H:ℝ),ψ t) ≤ ∫ t in (0:ℝ)..(H:ℝ),φ t := by
    have he := Page.expConv_integral_abs_sub hl H.coe_nonneg
      (hc.intervalIntegrable 0 H) (g := fun _ ↦ 0) intervalIntegrable_const
    convert he using 1
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le H.coe_nonneg] at ht
      have hz : expConv (G.data.rate l) 0 (fun _ ↦ (0:ℝ)) t=0 := by simp [expConv]
      change ψ t=|expConv (G.data.rate l) 0 φ t-expConv (G.data.rate l) 0 (fun _ ↦ 0) t|
      rw [hz,sub_zero]
      exact (abs_of_nonneg (ψnn t ht.1)).symm
    · apply intervalIntegral.integral_congr
      intro t _
      simp only [sub_zero,abs_of_nonneg (φnn t)]
  have rBound : (∫ t in (0:ℝ)..(H:ℝ),r t) ≤ δr/G.data.rate l+
      ∫ t in (0:ℝ)..(H:ℝ),φ t := by
    have di : IntervalIntegrable (fun t ↦ δr*Real.exp (-G.data.rate l*t)) volume 0 H :=
      (by fun_prop : Continuous fun t ↦ δr*Real.exp (-G.data.rate l*t)).intervalIntegrable 0 H
    have he := intervalIntegral.integral_mono_on (μ := volume) H.coe_nonneg
      (rc.intervalIntegrable 0 H)
      (di.add ψi) ri
    rw [intervalIntegral.integral_add di ψi,intervalIntegral.integral_const_mul] at he
    have hh := mul_le_mul_of_nonneg_left (decay_integral_bound hl H.coe_nonneg) hr
    calc
      _ ≤ δr*(∫ t in (0:ℝ)..(H:ℝ),Real.exp (-G.data.rate l*t))+(∫ t in (0:ℝ)..(H:ℝ),ψ t) := he
      _ ≤ δr*(1/G.data.rate l)+(∫ t in (0:ℝ)..(H:ℝ),φ t) := add_le_add hh psiBound
      _ = _ := by ring
  change (∫ t in (0:ℝ)..(H:ℝ),φ t+r t) ≤ _
  rw [intervalIntegral.integral_add (hc.intervalIntegrable 0 H) (rc.intervalIntegrable 0 H)]
  have he : 2*δx/G.data.activity.ν=2*(δx/G.data.activity.ν) := by ring
  rw [he]
  linarith only [ai,rBound]

end
end MindFormal.PageConsequences
