import MindFormal.Chapters.Ch04.MovingDerivatives
import MindFormal.Chapters.Ch04.ClauseProofs
import MindFormal.Run.FullReferenceEvent
import MindFormal.Run.SupportRecords
import MindFormal.Tools.ReflectedExit
import MindFormal.Chapters.Ch20.CaptureBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- A scalar exponential supersolution bounds both row sums of the already
proved cooperative propagator. The comparison argument is imported. -/
theorem cooperative_row_sums {m1 m2 g1 g2 B t : ℝ}
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hB1 : m1+g1 ≤ B) (hB2 : m2+g2 ≤ B) (ht : 0 ≤ t) :
    coopExp11 m1 m2 g1 g2 t+coopExp12 m1 m2 g1 g2 t ≤ Real.exp (B*t) ∧
    coopExp21 m1 m2 g1 g2 t+coopExp22 m1 m2 g1 g2 t ≤ Real.exp (B*t) := by
  let Z := fun s : ℝ ↦ Real.exp (B*s)
  have hc : Continuous Z := by dsimp [Z]; fun_prop
  have hd (s : ℝ) : HasDerivAt Z (B*Z s) s := by
    simpa only [Z,mul_comm,mul_one,id_eq] using (((hasDerivAt_id s).const_mul B).exp)
  have hi (s : ℝ) : Z s = 1+∫ u in (0 : ℝ)..s,B*Z u := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hd u) ((hc.const_mul B).intervalIntegrable 0 s)
    simpa only [Z,mul_zero,Real.exp_zero,add_comm] using (eq_add_of_sub_eq he.symm)
  have h := cooperative_comparison (μ₁ := m1) (μ₂ := m2)
    (ex := 0) (ew := 0) hg1 hg2 ht Z Z (fun s ↦ B*Z s) (fun s ↦ B*Z s)
    ((hc.const_mul B).intervalIntegrable _ _) ((hc.const_mul B).intervalIntegrable _ _)
    (fun s _ ↦ hi s) (fun s _ ↦ hi s)
    (fun s _ ↦ by have hp := Real.exp_pos (B*s); change -m1*Z s+g1*Z s-0 ≤ B*Z s; nlinarith)
    (fun s _ ↦ by have hp := Real.exp_pos (B*s); change g2*Z s-m2*Z s-0 ≤ B*Z s; nlinarith)
  simpa only [sub_zero,mul_one,mul_zero,add_zero,intervalIntegral.integral_zero] using h

/-- EW5's raw-innovation allowance, with its printed constant. Removing
the cumulative innovations leaves absolutely continuous coordinates, to
which the existing cooperative comparison applies. No adapted stochastic
product is averaged and no coefficient on the actual path is frozen. -/
theorem cooperative_noise_growth {m1 m2 g1 g2 ex ew varpi t chi : ℝ}
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi) (ht : 0 ≤ t)
    (X U DX DU nx nu : ℝ → ℝ)
    (hDX : IntervalIntegrable DX volume 0 t) (hDU : IntervalIntegrable DU volume 0 t)
    (hX : ∀ s ∈ Icc 0 t, X s = chi*growthDirection m1 m2 g1 g2+
      (∫ u in (0 : ℝ)..s,DX u)+nx s)
    (hU : ∀ s ∈ Icc 0 t, U s = chi+(∫ u in (0 : ℝ)..s,DU u)+nu s)
    (hloX : ∀ s ∈ Icc 0 t, -m1*X s+g1*U s-ex ≤ DX s)
    (hloU : ∀ s ∈ Icc 0 t, g2*X s-m2*U s-ew ≤ DU s)
    (hnx : ∀ s ∈ Icc 0 t, |nx s| ≤ varpi)
    (hnu : ∀ s ∈ Icc 0 t, |nu s| ≤ varpi) :
    let B := max (m1+g1) (m2+g2)
    let error := (max ex ew*t+varpi*(1+B*t))*Real.exp (B*t)
    chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ≤ X t ∧
    chi*Real.exp (growthRate m1 m2 g1 g2*t)-error ≤ U t := by
  let B := max (m1+g1) (m2+g2)
  let cost := max ex ew+B*varpi
  have hB1 : m1+g1 ≤ B := le_max_left _ _
  have hB2 : m2+g2 ≤ B := le_max_right _ _
  have hB : 0 ≤ B := (add_nonneg hm1 hg1.le).trans hB1
  have hcost : 0 ≤ cost := add_nonneg (hex.trans (le_max_left _ _)) (mul_nonneg hB hv)
  let eX := ex+(m1+g1)*varpi
  let eU := ew+(m2+g2)*varpi
  have heX : eX ≤ cost := add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right hB1 hv)
  have heU : eU ≤ cost := add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_right hB2 hv)
  have hc := cooperative_comparison (μ₁ := m1) (μ₂ := m2) (ex := eX) (ew := eU)
    (X0 := chi*growthDirection m1 m2 g1 g2) (U0 := chi)
    hg1 hg2 ht (fun s ↦ X s-nx s) (fun s ↦ U s-nu s) DX DU hDX hDU
    (fun s hs ↦ by have hx := hX s hs; linarith)
    (fun s hs ↦ by have hu := hU s hs; linarith)
    (fun s hs ↦ by
      obtain ⟨hxl,hxu⟩ := abs_le.mp (hnx s hs)
      obtain ⟨hul,huu⟩ := abs_le.mp (hnu s hs)
      have hl := hloX s hs
      dsimp only [eX]
      nlinarith [mul_le_mul_of_nonneg_left hxu hm1,mul_le_mul_of_nonneg_left hul hg1.le])
    (fun s hs ↦ by
      obtain ⟨hxl,hxu⟩ := abs_le.mp (hnx s hs)
      obtain ⟨hul,huu⟩ := abs_le.mp (hnu s hs)
      have hl := hloU s hs
      dsimp only [eU]
      nlinarith [mul_le_mul_of_nonneg_left hxl hg2.le,mul_le_mul_of_nonneg_left huu hm2])
  have hd := fun s ↦ coopExp_hasDerivAt (μ₁ := m1) (μ₂ := m2) hg1 hg2 s
  have continuousEntry (f : ℝ → ℝ) (hf : ∀ s, DifferentiableAt ℝ f s) : Continuous f :=
    continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt
  have hc11 := continuousEntry _ (fun s ↦ (hd s).1.differentiableAt)
  have hc12 := continuousEntry _ (fun s ↦ (hd s).2.1.differentiableAt)
  have hc21 := continuousEntry _ (fun s ↦ (hd s).2.2.1.differentiableAt)
  have hc22 := continuousEntry _ (fun s ↦ (hd s).2.2.2.differentiableAt)
  have integralBound (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
      (hpos : ∀ s ∈ Icc 0 t, 0 ≤ a s ∧ 0 ≤ b s)
      (hrow : ∀ s ∈ Icc 0 t, a s+b s ≤ Real.exp (B*s)) :
      (∫ s in (0 : ℝ)..t,a s*eX+b s*eU) ≤ cost*t*Real.exp (B*t) := by
    have he := intervalIntegral.integral_mono_on (μ := volume) (f := fun s ↦ a s*eX+b s*eU) ht
      (((ha.mul continuous_const).add (hb.mul continuous_const)).intervalIntegrable 0 t)
      (intervalIntegrable_const (c := cost*Real.exp (B*t))) (fun s hs ↦ by
        calc
          _ ≤ (a s+b s)*cost := by nlinarith [mul_le_mul_of_nonneg_left heX (hpos s hs).1,
            mul_le_mul_of_nonneg_left heU (hpos s hs).2]
          _ ≤ Real.exp (B*s)*cost := mul_le_mul_of_nonneg_right (hrow s hs) hcost
          _ ≤ Real.exp (B*t)*cost := mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hB)) hcost
          _ = _ := mul_comm _ _)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_assoc,mul_left_comm] using he
  have hi1 := integralBound _ _ hc11 hc12
    (fun s hs ↦ ⟨(coopExp_nonneg hg1 hg2 hs.1).1,(coopExp_nonneg hg1 hg2 hs.1).2.1⟩)
    (fun s hs ↦ (cooperative_row_sums hm1 hm2 hg1 hg2 hB1 hB2 hs.1).1)
  have hi2 := integralBound _ _ hc21 hc22
    (fun s hs ↦ ⟨(coopExp_nonneg hg1 hg2 hs.1).2.2.1,(coopExp_nonneg hg1 hg2 hs.1).2.2.2⟩)
    (fun s hs ↦ (cooperative_row_sums hm1 hm2 hg1 hg2 hB1 hB2 hs.1).2)
  have he := coopExp_eigen (μ₁ := m1) (μ₂ := m2) hg1 hg2 t
  simp only [sub_zero] at hc
  have he1 : coopExp11 m1 m2 g1 g2 t*(chi*growthDirection m1 m2 g1 g2)+
      coopExp12 m1 m2 g1 g2 t*chi = chi*Real.exp (growthRate m1 m2 g1 g2*t)*
        growthDirection m1 m2 g1 g2 := by linear_combination chi*he.1
  have he2 : coopExp21 m1 m2 g1 g2 t*(chi*growthDirection m1 m2 g1 g2)+
      coopExp22 m1 m2 g1 g2 t*chi = chi*Real.exp (growthRate m1 m2 g1 g2*t) := by
    linear_combination chi*he.2
  rw [he1,he2] at hc
  have hnxt := (abs_le.mp (hnx t ⟨ht,le_rfl⟩)).1
  have hnut := (abs_le.mp (hnu t ⟨ht,le_rfl⟩)).1
  have hexp : 1 ≤ Real.exp (B*t) := Real.one_le_exp (mul_nonneg hB ht)
  change chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-
      (max ex ew*t+varpi*(1+B*t))*Real.exp (B*t) ≤ X t ∧ _
  dsimp only [cost] at hi1 hi2
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hexp hv]

open Classical in
/-- Complete native coordinate sections; all remaining coordinates and the
actual returned input and focus mode are retained. -/
def examinationSection {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t x w : ℝ)
    (k : CoordinateIndex (Fin N) n T Λ) : ℝ :=
  assembledDrift G.data (G.input t) (G.pulse t)
    (Function.update (Function.update (G.state t) (.inr (.inl i)) x) (.inl (i,j)) w) k

theorem examinationSection_self {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ)
    (k : CoordinateIndex (Fin N) n T Λ) :
    examinationSection G i j t (G.x t i) (G.W t i j) k =
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) k := by
  simp only [examinationSection,PhysicalGlobalData.x,PhysicalGlobalData.W,
    mindActivity,mindRelation,Function.update_eq_self]

/-- EW4--EW5 on every complete native history, with the ordinary floor.
P: E, omega and the selected activity/link. E: the full coordinate-section
derivative and base bounds, complete upper enclosure, initial eigenvector,
raw innovation bounds and strictly positive printed EW5 lower margins.
The lower-face exit and the selected coordinate's floor push are derived.
No gain, value, focus, act or incoming branch is held. -/
theorem movingExamination_protected_growth
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H xs ws xm wm m1 m2 g1 g2 ex ew varpi chi : ℝ}
    (hH : 0 ≤ H) (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 i-xs = chi*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 i j-ws = chi)
    (h_caps : ∀ t ∈ Icc 0 H, (E.supportHistory ω).x t i ≤ xm ∧
      (E.supportHistory ω).W t i j ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t xs w (.inr (.inl i))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t xs w (.inl (i,j))))
    (h_dw : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t x ws (.inr (.inl i))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t x ws (.inl (i,j))))
    (h_base : ∀ t ∈ Icc 0 H,
      -ex ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inr (.inl i)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inl (i,j)))
    (h_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)-error) :
    ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      (chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ≤
        (E.supportHistory ω).x t i-xs) ∧
      (chi*Real.exp (growthRate m1 m2 g1 g2*t)-error ≤ (E.supportHistory ω).W t i j-ws) ∧
      (E.supportHistory ω).realPush t i = 0 := by
  let G := E.supportHistory ω
  let X := fun t ↦ G.x t i-xs
  let U := fun t ↦ G.W t i j-ws
  let DX := fun t ↦ assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inr (.inl i))
  let DU := fun t ↦ assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))
  have hxc : Continuous X := ((continuous_apply _).comp G.state.continuous).sub continuous_const
  have huc : Continuous U := ((continuous_apply _).comp G.state.continuous).sub continuous_const
  have h0x : 0 < X 0 := by
    have hp := (h_positive 0 ⟨le_rfl,hH⟩).1
    simp only [mul_zero,Real.exp_zero,mul_one,zero_add,add_zero] at hp
    change 0 < G.x 0 i-xs
    rw [h_start.1]
    linarith
  have h0u : 0 < U 0 := by
    have hp := (h_positive 0 ⟨le_rfl,hH⟩).2
    simp only [mul_zero,Real.exp_zero,mul_one,zero_add,add_zero] at hp
    change 0 < G.W 0 i j-ws
    rw [h_start.2]
    linarith
  have comparison (t : ℝ) (ht : t ∈ Icc 0 H)
      (h_lower : ∀ s ∈ Icc 0 t, 0 ≤ X s ∧ 0 ≤ U s) := by
    have hp (s : ℝ) (hs : s ∈ Icc 0 t) : G.realPush s i = 0 := by
      have hf := physicalGlobal_reflection_field G i
      have he := hf.2.2.2 0 s le_rfl hs.1 (fun v hv ↦ by
        have hl := (h_lower v ⟨hv.1,hv.2.trans hs.2⟩).1
        change 0 < G.x v i
        dsimp only [X] at hl
        linarith)
      exact he.symm.trans hf.1
    have hx (s : ℝ) (hs : s ∈ Icc 0 t) : X s = chi*growthDirection m1 m2 g1 g2+
        (∫ u in (0 : ℝ)..s,DX u)+G.driver s.toNNReal (.inr (.inl i)) := by
      have he := physicalGlobal_coordinate_equation G s hs.1 (.inr (.inl i))
      dsimp only at he
      rw [hp s hs] at he
      change G.x s i = G.x 0 i+(∫ u in (0 : ℝ)..s,DX u)+_+0 at he
      dsimp only [X]
      linarith [h_start.1]
    have hu (s : ℝ) (hs : s ∈ Icc 0 t) : U s = chi+
        (∫ u in (0 : ℝ)..s,DU u)+G.driver s.toNNReal (.inl (i,j)) := by
      have he := physicalGlobal_coordinate_equation G s hs.1 (.inl (i,j))
      change G.W s i j = G.W 0 i j+(∫ u in (0 : ℝ)..s,DU u)+_+0 at he
      dsimp only [U]
      linarith [h_start.2]
    have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
        -m1*X s+g1*U s-ex ≤ DX s ∧ g2*X s-m2*U s-ew ≤ DU s := by
      have hsH : s ∈ Icc 0 H := ⟨hs.1,hs.2.trans ht.2⟩
      have hxrect : G.x s i ∈ Icc xs xm := ⟨by have := (h_lower s hs).1; dsimp [X] at this; linarith,(h_caps s hsH).1⟩
      have hwrect : G.W s i j ∈ Icc ws wm := ⟨by have := (h_lower s hs).2; dsimp [U] at this; linarith,(h_caps s hsH).2⟩
      have hxleg := h_dx s hsH _ hxrect _ hwrect
      have hwleg := h_dw s hsH xs ⟨le_rfl,hxrect.1.trans hxrect.2⟩ _ hwrect
      change -m1*(G.x s i-xs)+g1*(G.W s i j-ws)-ex ≤
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inl i)) ∧
        g2*(G.x s i-xs)-m2*(G.W s i j-ws)-ew ≤
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j))
      rw [← examinationSection_self G i j s (.inr (.inl i)),
        ← examinationSection_self G i j s (.inl (i,j))]
      exact ⟨by linarith [hxleg.1,hwleg.1,(h_base s hsH).1],
        by linarith [hxleg.2,hwleg.2,(h_base s hsH).2]⟩
    have he := cooperative_noise_growth hm1 hm2 hg1 hg2 hex hv ht.1 X U DX DU
      (fun s ↦ G.driver s.toNNReal (.inr (.inl i)))
      (fun s ↦ G.driver s.toNNReal (.inl (i,j)))
      (physicalGlobal_drift_coordinate_integrable G _ le_rfl ht.1)
      (physicalGlobal_drift_coordinate_integrable G _ le_rfl ht.1) hx hu
      (fun s hs ↦ (hd s hs).1) (fun s hs ↦ (hd s hs).2)
      (fun s hs ↦ (h_noise s ⟨hs.1,hs.2.trans ht.2⟩).1)
      (fun s hs ↦ (h_noise s ⟨hs.1,hs.2.trans ht.2⟩).2)
    exact And.intro he (hp t ⟨ht.1,le_rfl⟩)
  have h_all : ∀ t ∈ Icc 0 H, 0 < X t ∧ 0 < U t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t,htH,hbad⟩ := hnot
    have hbad' : min (X t) (U t) ≤ 0 := by
      by_cases hx : 0 < X t
      · exact (min_le_right _ _).trans (hbad hx)
      · exact (min_le_left _ _).trans (le_of_not_gt hx)
    let b := min (X 0) (U 0)
    have hb : 0 < b := lt_min h0x h0u
    let path : C(HorizonTime H,Unit → ℝ) :=
      ⟨fun s _ ↦ max 0 (b-min (X s) (U s)),by fun_prop⟩
    have hpath (s : HorizonTime H) : ‖path s‖ = max 0 (b-min (X s) (U s)) := by
      change ‖fun _ : Unit ↦ max 0 (b-min (X s) (U s))‖ = _
      rw [pi_norm_const,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    obtain ⟨T,hT,hTeq,hpre⟩ := continuousPath_first_exit hH path
      (by rw [hpath]; simpa only [b,sub_self,max_self] using hb)
      ⟨⟨t,htH⟩,by rw [hpath]; exact le_max_of_le_right (by linarith)⟩
    rw [hpath] at hTeq
    have hTmin : min (X T) (U T) = 0 := by
      rcases le_total (0 : ℝ) (b-min (X T) (U T)) with he|he
      · rw [max_eq_right he] at hTeq
        linarith
      · rw [max_eq_left he] at hTeq
        linarith
    have hlow : ∀ s ∈ Icc 0 (T : ℝ), 0 ≤ X s ∧ 0 ≤ U s := by
      intro s hs
      have hp := hpre ⟨s,hs.1,hs.2.trans T.property.2⟩ hs.2
      rw [hpath] at hp
      have hm : 0 ≤ min (X s) (U s) := by linarith [le_max_right (0 : ℝ) (b-min (X s) (U s))]
      exact le_min_iff.mp hm
    have hc := (comparison T T.property hlow).1
    have hpos := h_positive T T.property
    have hx : 0 < X T := hpos.1.trans_le hc.1
    have hu : 0 < U T := hpos.2.trans_le hc.2
    exact (ne_of_gt (lt_min hx hu)) hTmin
  intro t ht
  have hc := comparison t ht (fun s hs ↦
    ⟨(h_all s ⟨hs.1,hs.2.trans ht.2⟩).1.le,(h_all s ⟨hs.1,hs.2.trans ht.2⟩).2.le⟩)
  exact ⟨hc.1.1,hc.1.2,hc.2⟩

/-- Complete score margins at renewal instants determine the native clock;
no release, focus event or pulse sequence is supplied. -/
theorem examination_native_renewal
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0) (c : Bool) (i : Fin N)
    (h_qual : ∀ k : ℕ, (k : ℝ)*E.mind.pause c ≤ H →
      0 ≤ (E.supportHistory ω).reads.guards c
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause c)) i)
    (h_wins : ∀ k : ℕ, (k : ℝ)*E.mind.pause c ≤ H → ∀ j, j ≠ i →
      0 ≤ (E.supportHistory ω).reads.guards c
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause c)) j →
      (E.supportHistory ω).reads.scores c
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause c)) j <
      (E.supportHistory ω).reads.scores c
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause c)) i) :
    ∀ k : ℕ, (k : ℝ)*E.mind.pause c ≤ H →
      ((E.supportHistory ω).native H c).release k = (k : ℝ)*E.mind.pause c ∧
      E.supportRecord H c k ω = ((k : ℝ)*E.mind.pause c,Sum.inl i) := by
  let G := E.supportHistory ω
  let S := G.native H c
  have step (k : ℕ) (hk : (k : ℝ)*E.mind.pause c ≤ H)
      (hr : S.release k = (k : ℝ)*E.mind.pause c) :
      (S.search k).event = some ((k : ℝ)*E.mind.pause c,i) := by
    obtain ⟨t,ht,he⟩ := native_first_certificate (S.search k) i
      (by rw [hr]) hk
      (fun t hrt htl _ ↦ False.elim ((not_lt_of_ge (hr ▸ hrt)) htl))
      (h_qual k hk) (fun t ht j hj hq ↦ by
        have he : t = (k : ℝ)*E.mind.pause c := le_antisymm ht.2 ht.1
        subst t
        exact ⟨h_qual k hk,h_wins k hk j hj hq⟩)
    have heq : t = (k : ℝ)*E.mind.pause c := le_antisymm ht.2 ht.1
    simpa only [heq] using he
  have all (k : ℕ) : (k : ℝ)*E.mind.pause c ≤ H →
      S.release k = (k : ℝ)*E.mind.pause c ∧
      (S.search k).event = some ((k : ℝ)*E.mind.pause c,i) := by
    induction k with
    | zero =>
      intro hk
      have hr : S.release 0 = (0 : ℕ)*E.mind.pause c := by simpa using S.initial_release
      exact ⟨hr,step 0 hk hr⟩
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ)*E.mind.pause c ≤ H := by
        norm_num only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hk
        linarith [E.admission.pause_positive c]
      have he := S.next_release k _ i (ih hk').2
      have hpa : G.pause c = E.mind.pause c := by cases c <;> rfl
      have hr : S.release (k+1) = ((k+1 : ℕ) : ℝ)*E.mind.pause c := by
        calc
          _ = (k : ℝ)*E.mind.pause c+G.pause c := he
          _ = _ := by rw [hpa]; push_cast; ring
      exact ⟨hr,step (k+1) hk hr⟩
  intro k hk
  exact ⟨(all k hk).1,(E.support_record_event_iff H c k ω _ i).mpr (all k hk).2⟩

/-- EW4--EW6 with native returns and separate advantage margins. P: every
admitted own-noise experiment and selected/rival rows. E: all the integrated
coordinate, base, enclosure, noise and positive lower-face margins of the
protected comparison; complete rival target/write caps and innovations;
awareness, qualification and unique-priority score margins at renewal times.
Both printed advantage bounds, each independent positive-margin implication,
and the actual native IV records and releases are derived. Sensed V acts,
all gain/value histories and every pool contributor remain live. -/
theorem movingExamination_native_advantages
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {H xs ws xm wm m1 m2 g1 g2 ex ew varpi chi : ℝ}
    (hH : 0 ≤ H) (hxs : 0 < xs)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hex : 0 ≤ ex) (hv : 0 ≤ varpi)
    (h_start : (E.supportHistory ω).x 0 i-xs = chi*growthDirection m1 m2 g1 g2 ∧
      (E.supportHistory ω).W 0 i j-ws = chi)
    (h_caps : ∀ t ∈ Icc 0 H, (E.supportHistory ω).x t i ≤ xm ∧
      (E.supportHistory ω).W t i j ≤ wm)
    (h_dx : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (-m1*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t xs w (.inr (.inl i))) ∧
      (g2*(x-xs) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t xs w (.inl (i,j))))
    (h_dw : ∀ t ∈ Icc 0 H, ∀ x ∈ Icc xs xm, ∀ w ∈ Icc ws wm,
      (g1*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inr (.inl i))-
        examinationSection (E.supportHistory ω) i j t x ws (.inr (.inl i))) ∧
      (-m2*(w-ws) ≤ examinationSection (E.supportHistory ω) i j t x w (.inl (i,j))-
        examinationSection (E.supportHistory ω) i j t x ws (.inl (i,j))))
    (h_base : ∀ t ∈ Icc 0 H,
      -ex ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inr (.inl i)) ∧
      -ew ≤ examinationSection (E.supportHistory ω) i j t xs ws (.inl (i,j)))
    (h_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ varpi ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ varpi)
    (h_positive : ∀ t ∈ Icc 0 H,
      let error := (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)*growthDirection m1 m2 g1 g2-error ∧
      0 < chi*Real.exp (growthRate m1 m2 g1 g2*t)-error)
    (rival : Fin N) (targetCap rivalWrite nx nw : ℝ)
    (hnx : 0 ≤ nx)
    (h_target_rival : ∀ t ∈ Icc 0 H, (E.supportHistory ω).target rival t ≤ targetCap)
    (h_write_rival : ∀ t ∈ Icc 0 H,
      assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t) (.inl (rival,j)) ≤ rivalWrite)
    (h_rival_noise : ∀ t ∈ Icc 0 H,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl rival))| ≤ nx ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (rival,j))| ≤ nw)
    (h_qual : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i)
    (h_wins : ∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H → ∀ d, d ≠ i →
      0 ≤ (E.supportHistory ω).reads.guards true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d →
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) d <
      (E.supportHistory ω).reads.scores true
        ((E.supportHistory ω).realPath ((k : ℝ)*E.mind.pause true)) i) :
    let G := E.supportHistory ω
    let error := fun t ↦ (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)
    let ax := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-
      error t-(targetCap+(G.x 0 rival-targetCap)*Real.exp (-G.data.activity.ν*t)+2*nx-G.x 0 rival)
    let aw := fun t ↦ chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-error t-(rivalWrite*t+nw)
    (∀ t ∈ Icc 0 H,
      ax t ≤ (G.x t i-G.x t rival)-(G.x 0 i-G.x 0 rival) ∧
      aw t ≤ (G.W t i j-G.W t rival j)-(G.W 0 i j-G.W 0 rival j) ∧
      (0 < ax t → G.x 0 i-G.x 0 rival < G.x t i-G.x t rival) ∧
      (0 < aw t → G.W 0 i j-G.W 0 rival j < G.W t i j-G.W t rival j)) ∧
    (∀ k : ℕ, (k : ℝ)*E.mind.pause true ≤ H →
      (G.native H true).release k = (k : ℝ)*E.mind.pause true ∧
      E.supportRecord ⟨H,hH⟩ true k ω = ((k : ℝ)*E.mind.pause true,Sum.inl i)) := by
  dsimp only
  let G := E.supportHistory ω
  have hg := movingExamination_protected_growth E ω i j hH hxs hm1 hm2 hg1 hg2 hex hv
    h_start h_caps h_dx h_dw h_base h_noise h_positive
  refine ⟨?_,examination_native_renewal E ω ⟨H,hH⟩ true i h_qual h_wins⟩
  intro t ht
  have hx := (Capture.activity_envelope_own E ω ⟨H,hH⟩ rival hnx
    (fun s hs ↦ ⟨(G.target_bounds rival s).1,h_target_rival s hs⟩)
    (fun s hs ↦ by simpa only [Real.toNNReal_coe] using (h_rival_noise s ⟨s.coe_nonneg,hs⟩).1) t ht).2
  change G.x t rival ≤ targetCap+(G.x 0 rival-targetCap)*Real.exp (-G.data.activity.ν*t)+2*nx at hx
  have hi := intervalIntegral.integral_mono_on ht.1
    (physicalGlobal_drift_coordinate_integrable G (.inl (rival,j)) le_rfl ht.1)
    (intervalIntegrable_const (c := rivalWrite))
    (fun s hs ↦ h_write_rival s ⟨hs.1,hs.2.trans ht.2⟩)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  have he := physicalGlobal_coordinate_equation G t ht.1 (.inl (rival,j))
  dsimp only at he
  change G.W t rival j = G.W 0 rival j+_+_+0 at he
  have hn := (abs_le.mp (h_rival_noise t ht).2).2
  have hgw := (hg t ht).2.1
  have hgx := (hg t ht).1
  have ha : chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)*growthDirection m1 m2 g1 g2-
      (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)-
      (targetCap+(G.x 0 rival-targetCap)*Real.exp (-G.data.activity.ν*t)+2*nx-G.x 0 rival) ≤
        (G.x t i-G.x t rival)-(G.x 0 i-G.x 0 rival) := by nlinarith [h_start.1]
  have hw : chi*(Real.exp (growthRate m1 m2 g1 g2*t)-1)-
      (max ex ew*t+varpi*(1+max (m1+g1) (m2+g2)*t))*Real.exp (max (m1+g1) (m2+g2)*t)-
        (rivalWrite*t+nw) ≤ (G.W t i j-G.W t rival j)-(G.W 0 i j-G.W 0 rival j) := by
    nlinarith [h_start.2]
  exact ⟨ha,hw,fun hp ↦ by linarith,fun hp ↦ by linarith⟩

end
end MindFormal
