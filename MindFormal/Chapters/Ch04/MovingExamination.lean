import MindFormal.Run.FullReferenceEvent
import MindFormal.Run.OwnLoading
import MindFormal.Run.SupportHistory
import MindFormal.Run.ActualWriting
import MindFormal.Chapters.Ch04.Proofs
import MindFormal.Run.ChapterBundles
import MindTag
import MindFormal.Chapters.Ch04.Reports
import MindFormal.Chapters.Ch05.ReadIdentifications
import MindFormal.Equations.Growth
import MindFormal.Chapters.Ch04.ClauseProofs
import MindFormal.Chapters.Ch07.CoupledRecall
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- 04.34, EW10; L39. P: d, u, q, s, i, b, a are the complete coefficient data,
input, native mode, state, receiver, value element and horizon. E: h_identity is
the entry's elementwise identity response. Both delivery and the complete sum
over every other present content remain in the exact value-writer coefficient;
no activity, relation, gain, attention or action is held. -/
theorem movingExamination_complete_value_forcing
    {N n : ℕ} {T Λ : Type*} [Fintype Λ]
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T)
    (h_identity : ∀ δ, d.response δ = δ) :
    assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) =
      d.η b * (d.presence (mindTrace s i) * assembledPresenceRate d s i -
        d.presence (mindTrace s i)^2 / d.τ a) * mindValue s i b a +
      d.η b * d.presence (mindTrace s i) * (d.reward u b +
        ∑ j ∈ Finset.univ.erase i,
          (assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ a) *
            mindValue s j b a) := by
  have hs : (∑ j, (assembledPresenceRate d s j -
      d.presence (mindTrace s j) / d.τ a) * mindValue s j b a) =
      (assembledPresenceRate d s i - d.presence (mindTrace s i) / d.τ a) *
        mindValue s i b a + ∑ j ∈ Finset.univ.erase i,
          (assembledPresenceRate d s j - d.presence (mindTrace s j) / d.τ a) *
            mindValue s j b a := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, h_identity,
    assembledResidual, hs]
  ring

/-- 04.34, EW10; L39. P: E is any admitted experiment on its own state dependent
noise; omega, i, b, a and t choose a path, receiver, element, horizon and time.
E: h_identity is the named identity response and ht the nonnegative time domain.
The actual value equation retains primary delivery, every other value writer,
and its own accumulated innovation after arbitrary native focus and act changes. -/
theorem movingExamination_value_forcing_on_own_run
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : Fin n) (a : T)
    (h_identity : ∀ δ, E.mind.drift.response δ = δ) {t : ℝ} (ht : 0 ≤ t) :
    let G := E.supportHistory ω
    G.v t i b a = G.v 0 i b a +
      (∫ z in (0 : ℝ)..t,
        G.data.η b * (G.p z i * assembledPresenceRate G.data (G.state z) i -
          G.p z i ^ 2 / G.data.τ a) * G.v z i b a +
        G.data.η b * G.p z i * (G.data.reward (G.input z) b +
          ∑ j ∈ Finset.univ.erase i,
            (assembledPresenceRate G.data (G.state z) j - G.p z j / G.data.τ a) *
              G.v z j b a)) + G.driver t.toNNReal (.inr (.inr (.inl (i,b,a)))) := by
  dsimp only
  have he := physicalGlobal_coordinate_equation (E.supportHistory ω) t ht
    (.inr (.inr (.inl (i,b,a))))
  simp only [add_zero] at he
  change (E.supportHistory ω).v t i b a = _ at he
  rw [he]
  congr 2
  apply intervalIntegral.integral_congr
  intro z _
  exact movingExamination_complete_value_forcing _ _ _ _ i b a h_identity

/-- 04.34, EW18; L39. P: d, u, q, s, i, j and the displayed enclosure constants
are primitive full-state data. E: h_beta0, h_beta1, h_physical, h_xlow, h_xhigh,
h_xmin, h_target, h_branch, h_drive, h_rest, h_pool, h_pooltest, h_prediction,
h_overprediction, h_presence_low, h_presence_high, h_presence_nonneg, h_link,
h_gain, h_gain_pos and h_write are exactly the complete post-drop drive,
pool, prediction, presence, link and signed margin tests of EW18. The result
proves both strictly negative systematic drifts with the printed constants.
All values, gain, native modes and sensed act consequences remain in d,u,q,s. -/
theorem movingExamination_complete_cessation_test
    {N n : ℕ} {T Λ : Type*} [Fintype Λ]
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    {e Ip Irest Pother Cm Cp Wm xmin xmax mm Tc : ℝ}
    (h_beta0 : 0 ≤ d.β) (h_beta1 : d.β ≤ 1) (h_physical : PhysicalMindState s)
    (h_xlow : xmin ≤ mindActivity s i) (h_xhigh : mindActivity s i ≤ xmax)
    (h_xmin : Tc < xmin) (h_target : 0 ≤ Tc) (h_branch : d.activity.g + Tc < 1)
    (h_drive : d.drive (u i) (q i) (mindValue s i) ≤ e)
    (h_rest : d.residue (mindTrace s i) +
      ∑ l, mindRelation s i l * mindActivity s l ≤ Irest)
    (h_pool : Pother ≤ otherLoad d u q s i)
    (h_pooltest : d.transform.ψ (e + Irest) ≤
      (d.activity.g + Tc) / (1 - (d.activity.g + Tc)) * Pother)
    (h_prediction : Ip ≤ ∑ l, mindRelation s i l * mindActivity s l)
    (h_overprediction : e < Ip)
    (h_presence_low : Cm ≤ d.presence (mindTrace s j))
    (h_presence_high : d.presence (mindTrace s j) ≤ Cp) (h_presence_nonneg : 0 ≤ Cm)
    (h_link : Wm ≤ mindRelation s i j)
    (h_gain : mm ≤ d.gain (fun a b ↦ |assembledResidual d u s a b|)) (h_gain_pos : 0 < mm)
    (h_write : 0 < (1-d.β)*Cm*(Ip-e)-d.β*xmax*max (Cp-Wm) 0) :
    (assembledDrift d u q s (.inr (.inl i)) ≤ -d.activity.ν*(xmin-Tc) ∧
      -d.activity.ν*(xmin-Tc) < 0) ∧
    (assembledDrift d u q s (.inl (i,j)) ≤
      -mm*((1-d.β)*Cm*(Ip-e)-d.β*xmax*max (Cp-Wm) 0) ∧
      -mm*((1-d.β)*Cm*(Ip-e)-d.β*xmax*max (Cp-Wm) 0) < 0) := by
  have ht := target_le_of_drive_cap d u q s i h_drive h_rest h_pool h_target h_branch h_pooltest
  have hw := cessation_drift_upper d u q s i j h_beta0 h_beta1 h_drive h_prediction
    h_overprediction h_presence_low h_presence_high h_presence_nonneg h_link
    (h_physical.1 i) h_xhigh h_gain_pos h_gain h_write
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change d.activity.ν * (_ - mindActivity s i) ≤ _
    nlinarith [d.activity.ν_pos]
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos d.activity.ν_pos) (sub_pos.mpr h_xmin)
  · simpa only [neg_mul] using hw
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos h_gain_pos) h_write


/-- 04.34, EW8; L39. P: I,A,u,q,s are any admitted coefficient instance,
incoming branch, focus mode and physical state. E: hs is the ordinary
physical state domain. The complete zero-drift condition is equivalent to
the full activity/trace balances, unique active-row quotient, un-divided
inactive-row condition, and every element/horizon value balance. Admission
supplies the positive gain and rates and strict binding fraction. No
convergence, stationary law or separate coordinate equilibrium is assumed. -/
theorem movingExamination_whole_balance
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i, 0 < mindActivity s i → ∀ j, mindRelation s i j =
        ((1-I.β)*I.drive (u i) (q i) (mindValue s i)+I.β*mindActivity s i)/
          (I.β*mindActivity s i+(1-I.β)*presenceLoad I.drift s)*I.presence (mindTrace s j)) ∧
      (∀ i, mindActivity s i = 0 → ∀ j, I.presence (mindTrace s j)*
        (I.drive (u i) (q i) (mindValue s i)-∑ l,mindRelation s i l*mindActivity s l) = 0) ∧
      (∀ i b a, I.presence (mindTrace s i)*I.response
        (fun b' ↦ I.drift.reward u b'-∑ j,I.presence (mindTrace s j)/I.τ a*mindValue s j b' a) b = 0) := by
  have hL : 0 ≤ presenceLoad I.drift s := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (A.presence_nonnegative _ (hs.2 j)) (hs.1 j)
  have hi (i : Fin N) (hx : mindActivity s i = 0) :
      (∀ j, structuralBracket I.drift u q s i j = 0) ↔
        ∀ j, I.presence (mindTrace s j)*
          (I.drive (u i) (q i) (mindValue s i)-∑ l,mindRelation s i l*mindActivity s l) = 0 := by
    have hb : 1-I.β ≠ 0 := sub_ne_zero.mpr (ne_of_gt A.binding_lt_one)
    change (∀ j, (1-I.β)*I.presence (mindTrace s j)*
      (I.drive (u i) (q i) (mindValue s i)-∑ l,mindRelation s i l*mindActivity s l)+
        I.β*mindActivity s i*(I.presence (mindTrace s j)-mindRelation s i j) = 0) ↔ _
    simp only [hx,mul_zero,zero_mul,add_zero,mul_assoc]
    constructor
    · intro h j
      exact (mul_eq_zero.mp (h j)).resolve_left hb
    · intro h j
      rw [h,mul_zero]
  rw [drift_zero_iff A u q s]
  constructor
  · rintro ⟨hx,hr,hw,hv⟩
    exact ⟨hx,hr,fun i hi ↦
      (active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hi hL).mp (hw i),
      fun i hzero ↦ (hi i hzero).mp (hw i),hv⟩
  · rintro ⟨hx,hr,ha,hz,hv⟩
    refine ⟨hx,hr,fun i ↦ ?_,hv⟩
    rcases eq_or_lt_of_le (hs.1 i) with hzero | hpos
    · exact (hi i hzero.symm).mpr (hz i hzero.symm)
    · exact (active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hpos hL).mpr (ha i hpos)

/-- EW18 on every own-noise history. P: E,omega,i,j and the post-drop
interval. E: h_domain,h_target,h_branch,h_drivegap,h_gainpos,h_write and
h_coeff are precisely the complete activity/presence/link/prediction/pool/
drive/gain margins; h_noise is the common-origin innovation allowance.
Both systematic drifts are strictly negative throughout. Their integrated
native decreases pay twice each raw excursion; the floor's flatness follows
from the positive activity margin. No monotone Brownian path is claimed. -/
theorem movingExamination_native_cessation
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    {t0 t1 e Ip Irest Pother Cm Cp Wm xmin xmax mm Tc nx nw : ℝ}
    (h_domain : 0 ≤ t0 ∧ t0 ≤ t1)
    (h_target : 0 ≤ Tc) (h_xmin : Tc < xmin) (h_branch : E.mind.activity.g+Tc < 1)
    (h_drivegap : e < Ip) (h_Cm : 0 ≤ Cm) (h_gainpos : 0 < mm)
    (h_write : 0 < (1-E.mind.β)*Cm*(Ip-e)-E.mind.β*xmax*max (Cp-Wm) 0)
    (h_pooltest : E.mind.transform.ψ (e+Irest) ≤
      (E.mind.activity.g+Tc)/(1-(E.mind.activity.g+Tc))*Pother)
    (h_coeff : ∀ t ∈ Icc t0 t1,
      let G := E.supportHistory ω
      (xmin ≤ G.x t i) ∧ (G.x t i ≤ xmax) ∧
      (G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i) ≤ e) ∧
      (G.data.residue (mindTrace (G.state t) i)+∑ l,G.W t i l*G.x t l ≤ Irest) ∧
      (Pother ≤ otherLoad G.data (G.input t) (G.pulse t) (G.state t) i) ∧
      (Ip ≤ ∑ l,G.W t i l*G.x t l) ∧
      (Cm ≤ G.p t j) ∧ (G.p t j ≤ Cp) ∧ (Wm ≤ G.W t i j) ∧ (mm ≤ G.gain t))
    (h_noise : ∀ t ∈ Icc t0 t1,
      |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))| ≤ nx ∧
      |(E.supportHistory ω).driver t.toNNReal (.inl (i,j))| ≤ nw) :
    let G := E.supportHistory ω
    let ax := E.mind.activity.ν*(xmin-Tc)
    let aw := mm*((1-E.mind.β)*Cm*(Ip-e)-E.mind.β*xmax*max (Cp-Wm) 0)
    (∀ t ∈ Icc t0 t1,
      (assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inr (.inl i)) ≤ -ax ∧ -ax < 0) ∧
      (assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) ≤ -aw ∧ -aw < 0)) ∧
    ax*(t1-t0)-2*nx ≤ G.x t0 i-G.x t1 i ∧
    aw*(t1-t0)-2*nw ≤ G.W t0 i j-G.W t1 i j := by
  dsimp only
  let G := E.supportHistory ω
  have hν : G.data.activity.ν = E.mind.activity.ν := rfl
  have hβ : G.data.β = E.mind.β := rfl
  have hd (t : ℝ) (ht : t ∈ Icc t0 t1) := by
    obtain ⟨hxl,hxu,he,hr,hp,hip,hcl,hcu,hw,hm⟩ := h_coeff t ht
    exact movingExamination_complete_cessation_test G.data (G.input t) (G.pulse t)
      (G.state t) i j E.admission.binding_positive.le E.admission.binding_lt_one.le
      (G.realPath t).property hxl hxu h_xmin h_target h_branch he hr hp h_pooltest
      hip h_drivegap hcl hcu h_Cm hw hm h_gainpos h_write
  refine ⟨fun t ht ↦ by simpa only [neg_mul,hν,hβ] using hd t ht,?_,?_⟩
  · have hf := physicalGlobal_reflection_field G i
    have he := hf.2.2.2 t0 t1 h_domain.1 h_domain.2 (fun t ht ↦ by
      have hl := (h_coeff t ht).1
      change 0 < G.x t i
      linarith)
    have hi := intervalIntegral.integral_mono_on h_domain.2
      (physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) h_domain.1 h_domain.2)
      (intervalIntegrable_const (c := -E.mind.activity.ν*(xmin-Tc)))
      (fun t ht ↦ (hd t ht).1.1)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hi
    have hx := G.activity_increment i h_domain.1 h_domain.2
    change G.x t1 i-G.x t0 i =
      (∫ s in t0..t1,assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inl i)))+
      (G.driver t1.toNNReal (.inr (.inl i))-G.driver t0.toNNReal (.inr (.inl i)))+
      (G.realPush t1 i-G.realPush t0 i) at hx
    rw [he] at hx
    have hn1 := (abs_le.mp (h_noise t1 ⟨h_domain.2,le_rfl⟩).1).2
    have hn0 := (abs_le.mp (h_noise t0 ⟨le_rfl,h_domain.2⟩).1).1
    nlinarith
  · have hi := intervalIntegral.integral_mono_on h_domain.2
      (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) h_domain.1 h_domain.2)
      (intervalIntegrable_const (c := -mm*((1-E.mind.β)*Cm*(Ip-e)-E.mind.β*xmax*max (Cp-Wm) 0)))
      (fun t ht ↦ (hd t ht).2.1)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hi
    have hw := physicalGlobal_increment G (.inl (i,j)) rfl h_domain.1 h_domain.2
    change G.W t1 i j-G.W t0 i j = _ at hw
    have hn1 := (abs_le.mp (h_noise t1 ⟨h_domain.2,le_rfl⟩).2).2
    have hn0 := (abs_le.mp (h_noise t0 ⟨le_rfl,h_domain.2⟩).2).1
    nlinarith

end
end MindFormal
