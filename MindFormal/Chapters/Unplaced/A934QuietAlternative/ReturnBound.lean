import MindTag
import MindFormal.Run.A881MovingReturn.FixedSupportRead
import MindFormal.Run.A934QuietAlternative.EitherQuiet
set_option linter.style.header false

namespace MindFormal.A934QuietAlternative
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
  A881MovingReturn A924MovingReturnRepair
open scoped NNReal
variable {N n : ℕ} {T : Type*} [Fintype T] {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

/-- 11.8.2, L934 (S932's repair of L924). R12 for every positive fading rate:
from every nonnegative entering activity the fixed-support comparison X
reaches α+ε by the enlarged horizon H_ε = switch + ν⁻¹log((α+2ε)/ε). The
one deterministic frozen-bank comparison R has this support/load profile,
so (R5) applies through H_ε: on the paid formation event the actual input
is R's calendar on the future innovation tube (almost surely), and R5's
same-q requirement is met there by either route — the activity cap keeping
the attention readout Y below ι, or a level below which the focus guard is
negative with every comparison plus the allowance below it, so no first
focus occurs. The complete calendar identity is derived on that event.
With the live R5 error below ε the actual thought is aware at the read,
with its first contact, at price pform(1 − p_query). Every writer, the
value noise and the actual native focus clock remain live. -/
@[clause "11.8" 2]
theorem result_11_8_2_L934 (C : ConstantSetting S Ω N n T Unit)
    (F₀ : FormationPlan N n T) (hd : C.deterministic.data = F₀.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {εseed pform sx sW α ε : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hL : ∀ v j, C.loading v j = s j * v j) (hHpos : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F₀ (y ⟨S, S.coe_nonneg, le_rfl⟩) εseed G H)
    (R : FrozenQuery F₀.activity G H) (F : FixedSupport) (h : Fin N)
    (profile : SupportProfile F₀.activity G R F h)
    (hα : 0 < α) (hε : 0 < ε) (hslack : 0 < F.slack (α + 2 * ε))
    (hy : 0 ≤ R.y 0 h) (hH : (H : ℝ) = F.horizon F₀.activity.ν α ε)
    (herror : B.allowance < ε)
    (hquiet : (∀ z : NativeReadState n T, z.val.1 < B.X →
        C.mind.reads.attention z < C.mind.reads.attentionBar) ∨
      ∃ level : ℝ, (∀ (z : PhysicalState N n T Unit) i, mindActivity z.val i < level →
          C.mind.reads.guards true z i < 0) ∧
        ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.y t i + B.allowance < level)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.e t i| ≤ B.E)
    (hinput : ∀ᵐ ω ∂C.ground.μ, ω ∈ seedEvent C y εseed →
      ω ∈ futureReadNoise C H s B.bx B.bW →
      ∀ t ∈ Icc (0 : ℝ) H, (postSeedPath C ω).input t = R.e t)
    (hentry : ∀ i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i - R.y 0 i| + εseed ≤ B.E₀)
    (A : Set Ω) (hA : MeasurableSet[C.ground.filtration S] A)
    (hp : pform ≤ C.ground.μ.real A) (hseed : A ≤ᵐ[C.ground.μ] seedEvent C y εseed) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ F.horizon F₀.activity.ν α ε ∧
      α + ε ≤ expConv F₀.activity.ν x F.target (F.horizon F₀.activity.ν α ε)) ∧
    α + ε ≤ R.y H h ∧
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y εseed ∧
        (∀ t ∈ Icc (0 : ℝ) H, R.e t = fun i =>
          (postSeedPath C ω).input t i + F₀.d * (postSeedPath C ω).pulse t i) ∧
        ReadResult (postSeedPath C ω) R.y H B.allowance α ∧
        α < mindActivity ((postSeedPath C ω).state H) h ∧
        ∃ τ ≤ (H : ℝ), firstContact
          (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = some τ} := by
  let := C.ground.probability
  have hb := fixed_support_clearance R F h profile hα hε hslack hy hH
  refine ⟨fun x hx0 => F.return_bound F₀.activity.ν_pos hx0 hα hε hslack, hb.2, ?_⟩
  have hp' := tube_read_price C F₀ hd y (α := α) s hs hL hHpos hx hW G B R hdrive hinput
    (either_quiet_pulse C F₀ hd y G B R hdrive hentry hquiet) hentry A hA hp hseed
  apply hp'.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  have hm : α + B.allowance < R.y H h := by linarith [hb.2]
  have hh := hω.2.2.above H ⟨H.coe_nonneg, le_rfl⟩ h hm
  refine ⟨hω.1, hω.2.1, hω.2.2, hh, ?_⟩
  exact firstContact_by
    (((continuous_apply _).comp (postSeedPath C ω).state.continuous).sub continuous_const)
    ⟨H.coe_nonneg, le_rfl⟩ (sub_nonneg.mpr hh.le)

end
end MindFormal.A934QuietAlternative
