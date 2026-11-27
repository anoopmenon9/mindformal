import MindFormal.Chapters.Ch11.PageReductions.NoRoleStoppedCertificate
import MindFormal.Example.PageReductions.RoleWorld
set_option linter.style.header false

/-! The no-command control on the constructed old-corner role page. The
world and reference targets are computed; no stopping or actual path bound
is supplied. Omitting the role displays makes their R1 rows zero. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}

theorem no_role_calendar_certificate (P : Parameters N)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H T h a : ℝ≥0) (hT : 0 < T) (hh : 0 < h) (hH : T + h ≤ H)
    (start finish : Fin K → ℝ) (value : Fin K → Fin N → ℝ)
    (hstart : ∀ k, 0 ≤ start k) (horder : ∀ k, start k ≤ finish k)
    (hfinish : ∀ k, finish k ≤ a)
    (hdis : Pairwise fun k j ↦ Disjoint (Ioc (start k) (finish k)) (Ioc (start j) (finish j)))
    (hsat : P.saturated = false) (hres : P.residue = 0) (cue : Fin N)
    (hwrong : ∀ i, P.outputs i = true → i ≠ cue) (address : Fin N → Fin N)
    {U X K0 K1 M bx bw bqx bqw sx sw : ℝ}
    (hU : 0 ≤ U) (hvalue : ∀ k i, 0 ≤ value k i ∧ value k i ≤ U)
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hM : 0 ≤ M)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbqx : 0 < bqx) (hbqw : 0 < bqw)
    (hnx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hnw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (hX : 1 - P.activity.g + 2 * (bx + bqx) < X) (hatt : X < P.attention) :
    let W := Role.world P B start finish value (fun k i ↦ (hvalue k i).1) T cue address
    let cut := pulseCut start finish
    let inputJump := pulseJump value
    let targetJump := pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (value k))
    ∀ (_hclose : ∀ t ∈ Icc (0:ℝ) T, ∀ i j, firstOrderMatrix P cut inputJump targetJump i j t+
      linkError P U X K0 (jumpVariation cut targetJump T) bx bw T < K0)
    (_hrow : ∀ i, ∑ j, |firstOrderMatrix P cut inputJump targetJump i j T| ≤ M)
    (_hL : Query.rate N P.activity.σ M < 1)
    (_hqclose : K0+P.gain*h*Query.force P P.activity.σ X K1+bqw < K1)
    (_ha : (a : ℝ) ≤ T)
    (_hLc : Query.blankRate P K0 < 1)
    (_hleft : ∀ i, P.outputs i = true →
      max (firstOrderMatrix P cut inputJump targetJump i cue T/(4*P.activity.σ)-P.activity.g) 0+
        M*Query.rate N P.activity.σ M/(2*P.activity.σ)+
        Query.pathPrice P X
          (Query.relationError P X K1 (linkError P U X K0 (jumpVariation cut targetJump T) bx bw
            T) bqw h)
          M bqx (Query.blankError P X K0 (2*bx) (T-a)) < P.action),
    let E := experimentWorld P B hB H W
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (tubePrice N sx sw bx bw T)-min 1 (tubePrice N sx sw bqx bqw h) ≤ B.μ.real A ∧
      ∀ᵐ ω ∂B.μ, ω ∈ A →
        ∀ n t i, t ∈ Icc (T:ℝ) (T+h) → E.supportRecord H false n ω ≠ (t,Sum.inl i) := by
  dsimp only
  intro hclose hrow hL hqclose ha hLc hleft
  let W := Role.world P B start finish value (fun k i ↦ (hvalue k i).1) T cue address
  let cut := pulseCut start finish
  let inputJump := pulseJump value
  let targetJump := pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (value k))
  obtain ⟨A,hA,hAp,hAe⟩ := no_role_stopped_certificate P B hB H h T (fun _ ↦ T) (fun _ ↦ a)
    (isStoppingTime_const _ T) hT (fun _ ↦ le_rfl) hh hH W (fun _ ↦ cut) inputJump targetJump
    (by
      intro _ k
      unfold cut pulseCut
      split_ifs
      · exact (hstart k.1).trans (horder k.1)
      · exact hstart k.1)
    hsat hres cue hwrong hU hK0 hK1 hM hbx hbw hbqx hbqw hnx hnw hX hatt
    (fun _ s _ i ↦ pulse_bounds start finish value hU horder hdis hvalue s i)
    (fun _ s _ i ↦ congrFun (pulse_model start finish value P.activity.g_pos.le horder hdis s) i)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun s ht hist _ ↦
      Role.world_training P B start finish value (fun k i ↦ (hvalue k i).1) horder hdis T cue
        address ht.2 hist ω)
    (Eventually.of_forall fun ω s ht hist _ ↦ by
      rw [Role.world_training P B start finish value (fun k i ↦ (hvalue k i).1) horder hdis T cue
        address ht.2 hist ω]
      exact pulse_zero start finish value horder (fun k hk ↦ not_lt_of_ge ((hk.2.trans (hfinish
        k))) ht.1))
    (Eventually.of_forall fun ω s ht hist _ ↦
      ⟨fun i ↦ Role.world_query_bound P B start finish value (fun k i ↦ (hvalue k i).1) T cue
        address ht.1 hist ω i,
        fun hh ↦ Role.world_cue P B start finish value (fun k i ↦ (hvalue k i).1) T cue address
          ht.1 hist ω hh⟩)
    (fun _ ↦ hclose) (fun _ ↦ hrow) hL hqclose (fun _ ↦ ha) hLc (fun _ ↦ hleft)
  refine ⟨A,hA,hAp,?_⟩
  filter_upwards [hAe] with ω he hω
  exact (he hω).1

end
end MindFormal.PageReductions.Flat
