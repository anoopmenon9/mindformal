import MindFormal.Chapters.Ch16.A695LogicPaper.DrawLoading
import MindFormal.Chapters.Ch11.A630PaperPrograms.NoiseFamily

set_option linter.style.header false

/-! CR0.1–CR0.2's explicitly specified finite family, written out as
conditions on one instance with `N = n + 4` contents (every content sensed,
primary and acting) and two value elements: every coefficient and function
of CR0.2, the relation radius `K`, read scale `χ` and presence scale `𝔠`
within their caps, ordinary amplitude `σ₀` on every activity, relation and
value innovation and the Draw amplitude `σs` on the two competing activity
rows, read from the present raw input. The Draw-capable minds of CR16.2 and
the ordinary member at any positive amplitude are members. -/
namespace MindFormal.A799PaperRepertoire
noncomputable section
open Set Logic.L82.Paper A595Paper A695LogicPaper.PrivatePaper A630PaperPrograms.NoiseChoice

/-- CR0.1–CR0.2's family. -/
structure Specified (n : ℕ) (I : EquationInstance (n + 4) 2 Unit Unit (PageFamily.Coord (n + 4)))
    (K χ c σ₀ σs : ℝ) : Prop where
  rate : 20 ≤ I.activity.ν
  pool : I.activity.σ = 1
  floor : I.activity.g = 1 / (128 * ((n : ℝ) + 4))
  binding : I.β = 1 / 2
  learning : I.η 0 = 1 ∧ I.η 1 = 2
  horizon : ∀ t, I.τ t = 1
  trace : ∀ l, I.rate l = 1
  sensed : I.sensed = Finset.univ
  primary : I.primary = Finset.univ
  outputs : ∀ i, I.reads.outputs i = true
  transform : ∀ z, I.transform.ψ z = max z 0
  drive : ∀ u q v, I.drive u q v = (4 * ((n : ℝ) + 4) + 1) * u + χ * q +
    χ * (u / (1 + u)) * (|v 0 ()| / (1 + |v 0 ()|) + |v 1 ()| / (1 + |v 1 ()|))
  residue : ∀ r, I.residue r = χ * r ()
  presence : ∀ r, I.presence r = c * (r () / (1 + r ()))
  gain : ∀ z, I.gain z = 1 + (z () 0 + z () 1) / (1 + (z () 0 + z () 1))
  response : ∀ δ, I.response δ = δ
  delivery : ∀ u : Fin (n + 4) → ℝ, I.delivery (fun i ↦ u i.val) =
    ![(∑ i ∈ computationalPorts n, u i) + u (positivePayment n),
      (∑ i ∈ computationalPorts n, (1 + i.val / ((n : ℝ) + 4 + 1)) * u i) +
        u (negativePayment n)]
  attention : ∀ x v (hx : 0 ≤ x), I.reads.attention ⟨(x, v), hx⟩ =
    x + χ * (Real.tanh (v 0 ()) - Real.tanh (v 1 ()))
  output : ∀ x v (hx : 0 ≤ x), I.reads.output ⟨(x, v), hx⟩ =
    x + χ * (Real.tanh (v 0 ()) - Real.tanh (v 1 ()))
  awareness : I.reads.awarenessBar = 1 / 5
  attentionBar : I.reads.attentionBar = 1 / 4
  actionBar : I.reads.actionBar = 3 / 10
  focusPause : I.pause true = 1 / 10
  actionPause : I.pause false = 1
  radius : 0 < K ∧ K ≤ 1 / (64 * ((n : ℝ) + 4))
  read : 0 < χ ∧ χ ≤ 1 / (4096 * ((n : ℝ) + 4))
  presenceScale : 0 < c ∧ c ≤ 1 / (256 * ((n : ℝ) + 4)) / (16 * ((n : ℝ) + 4)) ∧
    c ≤ K * (1 / (256 * ((n : ℝ) + 4)) / 4) / (96 * ((n : ℝ) + 4))
  noise : 0 < σ₀ ∧ 0 < σs
  amplitude : ∀ z, I.amplitude z = drawMatrix n σ₀ σs z.2.1

theorem draw_specified {n : ℕ} (P : EnvelopeParameters n) {σs : ℝ}
    (hs : P.parameters.σ ≤ σs) (hκ : P.parameters.κ = paperDelivery n) :
    Specified n (drawMind P σs) P.K P.parameters.χ P.parameters.c P.parameters.σ σs where
  rate := P.parameters.ν_lower
  pool := rfl
  floor := by
    change activityFloor ((n + 4 : ℕ) : ℝ) = _
    simp only [activityFloor, Nat.cast_add, Nat.cast_ofNat]
  binding := rfl
  learning := by norm_num [drawMind, ComputationalParameters.mind, PageFamily.mind]
  horizon := fun _ ↦ rfl
  trace := fun _ ↦ rfl
  sensed := rfl
  primary := rfl
  outputs := fun _ ↦ rfl
  transform := fun _ ↦ rfl
  drive := by
    intro u q v
    change computationalDrive (n + 4) P.parameters.χ u q v = _
    rw [computational_drive_formula]
    simp only [sensoryGain, Saturation.ratio, Saturation.magnitude, Nat.cast_add, Nat.cast_ofNat]
  residue := fun _ ↦ rfl
  presence := by
    intro r
    change P.parameters.c * PageFamily.presence true r = _
    simp only [PageFamily.presence, Saturation.ratio, ↓reduceIte]
  gain := by
    intro z
    change PageFamily.gain 1 z = _
    simp only [PageFamily.gain, Saturation.ratio, one_mul]
  response := fun _ ↦ rfl
  delivery := by
    intro u
    change P.parameters.κ (PageFamily.primaryInput fun i ↦ u i.val) = _
    have hu : (PageFamily.primaryInput fun i : {i // i ∈ Finset.univ} ↦ u i.val) = u := by
      funext i
      simp [PageFamily.primaryInput]
    rw [hu, hκ]
    funext b
    fin_cases b <;> simp [paperDelivery, deliveryWeight]
  attention := fun _ _ _ ↦ rfl
  output := fun _ _ _ ↦ rfl
  awareness := rfl
  attentionBar := rfl
  actionBar := rfl
  focusPause := rfl
  actionPause := rfl
  radius := ⟨P.K_pos, P.K_bound⟩
  read := ⟨P.parameters.χ_pos, P.χ_bound⟩
  presenceScale := ⟨P.parameters.c_pos, P.c_bound, P.forcing_bound⟩
  noise := ⟨P.parameters.σ_pos, P.parameters.σ_pos.trans_le hs⟩
  amplitude := fun _ ↦ rfl

/-- The installed ordinary member at amplitude `σ`, with its prepared
radius, read scale and presence, as an envelope parameter tuple. -/
def chosenEnvelope (n : ℕ) (σ : ℝ) (hσ : 0 < σ) : EnvelopeParameters n where
  parameters := chosenParameters n σ hσ
  K := preparedRowRadius n
  K_pos := prepared_radius_positive n
  K_bound := prepared_radius_bound n
  χ_bound := (prepared_read_scale_bounds n).2
  c_bound := (prepared_presence_bounds n).2.1
  forcing_bound := (prepared_presence_bounds n).2.2

theorem drawMatrix_equal (n : ℕ) (σ : ℝ) (u : Fin (n + 4) → ℝ) :
    drawMatrix n σ σ u = PageFamily.matrix σ := by
  funext c j
  rcases c with ij | (i | (b | l)) <;>
    simp [drawMatrix, drawScale, PageFamily.matrix]

/-- With equal ordinary and Draw amplitudes the Draw-capable mind is the
installed ordinary member itself. -/
theorem chosen_is_draw (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    drawMind (chosenEnvelope n σ hσ) σ = (chosenParameters n σ hσ).mind := by
  have h : (fun z : InstanceArguments (n + 4) 2 Unit Unit ↦ drawMatrix n σ σ z.2.1) =
      (chosenParameters n σ hσ).mind.amplitude := by
    funext z
    exact drawMatrix_equal n σ z.2.1
  change ({(chosenParameters n σ hσ).mind with
    amplitude := fun z ↦ drawMatrix n σ σ z.2.1} : EquationInstance _ _ _ _ _) = _
  rw [h]

theorem chosen_specified (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Specified n (chosenParameters n σ hσ).mind (preparedRowRadius n) (preparedReadScale n)
      (preparedPresence n) σ σ := by
  rw [← chosen_is_draw n σ hσ]
  exact draw_specified (chosenEnvelope n σ hσ) le_rfl rfl

end
end MindFormal.A799PaperRepertoire
