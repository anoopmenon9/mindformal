import MindFormal.Run.LearningCoordinates
import MindFormal.Run.WritingVariation
import MindFormal.Run.ReferenceConvolution
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 4's tools on a verified continuing-learning reference: the (C3)/(C6) target bounds from
link, cue-activity and input bounds; the (C4)–(C5) act and exclusion windows for any read; the
(B) and (O) link writes of 04.17; and the (R1) focus renewal of 04.26. Each holds on the
reference of every draw; the corridor event carries it to the actual run.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

section Pool

variable {N n : ℕ} {T Λ : Type*}

/-- 04.17a (C3): I's transform is nondecreasing on the whole line: zero on the nonpositive
inputs, nonnegative, and strictly increasing on the positive ones. -/
theorem InputTransform.monotone (ψ : InputTransform) : Monotone ψ.ψ := by
  intro a b hab
  by_cases hb : b ≤ 0
  · rw [ψ.zero_of_nonpos a (hab.trans hb), ψ.zero_of_nonpos b hb]
  · rw [not_le] at hb
    by_cases ha : a ≤ 0
    · rw [ψ.zero_of_nonpos a ha]
      exact ψ.nonneg b
    · rw [not_le] at ha
      exact ψ.increasing.monotoneOn ha hb hab

/-- 04.17a (C3): the pool load on content i besides its own transformed input: the floor and
every other content's transformed input. -/
def otherLoad (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) : ℝ :=
  d.activity.σ + ∑ j ∈ Finset.univ.erase i, assembledInputs d u q s j

/-- 04.17a (C6): content i's raw input besides the route from cue c: its drive, its residue
and every other incoming relation times its sender's activity. -/
def otherInput (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i c : Fin N) : ℝ :=
  d.drive (u i) (q i) (mindValue s i) + d.residue (mindTrace s i) +
    ∑ l ∈ Finset.univ.erase c, mindRelation s i l * mindActivity s l

/-- 04.17a (C6): content i's transformed input is ψ of its cue route W_ic x_c plus the rest. -/
theorem assembledInputs_split (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i c : Fin N) :
    assembledInputs d u q s i =
      d.transform.ψ (mindRelation s i c * mindActivity s c + otherInput d u q s i c) := by
  unfold assembledInputs rawInput otherInput
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  ring

/-- 04.17a (C3): content i's target is its share J_i/(J_i+S_i) of the one pool, less the
offset and clipped at zero, with S_i the rest of the pool. -/
theorem normalizedTarget_split (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i =
      max (assembledInputs d u q s i /
        (assembledInputs d u q s i + otherLoad d u q s i) - d.activity.g) 0 := by
  unfold normalizedTarget pool otherLoad
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring_nf

/-- 04.17a (C3): the share J/(J+S) rises with J≥0 and falls with S>0. -/
theorem share_le {J J' S S' : ℝ} (hJ : 0 ≤ J) (hJJ : J ≤ J') (hS : 0 < S') (hSS : S' ≤ S) :
    J / (J + S) ≤ J' / (J' + S') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hJJ hS.le, mul_le_mul_of_nonneg_left hSS (hJ.trans hJJ)]

/-- 04.17a (C3), (C6): an upper link w≥0 on the cue route, cue activity in [0,A], the rest of
the raw input at most B and the rest of the pool at least S>0 put the target at most
[ψ(wA+B)/(ψ(wA+B)+S)-g]_+. -/
theorem target_le_of_link (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i c : Fin N) {w A B S : ℝ} (hw : 0 ≤ w)
    (hW : mindRelation s i c ≤ w) (hx : 0 ≤ mindActivity s c) (hA : mindActivity s c ≤ A)
    (hB : otherInput d u q s i c ≤ B) (hS : 0 < S) (hL : S ≤ otherLoad d u q s i) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i ≤
      max (d.transform.ψ (w * A + B) / (d.transform.ψ (w * A + B) + S) - d.activity.g) 0 := by
  rw [normalizedTarget_split]
  apply max_le_max _ le_rfl
  have hI : mindRelation s i c * mindActivity s c + otherInput d u q s i c ≤ w * A + B := by
    nlinarith [mul_le_mul_of_nonneg_right hW hx, mul_le_mul_of_nonneg_left hA hw]
  have hJ := d.transform.monotone hI
  rw [← assembledInputs_split] at hJ
  have h := share_le (d.transform.nonneg _) hJ hS hL
  unfold assembledInputs at h ⊢
  linarith

/-- 04.17a (C3), (C6): a lower link w≥0 on the cue route, cue activity at least a≥0, the rest
of the raw input at least B and the rest of the pool at most S put the target at least
[ψ(wa+B)/(ψ(wa+B)+S)-g]_+. -/
theorem le_target_of_link (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i c : Fin N) {w a B S : ℝ} (hw : 0 ≤ w)
    (hW : w ≤ mindRelation s i c) (ha : 0 ≤ a) (hx : a ≤ mindActivity s c)
    (hB : B ≤ otherInput d u q s i c) (hL : otherLoad d u q s i ≤ S) :
    max (d.transform.ψ (w * a + B) / (d.transform.ψ (w * a + B) + S) - d.activity.g) 0 ≤
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i := by
  rw [normalizedTarget_split]
  apply max_le_max _ le_rfl
  have hI : w * a + B ≤ mindRelation s i c * mindActivity s c + otherInput d u q s i c := by
    nlinarith [mul_le_mul_of_nonneg_right hW (ha.trans hx), mul_le_mul_of_nonneg_left hx hw]
  have hJ := d.transform.monotone hI
  rw [← assembledInputs_split] at hJ
  have hpos : 0 < otherLoad d u q s i := by
    unfold otherLoad
    exact add_pos_of_pos_of_nonneg d.activity.σ_pos
      (Finset.sum_nonneg fun j _ ↦ d.transform.nonneg _)
  have h := share_le (d.transform.nonneg _) hJ hpos hL
  linarith

/-- 04.22 (T1a): a transformed input at most g/(1-g) times the rest of the pool leaves the
target at zero: the share J/(J+S) is then at most the offset g. -/
theorem target_le_zero_of_input (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N)
    (hJ : assembledInputs d u q s i ≤
      d.activity.g / (1 - d.activity.g) * otherLoad d u q s i) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i ≤ 0 := by
  rw [normalizedTarget_split]
  apply max_le _ le_rfl
  have hS : 0 < otherLoad d u q s i := by
    unfold otherLoad
    exact add_pos_of_pos_of_nonneg d.activity.σ_pos
      (Finset.sum_nonneg fun j _ ↦ d.transform.nonneg _)
  have hJ0 : 0 ≤ assembledInputs d u q s i := d.transform.nonneg _
  have hg1 : 0 < 1 - d.activity.g := sub_pos.mpr d.activity.g_lt_one
  have h1 : assembledInputs d u q s i * (1 - d.activity.g) ≤
      d.activity.g * otherLoad d u q s i := by
    have := mul_le_mul_of_nonneg_right hJ hg1.le
    have he : d.activity.g / (1 - d.activity.g) * otherLoad d u q s i * (1 - d.activity.g) =
        d.activity.g * otherLoad d u q s i := by
      field_simp
    linarith
  have h2 : assembledInputs d u q s i /
      (assembledInputs d u q s i + otherLoad d u q s i) ≤ d.activity.g := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- 04.33 (TC11): a raw input whose drive is at most e and whose other part (residue and
every relation) is at most I, with ψ(e+I)≤θ/(1-θ) times a lower bound S on the rest of the
pool, θ=g+T<1 and T≥0, keeps the target at most T. -/
theorem target_le_of_drive_cap (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) {e I S Tc : ℝ}
    (he : d.drive (u i) (q i) (mindValue s i) ≤ e)
    (hI : d.residue (mindTrace s i) + ∑ l, mindRelation s i l * mindActivity s l ≤ I)
    (hS : S ≤ otherLoad d u q s i) (hT : 0 ≤ Tc) (hθ : d.activity.g + Tc < 1)
    (hcap : d.transform.ψ (e + I) ≤ (d.activity.g + Tc) / (1 - (d.activity.g + Tc)) * S) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i ≤ Tc := by
  rw [normalizedTarget_split]
  apply max_le _ hT
  have hJ : assembledInputs d u q s i ≤ d.transform.ψ (e + I) := by
    unfold assembledInputs rawInput
    apply d.transform.monotone
    linarith
  have hL : 0 < otherLoad d u q s i := by
    unfold otherLoad
    exact add_pos_of_pos_of_nonneg d.activity.σ_pos
      (Finset.sum_nonneg fun j _ ↦ d.transform.nonneg _)
  have hθ0 : 0 < 1 - (d.activity.g + Tc) := by linarith
  have hJ0 : 0 ≤ assembledInputs d u q s i := d.transform.nonneg _
  have hg := d.activity.g_pos
  have h1 : assembledInputs d u q s i * (1 - (d.activity.g + Tc)) ≤
      (d.activity.g + Tc) * otherLoad d u q s i := by
    have hc := mul_le_mul_of_nonneg_right (hJ.trans hcap) hθ0.le
    have he' : (d.activity.g + Tc) / (1 - (d.activity.g + Tc)) * S * (1 - (d.activity.g + Tc)) =
        (d.activity.g + Tc) * S := by field_simp
    nlinarith
  have h2 : assembledInputs d u q s i /
      (assembledInputs d u q s i + otherLoad d u q s i) ≤ d.activity.g + Tc := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end Pool

section Writes

variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

/-- 04.17 (B): a held link j→i whose sender presence lies in [p₋,p₊], receiver activity is at
least a≥0, link at most w₊ with 0≤w₊<p₋, prediction error at least -E*, E*≥0, and gain at
least m₋≥0 has complete II drift at least m₋d₊, d₊=βa(p₋-w₊)-(1-β)p₊E*≥0. Both terms of II
are kept. -/
theorem binding_drift_lower (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) {pm pp a wp Es mm : ℝ}
    (hβ0 : 0 ≤ d.β) (hβ1 : d.β ≤ 1)
    (hp : pm ≤ d.presence (mindTrace s j)) (hpp : d.presence (mindTrace s j) ≤ pp)
    (ha : 0 ≤ a) (hx : a ≤ mindActivity s i) (hW : mindRelation s i j ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es)
    (hE : -Es ≤ d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)
    (hmm : 0 ≤ mm) (hm : mm ≤ d.gain (fun a b ↦ |assembledResidual d u s a b|))
    (hd : 0 ≤ d.β * a * (pm - wp) - (1 - d.β) * pp * Es) :
    mm * (d.β * a * (pm - wp) - (1 - d.β) * pp * Es) ≤ assembledDrift d u q s (.inl (i, j)) := by
  set c := d.presence (mindTrace s j)
  set E := d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l
  set m := d.gain (fun a b ↦ |assembledResidual d u s a b|)
  have hc0 : 0 ≤ c := by linarith
  have h1 : -((1 - d.β) * pp * Es) ≤ (1 - d.β) * c * E := by
    have : -(c * Es) ≤ c * E := by nlinarith
    have : -(pp * Es) ≤ -(c * Es) := by nlinarith
    nlinarith
  have h2 : d.β * a * (pm - wp) ≤ d.β * mindActivity s i * (c - mindRelation s i j) := by
    have : a * (pm - wp) ≤ mindActivity s i * (c - mindRelation s i j) :=
      mul_le_mul hx (by linarith) (by linarith) (ha.trans hx)
    nlinarith
  have hb : d.β * a * (pm - wp) - (1 - d.β) * pp * Es ≤
      (1 - d.β) * c * E + d.β * mindActivity s i * (c - mindRelation s i j) := by linarith
  have he : assembledDrift d u q s (.inl (i, j)) =
      ((1 - d.β) * c * E + d.β * mindActivity s i * (c - mindRelation s i j)) * m := by
    simp only [assembledDrift, Sum.elim_inl, c, E, m]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hm hd]

/-- 04.17 (O): a route j→r to a predicted receiver whose sender presence lies in [p₋,p₊]
with p₋≥0, whose prediction exceeds its drive by s₋≥0, with link at least zero, receiver
activity in [0,a₀] and gain at least m₋≥0, has complete II drift at most -m₋d₋,
d₋=(1-β)p₋s₋-βa₀p₊≥0. Both terms of II are kept. -/
theorem omission_drift_upper (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (r j : Fin N) {pm pp sm a0 mm : ℝ}
    (hβ0 : 0 ≤ d.β) (hβ1 : d.β ≤ 1)
    (hp : pm ≤ d.presence (mindTrace s j)) (hpp : d.presence (mindTrace s j) ≤ pp)
    (hpm : 0 ≤ pm) (hsm : 0 ≤ sm)
    (hE : d.drive (u r) (q r) (mindValue s r) - ∑ l, mindRelation s r l * mindActivity s l ≤ -sm)
    (hW : 0 ≤ mindRelation s r j) (hx0 : 0 ≤ mindActivity s r) (hx : mindActivity s r ≤ a0)
    (hmm : 0 ≤ mm) (hm : mm ≤ d.gain (fun a b ↦ |assembledResidual d u s a b|))
    (hd : 0 ≤ (1 - d.β) * pm * sm - d.β * a0 * pp) :
    assembledDrift d u q s (.inl (r, j)) ≤ -(mm * ((1 - d.β) * pm * sm - d.β * a0 * pp)) := by
  set c := d.presence (mindTrace s j)
  set E := d.drive (u r) (q r) (mindValue s r) - ∑ l, mindRelation s r l * mindActivity s l
  set m := d.gain (fun a b ↦ |assembledResidual d u s a b|)
  have hc0 : 0 ≤ c := hpm.trans hp
  have h1 : (1 - d.β) * c * E ≤ -((1 - d.β) * pm * sm) := by
    have : c * E ≤ -(c * sm) := by nlinarith
    have : pm * sm ≤ c * sm := mul_le_mul_of_nonneg_right hp hsm
    nlinarith
  have h2 : d.β * mindActivity s r * (c - mindRelation s r j) ≤ d.β * a0 * pp := by
    have : mindActivity s r * (c - mindRelation s r j) ≤ a0 * pp := by
      have : mindActivity s r * (c - mindRelation s r j) ≤ mindActivity s r * c := by nlinarith
      have : mindActivity s r * c ≤ a0 * pp := mul_le_mul hx hpp hc0 (hx0.trans hx)
      linarith
    nlinarith
  have hb : (1 - d.β) * c * E + d.β * mindActivity s r * (c - mindRelation s r j) ≤
      -((1 - d.β) * pm * sm - d.β * a0 * pp) := by linarith
  have he : assembledDrift d u q s (.inl (r, j)) =
      ((1 - d.β) * c * E + d.β * mindActivity s r * (c - mindRelation s r j)) * m := by
    simp only [assembledDrift, Sum.elim_inl, c, E, m]
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hm hd]

/-- 04.33 (TC11): with drive at most e below the full prediction Σ_l W_il x_l ≥ I₋, sender
presence in [C₋,C₊] (C₋≥0), link at least W₋, receiver activity in [0,x₊] and gain at least
m₋>0, the complete II drift of W_ij is at most -m₋Δ_W, Δ_W=(1-β)C₋(I₋-e)-βx₊(C₊-W₋)_+>0. -/
theorem cessation_drift_upper (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) {e Ip Cm Cp Wm xp mm : ℝ}
    (hβ0 : 0 ≤ d.β) (hβ1 : d.β ≤ 1)
    (he : d.drive (u i) (q i) (mindValue s i) ≤ e)
    (hIp : Ip ≤ ∑ l, mindRelation s i l * mindActivity s l) (hcut : e < Ip)
    (hp : Cm ≤ d.presence (mindTrace s j)) (hpp : d.presence (mindTrace s j) ≤ Cp) (hCm : 0 ≤ Cm)
    (hW : Wm ≤ mindRelation s i j) (hx0 : 0 ≤ mindActivity s i) (hx : mindActivity s i ≤ xp)
    (hmm : 0 < mm) (hm : mm ≤ d.gain (fun a b ↦ |assembledResidual d u s a b|))
    (hΔ : 0 < (1 - d.β) * Cm * (Ip - e) - d.β * xp * max (Cp - Wm) 0) :
    assembledDrift d u q s (.inl (i, j)) ≤
      -(mm * ((1 - d.β) * Cm * (Ip - e) - d.β * xp * max (Cp - Wm) 0)) := by
  set c := d.presence (mindTrace s j)
  set E := d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l
  set m := d.gain (fun a b ↦ |assembledResidual d u s a b|)
  have hE : E ≤ -(Ip - e) := by simp only [E]; linarith
  have hE0 : E ≤ 0 := by linarith
  have h1 : (1 - d.β) * c * E ≤ -((1 - d.β) * Cm * (Ip - e)) := by
    have : c * E ≤ Cm * E := by nlinarith
    have : Cm * E ≤ -(Cm * (Ip - e)) := by nlinarith
    nlinarith
  have h2 : d.β * mindActivity s i * (c - mindRelation s i j) ≤ d.β * xp * max (Cp - Wm) 0 := by
    have hm0 : 0 ≤ max (Cp - Wm) 0 := le_max_right _ _
    have : c - mindRelation s i j ≤ max (Cp - Wm) 0 := (by linarith : c - mindRelation s i j ≤
      Cp - Wm).trans (le_max_left _ _)
    have : mindActivity s i * (c - mindRelation s i j) ≤ xp * max (Cp - Wm) 0 := by
      nlinarith [mul_le_mul_of_nonneg_left this hx0, mul_le_mul_of_nonneg_right hx hm0]
    nlinarith
  have hb : (1 - d.β) * c * E + d.β * mindActivity s i * (c - mindRelation s i j) ≤
      -((1 - d.β) * Cm * (Ip - e) - d.β * xp * max (Cp - Wm) 0) := by linarith
  have he' : assembledDrift d u q s (.inl (i, j)) =
      ((1 - d.β) * c * E + d.β * mindActivity s i * (c - mindRelation s i j)) * m := by
    simp only [assembledDrift, Sum.elim_inl, c, E, m]
  rw [he']
  nlinarith [mul_le_mul_of_nonneg_left hm hΔ.le]

end Writes

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.17a (C4): a content's activity on the verified continuing reference of draw z. -/
def LearningRun.refAct (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  C.refCoordinate z (.inr (.inl i)) t

/-- 04.17: the reference state of draw z at time t. -/
def LearningRun.refState (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ) :
    MindState (Fin N) n T Λ :=
  (C.reference z).path.IccExtend C.horizon.coe_nonneg t

/-- 04.17: the complete drift of the continuing reference of draw z at time t, with that
reference's own input and focus mode. -/
def LearningRun.refDrift (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ) :
    MindState (Fin N) n T Λ :=
  assembledDrift C.data.toPhysicalNoiseData.data ((C.reference z).input t)
    ((C.reference z).mode t) (C.refState z t)

/-- 04.17 (B), (O): sender j's presence c(r_j) on the continuing reference of draw z. -/
def LearningRun.refPresence (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (j : Fin N) (t : ℝ) : ℝ :=
  C.data.toPhysicalNoiseData.data.presence (mindTrace (C.refState z t) j)

/-- 04.17 (B), (O): receiver i's prediction error E_i=e_i-Σ_l W_il x_l on the continuing
reference of draw z, its drive taken with the reference's own input and focus mode. -/
def LearningRun.refError (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  C.data.toPhysicalNoiseData.data.drive ((C.reference z).input t i) ((C.reference z).mode t i)
      (mindValue (C.refState z t) i) -
    ∑ l, mindRelation (C.refState z t) i l * mindActivity (C.refState z t) l

/-- 04.17 (B), (O): the write gain M(|δ|) on the continuing reference of draw z. -/
def LearningRun.refGain (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (t : ℝ) : ℝ :=
  C.data.toPhysicalNoiseData.data.gain
    (fun a b ↦ |assembledResidual C.data.toPhysicalNoiseData.data ((C.reference z).input t)
      (C.refState z t) a b|)

/-- 04.17a (C6): content i's raw input besides cue c's route, on the reference of draw z. -/
def LearningRun.refOtherInput (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i c : Fin N)
    (t : ℝ) : ℝ :=
  otherInput C.data.toPhysicalNoiseData.data ((C.reference z).input t) ((C.reference z).mode t)
    (C.refState z t) i c

/-- 04.17a (C3): the rest of the pool beside content i, on the reference of draw z. -/
def LearningRun.refOtherLoad (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  otherLoad C.data.toPhysicalNoiseData.data ((C.reference z).input t) ((C.reference z).mode t)
    (C.refState z t) i

/-- 04.33 (TC11): content i's drive D(u,q,v) on the reference of draw z, with that reference's
own input and focus mode. -/
def LearningRun.refDrive (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  C.data.toPhysicalNoiseData.data.drive ((C.reference z).input t i) ((C.reference z).mode t i)
    (mindValue (C.refState z t) i)

/-- 04.33 (TC11): content i's raw input besides its drive, residue plus every relation times
its sender's activity, on the reference of draw z. -/
def LearningRun.refNondrive (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  C.data.toPhysicalNoiseData.data.residue (mindTrace (C.refState z t) i) +
    ∑ l, mindRelation (C.refState z t) i l * mindActivity (C.refState z t) l

/-- 04.33 (TC11): content i's full relation prediction Σ_l W_il x_l on the reference of
draw z. -/
def LearningRun.refPrediction (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (t : ℝ) :
    ℝ :=
  ∑ l, mindRelation (C.refState z t) i l * mindActivity (C.refState z t) l

/-- 04.17a (C3): content i's transformed input J_i=ψ(I_i) on the reference of draw z. -/
def LearningRun.refInput (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  assembledInputs C.data.toPhysicalNoiseData.data ((C.reference z).input t)
    ((C.reference z).mode t) (C.refState z t) i

/-- 04.17a (C4): reference activity is nonnegative, since the continuing reference is
physical. -/
theorem learningRun_refAct_nonneg (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    (t : ℝ) : 0 ≤ C.refAct z i t := by
  unfold LearningRun.refAct LearningRun.refCoordinate
  rw [ContinuousMap.coe_IccExtend]
  exact ((C.reference z).physical _).1 i

/-- 04.17 (W): on the continuing reference, a relation's change over [t₀,t₁] is the integral
of its complete II drift. -/
theorem learningRun_relation_change (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) :
    C.refCoordinate z (.inl (i, j)) t1 - C.refCoordinate z (.inl (i, j)) t0 =
      ∫ s in t0..t1, C.refDrift z s (.inl (i, j)) := by
  set R := C.reference z
  have hH := C.horizon.coe_nonneg
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i, j))
  have hint : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume 0 C.horizon :=
    ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
  have hsub (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ C.horizon) :
      IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume 0 b :=
    hint.mono_set (by
      rw [uIcc_of_le hb0, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl hb)
  have e1 := learningReference_relation R i j (h0.trans h01) h1
  have e0 := learningReference_relation R i j h0 (h01.trans h1)
  unfold LearningRun.refCoordinate
  rw [e1, e0]
  have := intervalIntegral.integral_interval_sub_left (hsub t1 (h0.trans h01) h1)
    (hsub t0 h0 (h01.trans h1))
  change (∫ s in (0 : ℝ)..t1, C.refDrift z s (.inl (i, j))) -
    (∫ s in (0 : ℝ)..t0, C.refDrift z s (.inl (i, j))) = _ at this
  unfold LearningRun.refDrift LearningRun.refState at this ⊢
  linarith

/-- 04.17 (W): a lower rate on a relation's complete drift over [t₀,t₁] gives at least that
rate times the duration of increase on the continuing reference. -/
theorem learningRun_relation_lower (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 rate : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon)
    (hrate : ∀ s ∈ Icc t0 t1, rate ≤ C.refDrift z s (.inl (i, j))) :
    rate * (t1 - t0) ≤ C.refCoordinate z (.inl (i, j)) t1 - C.refCoordinate z (.inl (i, j)) t0 := by
  rw [learningRun_relation_change C z i j h0 h01 h1]
  have hH := C.horizon.coe_nonneg
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i, j))
  have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume 0 C.horizon :=
    ⟨proj.integrable_comp (C.reference z).integrable.1,
      proj.integrable_comp (C.reference z).integrable.2⟩
  have hint : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume t0 t1 :=
    hall.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le hH]
      exact Icc_subset_Icc h0 h1)
  have h := intervalIntegral.integral_mono_on h01 intervalIntegrable_const hint hrate
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- 04.17 (W), retention: an upper rate on a relation's complete drift over [t₀,t₁] bounds its
increase on the continuing reference by that rate times the duration. -/
theorem learningRun_relation_upper (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 rate : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon)
    (hrate : ∀ s ∈ Icc t0 t1, C.refDrift z s (.inl (i, j)) ≤ rate) :
    C.refCoordinate z (.inl (i, j)) t1 - C.refCoordinate z (.inl (i, j)) t0 ≤ rate * (t1 - t0) := by
  rw [learningRun_relation_change C z i j h0 h01 h1]
  have hH := C.horizon.coe_nonneg
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i, j))
  have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume 0 C.horizon :=
    ⟨proj.integrable_comp (C.reference z).integrable.1,
      proj.integrable_comp (C.reference z).integrable.2⟩
  have hint : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume t0 t1 :=
    hall.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le hH]
      exact Icc_subset_Icc h0 h1)
  have h := intervalIntegral.integral_mono_on h01 hint intervalIntegrable_const hrate
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- 04.17a (C4): a lower target bound c on (t₀,t] and a start at least z₀ keep the reference
activity at t at or above the held curve toward c from z₀. -/
theorem learningRun_refAct_lower (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    {t0 t c z0 : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ C.horizon)
    (hz0 : z0 ≤ C.refAct z i t0) (hc : ∀ s ∈ Ioc t0 t, c ≤ (C.reference z).target i s) :
    referenceActivity C.data.toPhysicalNoiseData.data.activity.ν c z0 (t - t0) ≤
      C.refAct z i t :=
  (referenceActivity_start_mono hz0).trans
    ((learningReference_activity_bounds (C.reference z) i h0 ht hH).1 hc)

/-- 04.17a (C4): an upper target bound c on (t₀,t] and a start at most z₀ keep the reference
activity at t at or below the held curve toward c from z₀. -/
theorem learningRun_refAct_upper (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    {t0 t c z0 : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ C.horizon)
    (hz0 : C.refAct z i t0 ≤ z0) (hc : ∀ s ∈ Ioc t0 t, (C.reference z).target i s ≤ c) :
    C.refAct z i t ≤
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν c z0 (t - t0) :=
  ((learningReference_activity_bounds (C.reference z) i h0 ht hH).2 hc).trans
    (referenceActivity_start_mono hz0)

/-- 04.17a (C4)–(C5): an act window on the continuing reference of draw z, for any read. From
phase p to U≤H: the winner's target is at least its lower target and its start at least its
lower start, and once its activity reaches `need` its read is at the action bar plus the
score error (read); its held curve reaches `need` by U. Every other output's target is at
most its upper target from its upper start, and while its activity is under that held curve
its read is below the bar minus the score error. Nothing is assumed about scores beyond the
read's own values at the bounded activities. -/
structure LearningTargetWindow (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    (p U : ℝ) where
  phase_nonneg : 0 ≤ p
  phase_le : p ≤ U
  within : U ≤ C.horizon
  output : C.data.reads.outputs i = true
  need : ℝ
  read : need ≤ C.refAct z i U → C.data.reads.actionBar + C.error ≤ C.score z i U
  winnerTarget : ℝ
  winnerStart : ℝ
  winner_start : winnerStart ≤ C.refAct z i p
  winner_target : ∀ s ∈ Ioc p U, winnerTarget ≤ (C.reference z).target i s
  winner_reach : need ≤
    referenceActivity C.data.toPhysicalNoiseData.data.activity.ν winnerTarget winnerStart (U - p)
  rivalTarget : Fin N → ℝ
  rivalStart : Fin N → ℝ
  rival_start : ∀ j, j ≠ i → C.data.reads.outputs j = true → C.refAct z j p ≤ rivalStart j
  rival_target : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ s ∈ Ioc p U,
    (C.reference z).target j s ≤ rivalTarget j
  rival_read : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc p U,
    C.refAct z j t ≤ referenceActivity C.data.toPhysicalNoiseData.data.activity.ν
      (rivalTarget j) (rivalStart j) (t - p) →
    C.score z j t < C.data.reads.actionBar - C.error

/-- 04.17a (C5): the reference score window of a target window: the held curves put the
winner at the bar plus the error at U and every rival below the bar minus the error through
U. -/
def LearningTargetWindow.margins {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {i : Fin N}
    {p U : ℝ} (W : LearningTargetWindow C z i p U) : LearningWindowMargins C z i p U where
  phase := p
  phase_nonneg := W.phase_nonneg
  phase_lower := le_rfl
  lower_nonneg := W.phase_nonneg
  ordered := W.phase_le
  within := W.within
  output := W.output
  winner := W.read (W.winner_reach.trans (learningRun_refAct_lower C z i W.phase_nonneg
    W.phase_le W.within W.winner_start W.winner_target))
  before := by
    intro j _ t ht
    exact absurd ht.2 (not_lt.mpr ht.1)
  rivals := by
    intro j hj hout t ht
    exact W.rival_read j hj hout t ht (learningRun_refAct_upper C z j W.phase_nonneg ht.1
      (ht.2.trans W.within) (W.rival_start j hj hout)
      (fun s hs ↦ W.rival_target j hj hout s ⟨hs.1, hs.2.trans ht.2⟩))

/-- 04.17a (C4)–(C5): an exclusion window for output i on the continuing reference of draw z:
on [a,b]⊆[0,H] its target is at most `target`, its start at most `start`, and while its
activity is under that held curve its read is below the action bar minus the score error. -/
structure LearningExclusion (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    (a b : ℝ) where
  lower_nonneg : 0 ≤ a
  within : b ≤ C.horizon
  target : ℝ
  start : ℝ
  start_ge : C.refAct z i a ≤ start
  target_ge : ∀ s ∈ Ioc a b, (C.reference z).target i s ≤ target
  read : ∀ t ∈ Icc a b, C.refAct z i t ≤
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν target start (t - a) →
    C.score z i t < C.data.reads.actionBar - C.error

/-- 04.17a (C5): an exclusion window keeps the reference score below the action bar minus the
score error throughout [a,b]. -/
theorem LearningExclusion.below {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {i : Fin N}
    {a b : ℝ} (E : LearningExclusion C z i a b) :
    ∀ t ∈ Icc a b, C.score z i t < C.data.reads.actionBar - C.error := fun t ht ↦
  E.read t ht (learningRun_refAct_upper C z i E.lower_nonneg ht.1 (ht.2.trans E.within)
    E.start_ge (fun s hs ↦ E.target_ge s ⟨hs.1, hs.2.trans ht.2⟩))

/-- 04.17a (C5), V: on the corridor event, a reference score below the action bar minus the
computed score error throughout [a,b]⊆[0,H] excludes every actual act of that output in
[a,b], in every native slot. -/
theorem learningRun_no_act (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    (i : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ C.horizon)
    (below : ∀ t ∈ Icc a b, C.score z i t < C.data.reads.actionBar - C.error) (k : ℕ) :
    z ∉ C.act k i a b := by
  intro hact
  obtain ⟨t, he, ht⟩ := (learningRun_act_iff C k i a b z).mp hact
  have hat := ((C.schedule z).search k).attained t i he
  have hq := hat.2.2
  change 0 ≤ C.data.reads.guards false _ i at hq
  by_cases hout : C.data.reads.outputs i = true
  · have hq' : C.data.reads.actionBar ≤
        learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i t := by
      simpa [PhysicalNativeReads.guards, hout, learningScoreActual] using hq
    have hd := (abs_le.mp (learning_score_distance C.control _ C.output_regular
      z hz i t ⟨ha.trans ht.1, ht.2.trans hb⟩)).2
    have hr := below t ht
    change learningScoreReference C.reference C.data.reads.output z i t <
      _ - C.control.scoreError C.data.reads.output C.output_regular at hr
    linarith
  · have hf : C.data.reads.outputs i = false := Bool.eq_false_iff.mpr hout
    simp [PhysicalNativeReads.guards, hf] at hq
    norm_num at hq

/-- 04.26 (R1): reference awareness, attention and unique-score margins for content i at
every time of [0,H] select i at every native focus release kρ≤H on the corridor event: each
release is kρ and each search returns i there, so its own pulse is renewed without a gap
throughout [0,H]. -/
theorem learningRun_focus_renewal (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (i : Fin N) {z : Ω} (hz : z ∈ C.good)
    (R1 : ∀ t ∈ Icc 0 (C.horizon : ℝ), LearningFocusMargin C hY z i t) :
    (∀ k : ℕ, (k : ℝ) * C.data.pause true ≤ C.horizon →
      (C.focus z).release k = k * C.data.pause true ∧
      ((C.focus z).search k).event = some ((k : ℝ) * C.data.pause true, i)) ∧
    ∀ t ∈ Icc 0 (C.horizon : ℝ), (C.data.toPhysicalNoiseData.globalData z).pulse t i = 1 := by
  have hρ : 0 < C.data.pause true := (C.focus z).positive_pause
  have step : ∀ k : ℕ, (k : ℝ) * C.data.pause true ≤ C.horizon →
      (C.focus z).release k = k * C.data.pause true ∧
      ((C.focus z).search k).event = some ((k : ℝ) * C.data.pause true, i) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hr : (C.focus z).release 0 = 0 := (C.focus z).initial_release
      have h0 : (C.focus z).release 0 ∈ Icc 0 (C.horizon : ℝ) := by
        rw [hr]; exact ⟨le_rfl, C.horizon.coe_nonneg⟩
      refine ⟨by simp [hr], ?_⟩
      have he := learningRun_focus_release C hY z hz 0 i h0 (R1 _ h0)
      rw [he, hr]
      simp
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) * C.data.pause true ≤ C.horizon := by
        have : (k : ℝ) * C.data.pause true ≤ ((k + 1 : ℕ) : ℝ) * C.data.pause true := by
          push_cast; nlinarith
        linarith
      obtain ⟨hrk, hek⟩ := ih hk'
      have hr : (C.focus z).release (k + 1) = ((k + 1 : ℕ) : ℝ) * C.data.pause true := by
        rw [(C.focus z).next_release k _ i hek]
        change (k : ℝ) * C.data.pause true + C.data.pause true = _
        push_cast; ring
      have hmem : (C.focus z).release (k + 1) ∈ Icc 0 (C.horizon : ℝ) := by
        rw [hr]; exact ⟨by positivity, hk⟩
      refine ⟨hr, ?_⟩
      have he := learningRun_focus_release C hY z hz (k + 1) i hmem (R1 _ hmem)
      rw [he, hr]
  refine ⟨step, ?_⟩
  intro t ht
  rw [physicalGlobal_native_focus_field _ C.horizon t ht i]
  change nativeFocusPulse (C.focus z) t i = 1
  unfold nativeFocusPulse
  apply ite_eq_left
  set k := ⌊t / C.data.pause true⌋₊
  have hk1 : (k : ℝ) ≤ t / C.data.pause true := Nat.floor_le (div_nonneg ht.1 hρ.le)
  have hk2 : t / C.data.pause true < k + 1 := Nat.lt_floor_add_one _
  have hkt : (k : ℝ) * C.data.pause true ≤ t := (le_div_iff₀ hρ).mp hk1
  have htk : t < (k : ℝ) * C.data.pause true + C.data.pause true := by
    have := (div_lt_iff₀ hρ).mp hk2
    linarith
  exact ⟨k, _, (step k (hkt.trans ht.2)).2, hkt, htk⟩

/-- 04.17 (B), (W): on the continuing reference of draw z, a held link j→i whose sender
presence stays in [p₋,p₊], receiver activity at least a≥0, link at most w₊ with 0≤w₊<p₋,
prediction error at least -E*, E*≥0, and gain at least m₋≥0 throughout [t₀,t₁] rises by at
least m₋d₊(t₁-t₀), d₊=βa(p₋-w₊)-(1-β)p₊E*≥0, with both terms of II kept. -/
theorem learningRun_binding_gain (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 pm pp a wp Es mm : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon)
    (hβ0 : 0 ≤ C.data.toPhysicalNoiseData.data.β) (hβ1 : C.data.toPhysicalNoiseData.data.β ≤ 1)
    (hp : ∀ s ∈ Icc t0 t1, pm ≤ C.refPresence z j s ∧ C.refPresence z j s ≤ pp)
    (ha : 0 ≤ a) (hx : ∀ s ∈ Icc t0 t1, a ≤ C.refAct z i s)
    (hW : ∀ s ∈ Icc t0 t1, C.refCoordinate z (.inl (i, j)) s ≤ wp)
    (hwp0 : 0 ≤ wp) (hwp : wp < pm) (hEs : 0 ≤ Es) (hE : ∀ s ∈ Icc t0 t1, -Es ≤ C.refError z i s)
    (hmm : 0 ≤ mm) (hm : ∀ s ∈ Icc t0 t1, mm ≤ C.refGain z s)
    (hd : 0 ≤ C.data.toPhysicalNoiseData.data.β * a * (pm - wp) -
      (1 - C.data.toPhysicalNoiseData.data.β) * pp * Es) :
    mm * (C.data.toPhysicalNoiseData.data.β * a * (pm - wp) -
      (1 - C.data.toPhysicalNoiseData.data.β) * pp * Es) * (t1 - t0) ≤
      C.refCoordinate z (.inl (i, j)) t1 - C.refCoordinate z (.inl (i, j)) t0 :=
  learningRun_relation_lower C z i j h0 h01 h1 fun s hs ↦
    binding_drift_lower _ _ _ _ i j hβ0 hβ1 (hp s hs).1 (hp s hs).2 ha (hx s hs) (hW s hs) hwp0
      hwp hEs (hE s hs) hmm (hm s hs) hd

/-- 04.17 (O), (W): on the continuing reference of draw z, a route j→r to a predicted
receiver whose sender presence stays in [p₋,p₊] with p₋≥0, whose prediction exceeds its drive
by s₋≥0, with link at least zero, receiver activity at most a₀ and gain at least m₋≥0
throughout [t₀,t₁] falls by at least m₋d₋(t₁-t₀), d₋=(1-β)p₋s₋-βa₀p₊≥0. -/
theorem learningRun_omission_loss (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (r j : Fin N)
    {t0 t1 pm pp sm a0 mm : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon)
    (hβ0 : 0 ≤ C.data.toPhysicalNoiseData.data.β) (hβ1 : C.data.toPhysicalNoiseData.data.β ≤ 1)
    (hp : ∀ s ∈ Icc t0 t1, pm ≤ C.refPresence z j s ∧ C.refPresence z j s ≤ pp)
    (hpm : 0 ≤ pm) (hsm : 0 ≤ sm) (hE : ∀ s ∈ Icc t0 t1, C.refError z r s ≤ -sm)
    (hW : ∀ s ∈ Icc t0 t1, 0 ≤ C.refCoordinate z (.inl (r, j)) s)
    (hx : ∀ s ∈ Icc t0 t1, C.refAct z r s ≤ a0)
    (hmm : 0 ≤ mm) (hm : ∀ s ∈ Icc t0 t1, mm ≤ C.refGain z s)
    (hd : 0 ≤ (1 - C.data.toPhysicalNoiseData.data.β) * pm * sm -
      C.data.toPhysicalNoiseData.data.β * a0 * pp) :
    mm * ((1 - C.data.toPhysicalNoiseData.data.β) * pm * sm -
      C.data.toPhysicalNoiseData.data.β * a0 * pp) * (t1 - t0) ≤
      C.refCoordinate z (.inl (r, j)) t0 - C.refCoordinate z (.inl (r, j)) t1 := by
  have h := learningRun_relation_upper C z r j h0 h01 h1 fun s hs ↦
    omission_drift_upper _ _ _ _ r j hβ0 hβ1 (hp s hs).1 (hp s hs).2 hpm hsm (hE s hs) (hW s hs)
      (learningRun_refAct_nonneg C z r s) (hx s hs) hmm (hm s hs) hd
  linarith

/-- 04.17a (C3)–(C6), success side: an act window for output i at cue-link level w≥0 and
cue-activity level a≥0 from cue c on the reference of draw z. On (p,U] i's other raw input is
at least B and the rest of the pool at most S, so a link of at least w and cue activity of at
least a keep i's target at least [ψ(wa+B)/(ψ(wa+B)+S)-g]_+; from i's start that held curve
reaches `need` by U, where i's read is at the action bar plus the score error; every other
output is held below as in a target window. -/
structure LinkedWindow (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i c : Fin N)
    (p U w cue : ℝ) where
  phase_nonneg : 0 ≤ p
  phase_le : p ≤ U
  within : U ≤ C.horizon
  output : C.data.reads.outputs i = true
  link_nonneg : 0 ≤ w
  cue_nonneg : 0 ≤ cue
  rest : ℝ
  rest_le : ∀ s ∈ Ioc p U, rest ≤ C.refOtherInput z i c s
  load : ℝ
  load_ge : ∀ s ∈ Ioc p U, C.refOtherLoad z i s ≤ load
  need : ℝ
  read : need ≤ C.refAct z i U → C.data.reads.actionBar + C.error ≤ C.score z i U
  winnerStart : ℝ
  winner_start : winnerStart ≤ C.refAct z i p
  winner_reach : need ≤ referenceActivity C.data.toPhysicalNoiseData.data.activity.ν
    (max (C.data.toPhysicalNoiseData.data.transform.ψ (w * cue + rest) /
      (C.data.toPhysicalNoiseData.data.transform.ψ (w * cue + rest) + load) -
        C.data.toPhysicalNoiseData.data.activity.g) 0) winnerStart (U - p)
  rivalTarget : Fin N → ℝ
  rivalStart : Fin N → ℝ
  rival_start : ∀ j, j ≠ i → C.data.reads.outputs j = true → C.refAct z j p ≤ rivalStart j
  rival_target : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ s ∈ Ioc p U,
    (C.reference z).target j s ≤ rivalTarget j
  rival_read : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc p U,
    C.refAct z j t ≤ referenceActivity C.data.toPhysicalNoiseData.data.activity.ν
      (rivalTarget j) (rivalStart j) (t - p) →
    C.score z j t < C.data.reads.actionBar - C.error

/-- 04.17a (C6): a success certificate at link level w and cue level a, with a link of at
least w and cue activity of at least a on (p,U], gives a target window: the (C3) share bound
is derived from the link, cue, input and load bounds. -/
def LinkedWindow.toWindow {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {i c : Fin N}
    {p U w cue : ℝ} (W : LinkedWindow C z i c p U w cue)
    (hlink : ∀ s ∈ Ioc p U, w ≤ C.refCoordinate z (.inl (i, c)) s)
    (hcue : ∀ s ∈ Ioc p U, cue ≤ C.refAct z c s) :
    LearningTargetWindow C z i p U where
  phase_nonneg := W.phase_nonneg
  phase_le := W.phase_le
  within := W.within
  output := W.output
  need := W.need
  read := W.read
  winnerTarget := max (C.data.toPhysicalNoiseData.data.transform.ψ (w * cue + W.rest) /
      (C.data.toPhysicalNoiseData.data.transform.ψ (w * cue + W.rest) + W.load) -
        C.data.toPhysicalNoiseData.data.activity.g) 0
  winnerStart := W.winnerStart
  winner_start := W.winner_start
  winner_target := fun s hs ↦ le_target_of_link _ _ _ _ i c W.link_nonneg (hlink s hs)
    W.cue_nonneg (hcue s hs) (W.rest_le s hs) (W.load_ge s hs)
  winner_reach := W.winner_reach
  rivalTarget := W.rivalTarget
  rivalStart := W.rivalStart
  rival_start := W.rival_start
  rival_target := W.rival_target
  rival_read := W.rival_read

/-- 04.17a (C3)–(C6), failure side: an exclusion window for output i at cue-link level w≥0
and cue-activity level A from cue c on the reference of draw z. On (a,b] i's other raw input
is at most B and the rest of the pool at least S>0, so a link of at most w and cue activity
of at most A keep i's target at most [ψ(wA+B)/(ψ(wA+B)+S)-g]_+; while i's activity is under
that held curve from its start, its read is below the action bar minus the score error. -/
structure LinkedExclusion (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i c : Fin N)
    (a b w cue : ℝ) where
  lower_nonneg : 0 ≤ a
  within : b ≤ C.horizon
  link_nonneg : 0 ≤ w
  rest : ℝ
  rest_ge : ∀ s ∈ Ioc a b, C.refOtherInput z i c s ≤ rest
  load : ℝ
  load_pos : 0 < load
  load_le : ∀ s ∈ Ioc a b, load ≤ C.refOtherLoad z i s
  start : ℝ
  start_ge : C.refAct z i a ≤ start
  read : ∀ t ∈ Icc a b, C.refAct z i t ≤
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν
        (max (C.data.toPhysicalNoiseData.data.transform.ψ (w * cue + rest) /
          (C.data.toPhysicalNoiseData.data.transform.ψ (w * cue + rest) + load) -
            C.data.toPhysicalNoiseData.data.activity.g) 0) start (t - a) →
    C.score z i t < C.data.reads.actionBar - C.error

/-- 04.17a (C6): a failure certificate at link level w and cue level A, with a link of at
most w and cue activity of at most A on (a,b], gives an exclusion window: the (C3) share bound
is derived from the link, cue, input and load bounds. -/
def LinkedExclusion.toExclusion {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {i c : Fin N}
    {a b w cue : ℝ} (E : LinkedExclusion C z i c a b w cue)
    (hlink : ∀ s ∈ Ioc a b, C.refCoordinate z (.inl (i, c)) s ≤ w)
    (hcue : ∀ s ∈ Ioc a b, C.refAct z c s ≤ cue) :
    LearningExclusion C z i a b where
  lower_nonneg := E.lower_nonneg
  within := E.within
  target := max (C.data.toPhysicalNoiseData.data.transform.ψ (w * cue + E.rest) /
      (C.data.toPhysicalNoiseData.data.transform.ψ (w * cue + E.rest) + E.load) -
        C.data.toPhysicalNoiseData.data.activity.g) 0
  start := E.start
  start_ge := E.start_ge
  target_ge := fun s hs ↦ target_le_of_link _ _ _ _ i c E.link_nonneg (hlink s hs)
    (learningRun_refAct_nonneg C z c s) (hcue s hs) (E.rest_ge s hs) E.load_pos
    (E.load_le s hs)
  read := E.read

/-- 04.17a (C4): from a start at or below its target, the held curve rises with time. -/
theorem referenceActivity_time_mono {ν c z t t' : ℝ} (hν : 0 ≤ ν) (hz : z ≤ c) (ht : t ≤ t') :
    referenceActivity ν c z t ≤ referenceActivity ν c z t' := by
  unfold referenceActivity
  have : Real.exp (-ν * t') ≤ Real.exp (-ν * t) := Real.exp_le_exp.mpr (by nlinarith)
  nlinarith

/-- 04.17a (C6), (C4): on (t₀,t], a link of at least w≥0 from cue c, cue activity at least
a≥0, other raw input at least B and the rest of the pool at most S keep content i's target at
least [ψ(wa+B)/(ψ(wa+B)+S)-g]_+, so its reference activity at t is at least that held curve
from any lower start z₀ at t₀. -/
theorem learningRun_linked_rise (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i c : Fin N)
    {t0 t w a B S z0 : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ C.horizon) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hz0 : z0 ≤ C.refAct z i t0)
    (hlink : ∀ s ∈ Ioc t0 t, w ≤ C.refCoordinate z (.inl (i, c)) s)
    (hcue : ∀ s ∈ Ioc t0 t, a ≤ C.refAct z c s)
    (hrest : ∀ s ∈ Ioc t0 t, B ≤ C.refOtherInput z i c s)
    (hload : ∀ s ∈ Ioc t0 t, C.refOtherLoad z i s ≤ S) :
    referenceActivity C.data.toPhysicalNoiseData.data.activity.ν
      (max (C.data.toPhysicalNoiseData.data.transform.ψ (w * a + B) /
        (C.data.toPhysicalNoiseData.data.transform.ψ (w * a + B) + S) -
          C.data.toPhysicalNoiseData.data.activity.g) 0) z0 (t - t0) ≤ C.refAct z i t :=
  learningRun_refAct_lower C z i h0 ht hH hz0 fun s hs ↦
    le_target_of_link _ _ _ _ i c hw (hlink s hs) ha (hcue s hs) (hrest s hs) (hload s hs)

/-- 04.17a (C6), (C4): on (t₀,t], a link of at most w≥0 from cue c, cue activity at most A,
other raw input at most B and the rest of the pool at least S>0 keep content i's target at
most [ψ(wA+B)/(ψ(wA+B)+S)-g]_+, so its reference activity at t is at most that held curve
from any upper start z₀ at t₀. -/
theorem learningRun_linked_fall (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i c : Fin N)
    {t0 t w A B S z0 : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ C.horizon) (hw : 0 ≤ w)
    (hS : 0 < S) (hz0 : C.refAct z i t0 ≤ z0)
    (hlink : ∀ s ∈ Ioc t0 t, C.refCoordinate z (.inl (i, c)) s ≤ w)
    (hcue : ∀ s ∈ Ioc t0 t, C.refAct z c s ≤ A)
    (hrest : ∀ s ∈ Ioc t0 t, C.refOtherInput z i c s ≤ B)
    (hload : ∀ s ∈ Ioc t0 t, S ≤ C.refOtherLoad z i s) :
    C.refAct z i t ≤ referenceActivity C.data.toPhysicalNoiseData.data.activity.ν
      (max (C.data.toPhysicalNoiseData.data.transform.ψ (w * A + B) /
        (C.data.toPhysicalNoiseData.data.transform.ψ (w * A + B) + S) -
          C.data.toPhysicalNoiseData.data.activity.g) 0) z0 (t - t0) :=
  learningRun_refAct_upper C z i h0 ht hH hz0 fun s hs ↦
    target_le_of_link _ _ _ _ i c hw (hlink s hs) (learningRun_refAct_nonneg C z c s)
      (hcue s hs) (hrest s hs) hS (hload s hs)

/-- 04.17a (C4): at any nonnegative time the held curve lies at most the larger of its start
and its target. -/
theorem referenceActivity_le_max {ν c z t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    referenceActivity ν c z t ≤ max z c := by
  unfold referenceActivity
  have he0 := Real.exp_pos (-ν * t)
  have he1 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rcases le_total z c with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- 04.17a (E): bounds on the variation-of-constants value e^{-V(Δ)}(w₀+∫₀^Δ e^{V}F),
V(s)=∫₀^s μ. With μ≤a, a>0, F≥f≥0 and w₀≥0 it is at least w₀e^{-aΔ}+(f/a)(1-e^{-aΔ}); with
μ≥a and F≤f, f≥0, it is at most max{w₀,0}e^{-aΔ}+(f/a)(1-e^{-aΔ}). -/
theorem variation_bounds {Δ a f w0 : ℝ} (hΔ : 0 ≤ Δ) (ha : 0 < a) (μ F : ℝ → ℝ)
    (hμ : IntervalIntegrable μ volume 0 Δ) (hF : IntervalIntegrable F volume 0 Δ) :
    ((∀ s ∈ Icc 0 Δ, μ s ≤ a) → (∀ s ∈ Icc 0 Δ, f ≤ F s) → 0 ≤ f → 0 ≤ w0 →
      w0 * Real.exp (-a * Δ) + f / a * (1 - Real.exp (-a * Δ)) ≤
        Real.exp (-∫ u in (0:ℝ)..Δ, μ u) * (w0 + ∫ s in (0:ℝ)..Δ,
          Real.exp (∫ u in (0:ℝ)..s, μ u) * F s)) ∧
    ((∀ s ∈ Icc 0 Δ, a ≤ μ s) → (∀ s ∈ Icc 0 Δ, F s ≤ f) → 0 ≤ f →
      Real.exp (-∫ u in (0:ℝ)..Δ, μ u) * (w0 + ∫ s in (0:ℝ)..Δ,
          Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) ≤
        max w0 0 * Real.exp (-a * Δ) + f / a * (1 - Real.exp (-a * Δ))) := by
  set V : ℝ → ℝ := fun s ↦ ∫ u in (0:ℝ)..s, μ u with hV
  have hsub (s : ℝ) (hs : s ∈ Icc 0 Δ) : IntervalIntegrable μ volume 0 s :=
    hμ.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hΔ]; exact Icc_subset_Icc le_rfl hs.2)
  have hsub' (s : ℝ) (hs : s ∈ Icc 0 Δ) : IntervalIntegrable μ volume s Δ :=
    hμ.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le hΔ]; exact Icc_subset_Icc hs.1 le_rfl)
  have hVdiff (s : ℝ) (hs : s ∈ Icc 0 Δ) : V Δ - V s = ∫ u in s..Δ, μ u :=
    intervalIntegral.integral_interval_sub_left hμ (hsub s hs)
  have hVc : ContinuousOn V (uIcc 0 Δ) :=
    (hμ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hker : IntervalIntegrable (fun s ↦ Real.exp (V s - V Δ) * F s) volume 0 Δ :=
    hF.continuousOn_mul ((Real.continuous_exp.comp_continuousOn
      (hVc.sub continuousOn_const)))
  have hrw : Real.exp (-V Δ) * (w0 + ∫ s in (0:ℝ)..Δ, Real.exp (V s) * F s) =
      Real.exp (-V Δ) * w0 + ∫ s in (0:ℝ)..Δ, Real.exp (V s - V Δ) * F s := by
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    simp only
    rw [show V s - V Δ = -V Δ + V s by ring, Real.exp_add]
    ring
  have hexp : ∫ s in (0:ℝ)..Δ, Real.exp (-a * (Δ - s)) * f = f / a * (1 - Real.exp (-a * Δ)) := by
    have := exp_decay_integral a 0 Δ
    rw [sub_zero] at this
    have hI : ∫ s in (0:ℝ)..Δ, Real.exp (-a * (Δ - s)) = (1 - Real.exp (-a * Δ)) / a := by
      rw [eq_div_iff ha.ne', mul_comm]
      exact this
    rw [intervalIntegral.integral_mul_const, hI]
    ring
  have hcont : IntervalIntegrable (fun s ↦ Real.exp (-a * (Δ - s)) * f) volume 0 Δ :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const).intervalIntegrable _ _
  change (_ → _ → _ → _ → _ ≤ Real.exp (-V Δ) * _) ∧ (_ → _ → _ → Real.exp (-V Δ) * _ ≤ _)
  rw [hrw]
  constructor
  · intro hμa hFf hf hw0
    have hVa : V Δ ≤ a * Δ := by
      have := intervalIntegral.integral_mono_on hΔ hμ intervalIntegrable_const hμa
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      simpa [hV, mul_comm] using this
    have h1 : w0 * Real.exp (-a * Δ) ≤ Real.exp (-V Δ) * w0 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hw0
    have h2 : ∫ s in (0:ℝ)..Δ, Real.exp (-a * (Δ - s)) * f ≤
        ∫ s in (0:ℝ)..Δ, Real.exp (V s - V Δ) * F s := by
      apply intervalIntegral.integral_mono_on hΔ hcont hker
      intro s hs
      have hd : V Δ - V s ≤ a * (Δ - s) := by
        rw [hVdiff s hs]
        have := intervalIntegral.integral_mono_on hs.2 (hsub' s hs) intervalIntegrable_const
          (fun u hu ↦ hμa u ⟨hs.1.trans hu.1, hu.2⟩)
        simp only [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have he : Real.exp (-a * (Δ - s)) ≤ Real.exp (V s - V Δ) := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul he (hFf s hs) hf (Real.exp_pos _).le
    rw [hexp] at h2
    linarith
  · intro hμa hFf hf
    have hVa : a * Δ ≤ V Δ := by
      have := intervalIntegral.integral_mono_on hΔ intervalIntegrable_const hμ hμa
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      simpa [hV, mul_comm] using this
    have h1 : Real.exp (-V Δ) * w0 ≤ max w0 0 * Real.exp (-a * Δ) := by
      have hee : Real.exp (-V Δ) ≤ Real.exp (-a * Δ) := Real.exp_le_exp.mpr (by linarith)
      rcases le_total 0 w0 with hw | hw
      · rw [max_eq_left hw]
        nlinarith
      · rw [max_eq_right hw, zero_mul]
        nlinarith [Real.exp_pos (-V Δ)]
    have h2 : ∫ s in (0:ℝ)..Δ, Real.exp (V s - V Δ) * F s ≤
        ∫ s in (0:ℝ)..Δ, Real.exp (-a * (Δ - s)) * f := by
      apply intervalIntegral.integral_mono_on hΔ hker hcont
      intro s hs
      have hd : a * (Δ - s) ≤ V Δ - V s := by
        rw [hVdiff s hs]
        have := intervalIntegral.integral_mono_on hs.2 intervalIntegrable_const (hsub' s hs)
          (fun u hu ↦ hμa u ⟨hs.1.trans hu.1, hu.2⟩)
        simp only [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have he : Real.exp (V s - V Δ) ≤ Real.exp (-a * (Δ - s)) := Real.exp_le_exp.mpr (by linarith)
      have hk := (Real.exp_pos (V s - V Δ)).le
      calc Real.exp (V s - V Δ) * F s ≤ Real.exp (V s - V Δ) * f :=
            mul_le_mul_of_nonneg_left (hFf s hs) hk
        _ ≤ Real.exp (-a * (Δ - s)) * f := mul_le_mul_of_nonneg_right he hf
    rw [hexp] at h2
    linarith

/-- 04.17 (E): the loss rate A_ij=M[(1-β)c_j x_j+βx_i] of relation (i,j) on the reference of
draw z. -/
def LearningRun.refLoss (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N) (t : ℝ) : ℝ :=
  writerLoss C.data.toPhysicalNoiseData.data.β (C.refGain z t) (C.refPresence z j t)
    (C.refAct z j t) (C.refAct z i t)

/-- 04.17 (E): the forcing F_ij=Mc_j[(1-β)(e_i-Σ_{l≠j}W_il x_l)+βx_i] of relation (i,j) on
the reference of draw z, with every other sender in the prediction. -/
def LearningRun.refForcing (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N) (t : ℝ) : ℝ :=
  writerForcing C.data.toPhysicalNoiseData.data.β (C.refGain z t) (C.refPresence z j t)
    (C.refDrive z i t)
    (∑ l ∈ Finset.univ.erase j, mindRelation (C.refState z t) i l * mindActivity (C.refState z t) l)
    (C.refAct z i t)

/-- 04.17 (E): every complete II drift on the reference is its forcing minus its loss rate
times the relation. -/
theorem learningRun_drift_forcing_loss (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    (t : ℝ) : C.refDrift z t (.inl (i, j)) =
      C.refForcing z i j t - C.refLoss z i j t * C.refCoordinate z (.inl (i, j)) t :=
  assembled_writer_forcing_loss _ _ _ _ i j

/-- 04.17 (E): on [a,b]⊆[0,H] the loss rate and the forcing of a relation on the reference are
interval integrable: the gain is bounded and measurable along the measurable input, and the
rest is continuous. -/
theorem learningRun_loss_forcing_integrable (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω)
    (i j : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.horizon) :
    IntervalIntegrable (C.refLoss z i j) volume a b ∧
      IntervalIntegrable (C.refForcing z i j) volume a b := by
  set d := C.data.toPhysicalNoiseData.data
  set R := C.reference z
  have hreg : PhysicalCoefficientRegularity d := C.data.toPhysicalNoiseData.regular
  set x := fun s ↦ R.path.IccExtend C.horizon.coe_nonneg s
  have hxc : Continuous x := (R.path.IccExtend C.horizon.coe_nonneg).continuous
  have hxr (s : ℝ) (k : Fin N) : 0 ≤ mindTrace (x s) k := by
    simp only [x, ContinuousMap.coe_IccExtend]
    exact (R.physical _).2 k
  have hcj := presence_path_continuous d hreg x hxc hxr j
  have hact (k : Fin N) : Continuous (fun s ↦ mindActivity (x s) k) :=
    (continuous_apply _).comp hxc
  have hWc : Continuous (fun s ↦ mindRelation (x s) i j) := (continuous_apply _).comp hxc
  have hun : ∀ s ∈ Icc a b, 0 ≤ R.input s := fun s hs ↦
    R.input_nonnegative s ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hg : Continuous (fun s ↦ (1 - d.β) * d.presence (mindTrace (x s) j) *
      mindActivity (x s) j + d.β * mindActivity (x s) i) :=
    ((continuous_const.mul hcj).mul (hact j)).add (continuous_const.mul (hact i))
  have hA : IntervalIntegrable (C.refLoss z i j) volume a b := by
    have := gain_path_integrable d hreg hab R.input R.input_measurable hun x hxc
      (fun s _ ↦ hxr s) _ hg
    refine this.congr (fun s _ ↦ ?_)
    simp only [LearningRun.refLoss, writerLoss, LearningRun.refGain, LearningRun.refPresence,
      LearningRun.refAct, LearningRun.refCoordinate, LearningRun.refState, x, d, R, mindActivity]
  have hAW : IntervalIntegrable (fun s ↦ C.refLoss z i j s * C.refCoordinate z (.inl (i, j)) s)
      volume a b := hA.mul_continuousOn hWc.continuousOn
  have hD : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume a b := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i, j))
    have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inl (i, j))) volume 0 C.horizon :=
      ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
    exact hall.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le C.horizon.coe_nonneg]
      exact Icc_subset_Icc ha hb)
  refine ⟨hA, (hD.add hAW).congr (fun s _ ↦ ?_)⟩
  simp only [learningRun_drift_forcing_loss]
  ring

/-- 04.17 (E): on the reference of draw z, a relation over [t₀,t₁]⊆[0,H] is exactly
e^{-V}(W(t₀)+∫e^{V}F), with V the loss rate's integral from t₀: the variation-of-constants
identity, written in the time elapsed since t₀. -/
theorem learningRun_relation_variation (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) :
    C.refCoordinate z (.inl (i, j)) t1 =
      Real.exp (-∫ u in (0:ℝ)..(t1 - t0), C.refLoss z i j (u + t0)) *
        (C.refCoordinate z (.inl (i, j)) t0 + ∫ s in (0:ℝ)..(t1 - t0),
          Real.exp (∫ u in (0:ℝ)..s, C.refLoss z i j (u + t0)) * C.refForcing z i j (s + t0)) := by
  obtain ⟨hA, hF⟩ := learningRun_loss_forcing_integrable C z i j h0 h01 h1
  have hA' : IntervalIntegrable (fun u ↦ C.refLoss z i j (u + t0)) volume 0 (t1 - t0) := by
    have := hA.comp_add_right t0
    simpa using this
  have hF' : IntervalIntegrable (fun u ↦ C.refForcing z i j (u + t0)) volume 0 (t1 - t0) := by
    have := hF.comp_add_right t0
    simpa using this
  have hwc : Continuous (fun u ↦ C.refCoordinate z (.inl (i, j)) (u + t0)) :=
    ((continuous_apply (Sum.inl (i, j) : CoordinateIndex (Fin N) n T Λ)).comp
      ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous).comp
        (continuous_id.add continuous_const)
  have hw : ∀ s ∈ Icc 0 (t1 - t0), C.refCoordinate z (.inl (i, j)) (s + t0) =
      C.refCoordinate z (.inl (i, j)) t0 + (∫ u in (0:ℝ)..s,
        (C.refForcing z i j (u + t0) - C.refLoss z i j (u + t0) *
          C.refCoordinate z (.inl (i, j)) (u + t0))) + (fun _ ↦ (0 : ℝ)) s := by
    intro s hs
    have hc := learningRun_relation_change C z i j h0 (by linarith [hs.1] : t0 ≤ s + t0)
      (by linarith [hs.2] : s + t0 ≤ C.horizon)
    have hshift : ∫ u in t0..(s + t0), C.refDrift z u (.inl (i, j)) =
        ∫ u in (0:ℝ)..s, C.refDrift z (u + t0) (.inl (i, j)) := by
      rw [intervalIntegral.integral_comp_add_right (fun u ↦ C.refDrift z u (.inl (i, j))) t0]
      simp
    simp only [add_zero]
    rw [show (∫ u in (0:ℝ)..s, (C.refForcing z i j (u + t0) - C.refLoss z i j (u + t0) *
        C.refCoordinate z (.inl (i, j)) (u + t0))) =
        ∫ u in (0:ℝ)..s, C.refDrift z (u + t0) (.inl (i, j)) from
      intervalIntegral.integral_congr (fun u _ ↦ (learningRun_drift_forcing_loss C z i j _).symm)]
    linarith
  have hlv := linear_variation (sub_nonneg.mpr h01)
    (fun u ↦ C.refCoordinate z (.inl (i, j)) (u + t0)) (fun _ ↦ 0)
    (fun u ↦ C.refLoss z i j (u + t0)) (fun u ↦ C.refForcing z i j (u + t0)) hA' hF' hwc
    continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero,
    sub_add_cancel] at hlv
  exact hlv

/-- 04.17a (E), (B7), (P7): on the reference of draw z, over [t₀,t₁]⊆[0,H] with Δ=t₁-t₀: a loss
rate at most a>0 and forcing at least f≥0 from W(t₀)≥0 keep the relation at t₁ at least
W(t₀)e^{-aΔ}+(f/a)(1-e^{-aΔ}); a loss rate at least a and forcing at most f≥0 keep it at most
max{W(t₀),0}e^{-aΔ}+(f/a)(1-e^{-aΔ}). No sign of the relation in between is needed. -/
theorem learningRun_relation_exp_bounds (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 a f : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) (ha : 0 < a) :
    ((∀ s ∈ Icc t0 t1, C.refLoss z i j s ≤ a) → (∀ s ∈ Icc t0 t1, f ≤ C.refForcing z i j s) →
      0 ≤ f → 0 ≤ C.refCoordinate z (.inl (i, j)) t0 →
      C.refCoordinate z (.inl (i, j)) t0 * Real.exp (-a * (t1 - t0)) +
        f / a * (1 - Real.exp (-a * (t1 - t0))) ≤ C.refCoordinate z (.inl (i, j)) t1) ∧
    ((∀ s ∈ Icc t0 t1, a ≤ C.refLoss z i j s) → (∀ s ∈ Icc t0 t1, C.refForcing z i j s ≤ f) →
      0 ≤ f → C.refCoordinate z (.inl (i, j)) t1 ≤
        max (C.refCoordinate z (.inl (i, j)) t0) 0 * Real.exp (-a * (t1 - t0)) +
          f / a * (1 - Real.exp (-a * (t1 - t0)))) := by
  obtain ⟨hA, hF⟩ := learningRun_loss_forcing_integrable C z i j h0 h01 h1
  have hA' : IntervalIntegrable (fun u ↦ C.refLoss z i j (u + t0)) volume 0 (t1 - t0) := by
    simpa using hA.comp_add_right t0
  have hF' : IntervalIntegrable (fun u ↦ C.refForcing z i j (u + t0)) volume 0 (t1 - t0) := by
    simpa using hF.comp_add_right t0
  have hv := variation_bounds (w0 := C.refCoordinate z (.inl (i, j)) t0) (f := f)
    (sub_nonneg.mpr h01) ha _ _ hA' hF'
  rw [← learningRun_relation_variation C z i j h0 h01 h1] at hv
  have hmem (s : ℝ) (hs : s ∈ Icc 0 (t1 - t0)) : s + t0 ∈ Icc t0 t1 :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨fun hμ hF hf hw ↦ hv.1 (fun s hs ↦ hμ _ (hmem s hs)) (fun s hs ↦ hF _ (hmem s hs)) hf hw,
    fun hμ hF hf ↦ hv.2 (fun s hs ↦ hμ _ (hmem s hs)) (fun s hs ↦ hF _ (hmem s hs)) hf⟩

/-- 04.23 (F2): one episode of (E) on the reference of draw z over [t₀,t₁]⊆[0,H], from a start
written as an envelope l≥0 less (or plus) an accumulated error b≥0. With a nonnegative loss
rate the kernel is at most one, so the error passes through the episode and is carried, not
grown: the envelope moves to le^{-aΔ}+(f/a)(1-e^{-aΔ}) and the error stays b. -/
theorem learningRun_relation_episode (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {t0 t1 a f l b : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) (ha : 0 < a)
    (hf : 0 ≤ f) (hl : 0 ≤ l) (hb : 0 ≤ b) (hloss : ∀ s ∈ Icc t0 t1, 0 ≤ C.refLoss z i j s) :
    ((∀ s ∈ Icc t0 t1, C.refLoss z i j s ≤ a) → (∀ s ∈ Icc t0 t1, f ≤ C.refForcing z i j s) →
      l - b ≤ C.refCoordinate z (.inl (i, j)) t0 →
      l * Real.exp (-a * (t1 - t0)) + f / a * (1 - Real.exp (-a * (t1 - t0))) - b ≤
        C.refCoordinate z (.inl (i, j)) t1) ∧
    ((∀ s ∈ Icc t0 t1, a ≤ C.refLoss z i j s) → (∀ s ∈ Icc t0 t1, C.refForcing z i j s ≤ f) →
      C.refCoordinate z (.inl (i, j)) t0 ≤ l + b →
      C.refCoordinate z (.inl (i, j)) t1 ≤
        l * Real.exp (-a * (t1 - t0)) + f / a * (1 - Real.exp (-a * (t1 - t0))) + b) := by
  obtain ⟨hA, hF⟩ := learningRun_loss_forcing_integrable C z i j h0 h01 h1
  have hA' : IntervalIntegrable (fun u ↦ C.refLoss z i j (u + t0)) volume 0 (t1 - t0) := by
    simpa using hA.comp_add_right t0
  have hF' : IntervalIntegrable (fun u ↦ C.refForcing z i j (u + t0)) volume 0 (t1 - t0) := by
    simpa using hF.comp_add_right t0
  have hmem (s : ℝ) (hs : s ∈ Icc 0 (t1 - t0)) : s + t0 ∈ Icc t0 t1 :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hrep := learningRun_relation_variation C z i j h0 h01 h1
  have hV : 0 ≤ ∫ u in (0:ℝ)..(t1 - t0), C.refLoss z i j (u + t0) :=
    intervalIntegral.integral_nonneg (sub_nonneg.mpr h01) (fun u hu ↦ hloss _ (hmem u hu))
  have hk := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hV)
  have hkb := mul_le_of_le_one_left hb hk
  have hea := (Real.exp_pos (-a * (t1 - t0))).le
  constructor
  · intro hμ hFf hst
    have hv := (variation_bounds (w0 := C.refCoordinate z (.inl (i, j)) t0 + b) (f := f)
      (sub_nonneg.mpr h01) ha _ _ hA' hF').1 (fun s hs ↦ hμ _ (hmem s hs))
      (fun s hs ↦ hFf _ (hmem s hs)) hf (by linarith)
    beta_reduce at hv
    have hlw := mul_le_mul_of_nonneg_right (show l ≤ C.refCoordinate z (.inl (i, j)) t0 + b by
      linarith) hea
    rw [hrep]
    linarith
  · intro hμ hFf hst
    have hv := (variation_bounds (w0 := C.refCoordinate z (.inl (i, j)) t0 - b) (f := f)
      (sub_nonneg.mpr h01) ha _ _ hA' hF').2 (fun s hs ↦ hμ _ (hmem s hs))
      (fun s hs ↦ hFf _ (hmem s hs)) hf
    beta_reduce at hv
    have hmx := mul_le_mul_of_nonneg_right (max_le (show C.refCoordinate z (.inl (i, j)) t0 - b ≤ l
      by linarith) hl) hea
    rw [hrep]
    linarith

/-- 04.23 (F2): c episodes of (E) on the reference of draw z, c≥0. Episode m<c runs over
[e(m+1)-h, e(m+1)]⊆[0,H], h≥0, with loss rate in [0,a] and forcing at least f≥0; between the
checkpoint e m and the start of episode m the relation falls by at most g m≥0. From
W(e 0)≥w₀≥0 the relation at e c is at least w₀e^{-ach}+(f/a)(1-e^{-ach}) less the gaps:
each gap is carried through the later kernels, at most one, and added; no gap is a reset. At
c=0 the bound is the start. -/
theorem learningRun_episodes_lower (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {h a f w0 : ℝ} (e g : ℕ → ℝ) (c : ℕ) (hh : 0 ≤ h) (ha : 0 < a) (hf : 0 ≤ f)
    (hw0 : 0 ≤ w0) (hs : ∀ m < c, 0 ≤ e (m + 1) - h ∧ e (m + 1) ≤ C.horizon)
    (hg : ∀ m, 0 ≤ g m)
    (episode : ∀ m < c, ∀ t ∈ Icc (e (m + 1) - h) (e (m + 1)),
      0 ≤ C.refLoss z i j t ∧ C.refLoss z i j t ≤ a ∧ f ≤ C.refForcing z i j t)
    (start : w0 ≤ C.refCoordinate z (.inl (i, j)) (e 0))
    (gap : ∀ m < c, C.refCoordinate z (.inl (i, j)) (e m) - g m ≤
      C.refCoordinate z (.inl (i, j)) (e (m + 1) - h)) :
    w0 * Real.exp (-a * (c * h)) + f / a * (1 - Real.exp (-a * (c * h))) -
      ∑ k ∈ Finset.range c, g k ≤ C.refCoordinate z (.inl (i, j)) (e c) := by
  have env (x : ℝ) (hx : 0 ≤ x) : 0 ≤ w0 * Real.exp (-a * (x * h)) +
      f / a * (1 - Real.exp (-a * (x * h))) := by
    have : Real.exp (-a * (x * h)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hx hh])
    have := div_nonneg hf ha.le
    have := (Real.exp_pos (-a * (x * h))).le
    nlinarith
  have next (x : ℝ) : (w0 * Real.exp (-a * (x * h)) + f / a * (1 - Real.exp (-a * (x * h)))) *
      Real.exp (-a * h) + f / a * (1 - Real.exp (-a * h)) =
      w0 * Real.exp (-a * ((x + 1) * h)) + f / a * (1 - Real.exp (-a * ((x + 1) * h))) := by
    rw [show -a * ((x + 1) * h) = -a * (x * h) + -a * h by ring, Real.exp_add]
    ring
  suffices H : ∀ m ≤ c, w0 * Real.exp (-a * (m * h)) + f / a * (1 - Real.exp (-a * (m * h))) -
      ∑ k ∈ Finset.range m, g k ≤ C.refCoordinate z (.inl (i, j)) (e m) from H c le_rfl
  intro m
  induction m with
  | zero => intro _; simpa using start
  | succ m ih =>
    intro hm
    have hmc : m < c := hm
    obtain ⟨h0, hH⟩ := hs m hmc
    have hst : w0 * Real.exp (-a * (m * h)) + f / a * (1 - Real.exp (-a * (m * h))) -
        ∑ k ∈ Finset.range (m + 1), g k ≤ C.refCoordinate z (.inl (i, j)) (e (m + 1) - h) := by
      rw [Finset.sum_range_succ]
      linarith [ih hmc.le, gap m hmc]
    have hep := (learningRun_relation_episode C z i j h0 (by linarith) hH ha hf
      (env m (Nat.cast_nonneg m)) (Finset.sum_nonneg fun k _ ↦ hg k)
      (fun t ht ↦ (episode m hmc t ht).1)).1 (fun t ht ↦ (episode m hmc t ht).2.1)
      (fun t ht ↦ (episode m hmc t ht).2.2) hst
    rw [show e (m + 1) - (e (m + 1) - h) = h by ring, next] at hep
    push_cast
    exact hep

/-- 04.23 (F2): the upper twin of the episode envelope: with loss rate at least a>0 and forcing
at most f≥0 in each episode, rises of at most g m≥0 between checkpoint and episode and
W(e 0)≤w₀, the relation at e c is at most max{w₀,0}e^{-ach}+(f/a)(1-e^{-ach}) plus the
gaps. At c=0 the bound is the start. -/
theorem learningRun_episodes_upper (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    {h a f w0 : ℝ} (e g : ℕ → ℝ) (c : ℕ) (hh : 0 ≤ h) (ha : 0 < a) (hf : 0 ≤ f)
    (hs : ∀ m < c, 0 ≤ e (m + 1) - h ∧ e (m + 1) ≤ C.horizon) (hg : ∀ m, 0 ≤ g m)
    (episode : ∀ m < c, ∀ t ∈ Icc (e (m + 1) - h) (e (m + 1)),
      0 ≤ C.refLoss z i j t ∧ a ≤ C.refLoss z i j t ∧ C.refForcing z i j t ≤ f)
    (start : C.refCoordinate z (.inl (i, j)) (e 0) ≤ w0)
    (gap : ∀ m < c, C.refCoordinate z (.inl (i, j)) (e (m + 1) - h) ≤
      C.refCoordinate z (.inl (i, j)) (e m) + g m) :
    C.refCoordinate z (.inl (i, j)) (e c) ≤
      max w0 0 * Real.exp (-a * (c * h)) + f / a * (1 - Real.exp (-a * (c * h))) +
        ∑ k ∈ Finset.range c, g k := by
  have env (x : ℝ) (hx : 0 ≤ x) : 0 ≤ max w0 0 * Real.exp (-a * (x * h)) +
      f / a * (1 - Real.exp (-a * (x * h))) := by
    have : Real.exp (-a * (x * h)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hx hh])
    have := div_nonneg hf ha.le
    have := (Real.exp_pos (-a * (x * h))).le
    have := le_max_right w0 0
    nlinarith
  have next (x : ℝ) : (max w0 0 * Real.exp (-a * (x * h)) +
      f / a * (1 - Real.exp (-a * (x * h)))) * Real.exp (-a * h) +
      f / a * (1 - Real.exp (-a * h)) =
      max w0 0 * Real.exp (-a * ((x + 1) * h)) + f / a * (1 - Real.exp (-a * ((x + 1) * h))) := by
    rw [show -a * ((x + 1) * h) = -a * (x * h) + -a * h by ring, Real.exp_add]
    ring
  suffices H : ∀ m ≤ c, C.refCoordinate z (.inl (i, j)) (e m) ≤
      max w0 0 * Real.exp (-a * (m * h)) + f / a * (1 - Real.exp (-a * (m * h))) +
        ∑ k ∈ Finset.range m, g k from H c le_rfl
  intro m
  induction m with
  | zero => intro _; simpa using start.trans (le_max_left w0 0)
  | succ m ih =>
    intro hm
    have hmc : m < c := hm
    obtain ⟨h0, hH⟩ := hs m hmc
    have hst : C.refCoordinate z (.inl (i, j)) (e (m + 1) - h) ≤
        max w0 0 * Real.exp (-a * (m * h)) + f / a * (1 - Real.exp (-a * (m * h))) +
          ∑ k ∈ Finset.range (m + 1), g k := by
      rw [Finset.sum_range_succ]
      linarith [ih hmc.le, gap m hmc]
    have hep := (learningRun_relation_episode C z i j h0 (by linarith) hH ha hf
      (env m (Nat.cast_nonneg m)) (Finset.sum_nonneg fun k _ ↦ hg k)
      (fun t ht ↦ (episode m hmc t ht).1)).2 (fun t ht ↦ (episode m hmc t ht).2.1)
      (fun t ht ↦ (episode m hmc t ht).2.2) hst
    rw [show e (m + 1) - (e (m + 1) - h) = h by ring, next] at hep
    push_cast
    exact hep

/-- 04.32 (C8): an act window with a lower time bound: a target window from phase p to U
whose winner, while its activity is under its upper held curve from its upper start, keeps its
read below the action bar minus the score error before L (late_read). -/
structure LearningDelayedWindow (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    (p L U : ℝ) extends LearningTargetWindow C z i p U where
  lower_ge : p ≤ L
  lower_le : L ≤ U
  lateTarget : ℝ
  lateStart : ℝ
  late_start : C.refAct z i p ≤ lateStart
  late_target : ∀ s ∈ Ioc p L, (C.reference z).target i s ≤ lateTarget
  late_read : ∀ t ∈ Ico p L, C.refAct z i t ≤
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν lateTarget lateStart (t - p) →
    C.score z i t < C.data.reads.actionBar - C.error

/-- 04.32 (C8): the score window of a delayed window: before L every output, the winner by
its upper held curve and every rival by its own, is below the bar minus the error. -/
def LearningDelayedWindow.margins {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {i : Fin N}
    {p L U : ℝ} (W : LearningDelayedWindow C z i p L U) : LearningWindowMargins C z i L U where
  phase := p
  phase_nonneg := W.phase_nonneg
  phase_lower := W.lower_ge
  lower_nonneg := W.phase_nonneg.trans W.lower_ge
  ordered := W.lower_le
  within := W.within
  output := W.output
  winner := W.toLearningTargetWindow.margins.winner
  before := by
    intro j hj t ht
    by_cases hji : j = i
    · subst hji
      exact W.late_read t ht (learningRun_refAct_upper C z j W.phase_nonneg ht.1
        (ht.2.le.trans (W.lower_le.trans W.within)) W.late_start
        (fun s hs ↦ W.late_target s ⟨hs.1, hs.2.trans ht.2.le⟩))
    · exact W.toLearningTargetWindow.margins.rivals j hji hj t ⟨ht.1, ht.2.le.trans W.lower_le⟩
  rivals := by
    intro j hj hout t ht
    exact W.toLearningTargetWindow.margins.rivals j hj hout t ht

/-- 04.29, 04.32 (C5)–(C6): a content is unqualified for attention on the reference at t by
more than the computed errors: its activity is below the awareness bar minus the state error,
or its attention score below the attention bar minus the score error. -/
def LearningRun.refUnqualified (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (z : Ω) (j : Fin N) (t : ℝ) : Prop :=
  C.refAct z j t < C.data.reads.awarenessBar - C.control.error ∨
    C.refAttention z j t < C.data.reads.attentionBar - C.control.scoreError _ hY

/-- 04.29, 04.32 (C5): reference focus margins on a window: from the phase until L every
content is unqualified by more than the errors; i qualifies with both margins at U; every other
content stays unqualified through U. -/
structure LearningFocusWindowMargins (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (z : Ω) (i : Fin N) (L U : ℝ) where
  phase : ℝ
  phase_nonneg : 0 ≤ phase
  phase_lower : phase ≤ L
  ordered : L ≤ U
  within : U ≤ C.horizon
  winner : C.data.reads.awarenessBar + C.control.error ≤ C.refAct z i U ∧
    C.data.reads.attentionBar + C.control.scoreError _ hY ≤ C.refAttention z i U
  before : ∀ j, ∀ t ∈ Ico phase L, C.refUnqualified hY z j t
  rivals : ∀ j, j ≠ i → ∀ t ∈ Icc phase U, C.refUnqualified hY z j t

/-- 04.29, 04.32 (C5): on the corridor event, focus margins and a focus release inside
[phase,U] select i in that slot at a time in [L,U]. -/
theorem learningRun_focus_window_at (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) {z : Ω} (hz : z ∈ C.good) (k : ℕ)
    (i : Fin N) {L U : ℝ} (m : LearningFocusWindowMargins C hY z i L U)
    (hrelease : m.phase ≤ (C.focus z).release k ∧ (C.focus z).release k ≤ U) :
    ∃ t, ((C.focus z).search k).event = some (t, i) ∧ t ∈ Icc L U := by
  have qualify (j : Fin N) (t : ℝ) :
      0 ≤ C.data.reads.guards true ((C.data.toPhysicalNoiseData.globalData z).realPath t) j ↔
      C.data.reads.awarenessBar ≤ C.coordinate z (.inr (.inl j)) t ∧ C.data.reads.attentionBar ≤
        learningScoreActual C.data.toPhysicalNoiseData C.data.reads.attention z j t := by
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, ite_true, le_min_iff,
      sub_nonneg]
    rfl
  have hU0 : 0 ≤ U := m.phase_nonneg.trans (m.phase_lower.trans m.ordered)
  have hUm : U ∈ Icc 0 (C.horizon : ℝ) := ⟨hU0, m.within⟩
  have hgU : 0 ≤ C.data.reads.guards true
      ((C.data.toPhysicalNoiseData.globalData z).realPath U) i := by
    rw [qualify]
    have dx := abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) U hUm)
    have dy := abs_le.mp (learning_score_distance C.control _ hY z hz i U hUm)
    have hw := m.winner
    unfold LearningRun.refAct LearningRun.refAttention at hw
    constructor <;> linarith [dx.1, dy.1]
  obtain ⟨t, j, he, htU⟩ := native_qualified_by ((C.focus z).search k) ⟨hrelease.2, m.within⟩ i
    hgU
  have hat := ((C.focus z).search k).attained t j he
  have hpt : m.phase ≤ t := hrelease.1.trans hat.1
  have ht0 : 0 ≤ t := m.phase_nonneg.trans hpt
  have htm : t ∈ Icc 0 (C.horizon : ℝ) := ⟨ht0, htU.trans m.within⟩
  have hq := (qualify j t).mp hat.2.2
  have dx := abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl j)) t htm)
  have dy := abs_le.mp (learning_score_distance C.control _ hY z hz j t htm)
  have hnot : ¬C.refUnqualified hY z j t := by
    unfold LearningRun.refUnqualified LearningRun.refAct LearningRun.refAttention
    push Not
    constructor <;> linarith [dx.2, dy.2, hq.1, hq.2]
  have hj : j = i := by
    by_contra hn
    exact hnot (m.rivals j hn t ⟨hpt, htU⟩)
  have hLt : L ≤ t := by
    by_contra hn
    exact hnot (m.before j t ⟨hpt, lt_of_not_ge hn⟩)
  exact ⟨t, hj ▸ he, hLt, htU⟩

/-- 04.32 (C5): a first-focus window at target level for any reads, from phase p: the winner's
target is at least its lower target from its lower start so that its held curve reaches `need`
by U, where both its reads clear their bars plus the errors; before L, while its activity is
under its upper held curve, it is unqualified; every other content, while under its own upper
held curve, is unqualified through U. -/
structure FocusTargetWindow (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (z : Ω) (i : Fin N) (p L U : ℝ) where
  phase_nonneg : 0 ≤ p
  lower_ge : p ≤ L
  lower_le : L ≤ U
  within : U ≤ C.horizon
  need : ℝ
  read : need ≤ C.refAct z i U → C.data.reads.awarenessBar + C.control.error ≤ C.refAct z i U ∧
    C.data.reads.attentionBar + C.control.scoreError _ hY ≤ C.refAttention z i U
  winnerTarget : ℝ
  winnerStart : ℝ
  winner_start : winnerStart ≤ C.refAct z i p
  winner_target : ∀ s ∈ Ioc p U, winnerTarget ≤ (C.reference z).target i s
  winner_reach : need ≤
    referenceActivity C.data.toPhysicalNoiseData.data.activity.ν winnerTarget winnerStart (U - p)
  lateTarget : ℝ
  lateStart : ℝ
  late_start : C.refAct z i p ≤ lateStart
  late_target : ∀ s ∈ Ioc p L, (C.reference z).target i s ≤ lateTarget
  late_read : ∀ t ∈ Ico p L, C.refAct z i t ≤
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν lateTarget lateStart (t - p) →
    C.refUnqualified hY z i t
  rivalTarget : Fin N → ℝ
  rivalStart : Fin N → ℝ
  rival_start : ∀ j, j ≠ i → C.refAct z j p ≤ rivalStart j
  rival_target : ∀ j, j ≠ i → ∀ s ∈ Ioc p U, (C.reference z).target j s ≤ rivalTarget j
  rival_read : ∀ j, j ≠ i → ∀ t ∈ Icc p U, C.refAct z j t ≤
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν (rivalTarget j) (rivalStart j)
        (t - p) →
    C.refUnqualified hY z j t

/-- 04.32 (C5): the focus margins of a first-focus target window. -/
def FocusTargetWindow.margins {C : LearningRun Ω N n T Λ J 𝒩}
    {hY : LocallyLipschitz C.data.reads.attention} {z : Ω} {i : Fin N} {p L U : ℝ}
    (W : FocusTargetWindow C hY z i p L U) : LearningFocusWindowMargins C hY z i L U where
  phase := p
  phase_nonneg := W.phase_nonneg
  phase_lower := W.lower_ge
  ordered := W.lower_le
  within := W.within
  winner := W.read (W.winner_reach.trans (learningRun_refAct_lower C z i W.phase_nonneg
    (W.lower_ge.trans W.lower_le) W.within W.winner_start W.winner_target))
  before := by
    intro j t ht
    have htU : t ≤ C.horizon := ht.2.le.trans (W.lower_le.trans W.within)
    by_cases hji : j = i
    · subst hji
      exact W.late_read t ht (learningRun_refAct_upper C z j W.phase_nonneg ht.1 htU W.late_start
        (fun s hs ↦ W.late_target s ⟨hs.1, hs.2.trans ht.2.le⟩))
    · exact W.rival_read j hji t ⟨ht.1, ht.2.le.trans W.lower_le⟩
        (learningRun_refAct_upper C z j W.phase_nonneg ht.1 htU (W.rival_start j hji)
          (fun s hs ↦ W.rival_target j hji s ⟨hs.1, hs.2.trans (ht.2.le.trans W.lower_le)⟩))
  rivals := by
    intro j hji t ht
    exact W.rival_read j hji t ht (learningRun_refAct_upper C z j W.phase_nonneg ht.1
      (ht.2.trans W.within) (W.rival_start j hji)
      (fun s hs ↦ W.rival_target j hji s ⟨hs.1, hs.2.trans ht.2⟩))

end
end MindFormal
