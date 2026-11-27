import MindFormal.Chapters.Ch13.A737AllaisWitness.World
import MindFormal.Run.A630TwoRaces.Prefix

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Both writers of the prepared mind on the box centered at its entering
state (activities and traces in `[0, 1]`, links and values within one of
their prepared values): every relation and value drift is at most `ε` times a
fixed constant, for every received input up to six and every focus mode. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set MeasureTheory GroupsWorld A617Choice
open scoped NNReal

variable {c : Cal}

/-- The total prepared link mass. -/
def Wtot (c : Cal) : ℝ := ∑ i, ∑ l, |Wbar c i l|

theorem Wtot_row (i j : Fin 16) : |Wbar c i j| ≤ Wtot c ∧ ∑ l, |Wbar c i l| ≤ Wtot c := by
  have hrow : ∑ l, |Wbar c i l| ≤ Wtot c :=
    Finset.single_le_sum (f := fun i ↦ ∑ l, |Wbar c i l|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact ⟨(Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans hrow, hrow⟩

def KW (c : Cal) : ℝ := 25 + 2 * Wtot c
def Kv (c : Cal) : ℝ := 2 * (6 + 32 * (|c.Gs| + |c.Gh| + 1))

theorem saturation_le (r : ℝ) (hr : 0 ≤ r) : 0 ≤ Saturation.ratio r ∧ Saturation.ratio r ≤ 1 :=
  ⟨(Saturation.ratio_bounds hr).1, (Saturation.ratio_bounds hr).2.le⟩

theorem presence_unit (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) (r : Unit → ℝ)
    (hr : 0 ≤ r) : 0 ≤ (mindOf F he hs).drift.presence r ∧
      (mindOf F he hs).drift.presence r ≤ 1 := by
  change 0 ≤ DescriptionFamily.presence false r ∧ DescriptionFamily.presence false r ≤ 1
  simpa [DescriptionFamily.presence] using saturation_le (r ()) (hr ())

theorem presence_rate_unit (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) (r : Unit → ℝ)
    (hr : 0 ≤ r) : |(mindOf F he hs).drift.presenceDerivative r ()| ≤ 1 := by
  have hd := DescriptionFamily.presence_deriv false r hr
  have hf := hd.hasFDerivWithinAt.fderivWithin (orthant_uniqueDiffOn Unit r hr)
  change |canonicalPresenceGradient (DescriptionFamily.presence false) r ()| ≤ 1
  unfold canonicalPresenceGradient
  rw [hf]
  have h0 : 0 ≤ r () := hr ()
  have h1 : 1 ≤ (1 + r ()) ^ 2 := by nlinarith
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hps : ∀ v : Unit → ℝ, (∀ x, v x = 1) → |((1 / (1 + r ()) ^ 2) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()) v| ≤ 1 := by
    intro v hv
    rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, hv, smul_eq_mul, mul_one,
      abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr h1
  exact hps _ fun x ↦ by cases x; unfold Pi.single Function.update; simp

theorem vbank_le (i : Fin 16) (b : Fin 2) : |vbank c i b| ≤ |c.Gs| + |c.Gh| := by
  have := abs_nonneg c.Gs; have := abs_nonneg c.Gh
  unfold vbank; split_ifs <;> simp <;> linarith

/-- The relation writer from primitive bounds on its factors. -/
theorem relation_generic (d : MindDriftData (Fin 16) 2 Unit Unit) (u q : Fin 16 → ℝ)
    (s : MindState (Fin 16) 2 Unit Unit) (i j : Fin 16) {ε M : ℝ} (hM : 0 ≤ M)
    (hβ : d.β = 1 / 2) (hc : 0 ≤ d.presence (mindTrace s j) ∧ d.presence (mindTrace s j) ≤ 1)
    (hD : |d.drive (u i) (q i) (mindValue s i)| ≤ 7)
    (hg : 0 ≤ d.gain (fun a b ↦ |assembledResidual d u s a b|) ∧
      d.gain (fun a b ↦ |assembledResidual d u s a b|) ≤ 2 * ε)
    (hsum : |∑ l, mindRelation s i l * mindActivity s l| ≤ M + 16)
    (hWij : |mindRelation s i j| ≤ M + 1) (hx : 0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1) :
    |assembledDrift d u q s (.inl (i, j))| ≤ ε * (25 + 2 * M) := by
  simp only [assembledDrift, Sum.elim_inl, hβ]
  have hp : |d.presence (mindTrace s j)| ≤ 1 := by rw [abs_of_nonneg hc.1]; exact hc.2
  have hxi : |mindActivity s i| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have e1 : |d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l|
      ≤ 7 + (M + 16) := (abs_sub _ _).trans (add_le_add hD hsum)
  have e2 : |d.presence (mindTrace s j) - mindRelation s i j| ≤ 1 + (M + 1) :=
    (abs_sub _ _).trans (add_le_add hp hWij)
  have hbr : |(1 - 1 / 2) * d.presence (mindTrace s j) *
      (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l) +
      1 / 2 * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)| ≤
      (25 + 2 * M) / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have a1 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    have a2 : |(1 : ℝ) / 2| = 1 / 2 := by norm_num
    rw [a1, a2]
    have b1 := mul_le_mul hp e1 (abs_nonneg _) zero_le_one
    have b2 := mul_le_mul hxi e2 (abs_nonneg _) zero_le_one
    nlinarith [abs_nonneg (d.presence (mindTrace s j)), abs_nonneg (mindActivity s i)]
  rw [abs_mul, abs_of_nonneg hg.1]
  calc _ ≤ (25 + 2 * M) / 2 * (2 * ε) := mul_le_mul hbr hg.2 hg.1 (by linarith)
    _ = ε * (25 + 2 * M) := by ring

/-- The relation writer on the box. -/
theorem relation_writer (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (he1 : ε ≤ 1 / 2) (hs : 0 < ς)
    (s : MindState (Fin 16) 2 Unit Unit)
    (hbox : InCorridorBox (startState c) 1 1 1 1 s) (u q : Fin 16 → ℝ) (hu0 : 0 ≤ u)
    (hu : ∀ i, u i ≤ 6) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i j : Fin 16) :
    |assembledDrift (mindOf F he hs).drift u q s (.inl (i, j))| ≤ ε * KW c := by
  obtain ⟨hx, hr, hW, -⟩ := hbox
  have hui : 0 ≤ u i := hu0 i
  have hD := DescriptionFamily.drive_bounds he.le hui (hq i) (mindValue s i)
  obtain ⟨hWij, hrow⟩ := Wtot_row (c := c) i j
  have hWs : ∀ l, |mindRelation s i l| ≤ |Wbar c i l| + 1 := fun l ↦ by
    have h := hW i l
    change |mindRelation s i l - Wbar c i l| ≤ 1 at h
    have := abs_sub_abs_le_abs_sub (mindRelation s i l) (Wbar c i l); linarith
  have hsum : |∑ l, mindRelation s i l * mindActivity s l| ≤ Wtot c + 16 := by
    calc |∑ l, mindRelation s i l * mindActivity s l|
        ≤ ∑ l, |mindRelation s i l * mindActivity s l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, (|Wbar c i l| + 1) := Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, abs_of_nonneg (hx l).1]
          nlinarith [abs_nonneg (mindRelation s i l), (hx l).1, (hx l).2, hWs l]
      _ = ∑ l, |Wbar c i l| + 16 := by simp [Finset.sum_add_distrib]
      _ ≤ Wtot c + 16 := by linarith
  have hg := PageFamily.gain_bounds he
    (fun a b ↦ |assembledResidual (mindOf F he hs).drift u s a b|) (fun _ _ ↦ abs_nonneg _)
  exact relation_generic _ u q s i j (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) rfl
    (presence_unit F he hs _ fun l ↦ (hr j l).1)
    (by change |DescriptionFamily.drive ε (u i) (q i) (mindValue s i)| ≤ 7
        rw [abs_of_nonneg (by linarith [hD.1])]; linarith [hu i])
    ⟨(he.le.trans hg.1), hg.2.le⟩ hsum (by linarith [hWs j]) (hx i)

/-- The value writer on the box. -/
theorem value_writer (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς)
    (s : MindState (Fin 16) 2 Unit Unit)
    (hbox : InCorridorBox (startState c) 1 1 1 1 s) (u q : Fin 16 → ℝ) (hu0 : 0 ≤ u)
    (hu : ∀ i, u i ≤ 6) (i : Fin 16) (b : Fin 2) (t : Unit) :
    |assembledDrift (mindOf F he hs).drift u q s (.inr (.inr (.inl (i, b, t))))| ≤ ε * Kv c := by
  obtain ⟨hx, hr, -, hv⟩ := hbox
  have hvj : ∀ j, |mindValue s j b t| ≤ |c.Gs| + |c.Gh| + 1 := fun j ↦ by
    have h := hv j b t
    change |mindValue s j b t - vbank c j b| ≤ 1 at h
    have := abs_sub_abs_le_abs_sub (mindValue s j b t) (vbank c j b)
    linarith [vbank_le (c := c) j b]
  have hrew : |(mindOf F he hs).drift.reward u b| ≤ 6 := by
    change |u ⟨b.val, lt_of_lt_of_le b.isLt (by norm_num)⟩| ≤ 6
    have h0 : 0 ≤ u ⟨b.val, lt_of_lt_of_le b.isLt (by norm_num)⟩ := hu0 _
    rw [abs_of_nonneg h0]; exact hu _
  have hrate : ∀ j, |assembledPresenceRate (mindOf F he hs).drift s j| ≤ 1 := fun j ↦ by
    unfold assembledPresenceRate
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hp := presence_rate_unit F he hs (mindTrace s j) fun l ↦ (hr j l).1
    change |(mindOf F he hs).drift.presenceDerivative (mindTrace s j) () * 1 *
      (mindActivity s j - mindTrace s j ())| ≤ 1
    rw [abs_mul, abs_mul, abs_one, mul_one]
    have hd : |mindActivity s j - mindTrace s j ()| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hx j).1, (hx j).2, (hr j ()).1, (hr j ()).2]
    calc _ ≤ 1 * 1 := mul_le_mul hp hd (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  have hres : |assembledResidual (mindOf F he hs).drift u s t b| ≤
      6 + 32 * (|c.Gs| + |c.Gh| + 1) := by
    unfold assembledResidual
    refine (abs_add_le _ _).trans (add_le_add hrew ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |(assembledPresenceRate (mindOf F he hs).drift s j -
          (mindOf F he hs).drift.presence (mindTrace s j) / (mindOf F he hs).drift.τ t) *
            mindValue s j b t|
        ≤ ∑ _j : Fin 16, 2 * (|c.Gs| + |c.Gh| + 1) := Finset.sum_le_sum fun j _ ↦ by
          have hc := presence_unit F he hs (mindTrace s j) fun l ↦ (hr j l).1
          have hτ : (mindOf F he hs).drift.τ t = 1 := rfl
          rw [hτ, div_one, abs_mul]
          have hcj : |(mindOf F he hs).drift.presence (mindTrace s j)| ≤ 1 := by
            rw [abs_of_nonneg hc.1]; exact hc.2
          have h2 : |assembledPresenceRate (mindOf F he hs).drift s j -
              (mindOf F he hs).drift.presence (mindTrace s j)| ≤ 2 :=
            (abs_sub _ _).trans ((add_le_add (hrate j) hcj).trans (by norm_num))
          exact mul_le_mul h2 (hvj j) (abs_nonneg _) (by norm_num)
      _ = 32 * (|c.Gs| + |c.Gh| + 1) := by simp; ring
  have hc := presence_unit F he hs (mindTrace s i) fun l ↦ (hr i l).1
  change |(mindOf F he hs).drift.presence (mindTrace s i) * (ε * (if b = 0 then 1 else 2)) *
    assembledResidual (mindOf F he hs).drift u s t b| ≤ _
  have hη : |ε * (if b = 0 then (1 : ℝ) else 2)| ≤ 2 * ε := by
    split_ifs <;> rw [abs_of_pos (by positivity)] <;> linarith
  rw [abs_mul, abs_mul]
  have hp : |(mindOf F he hs).drift.presence (mindTrace s i)| ≤ 1 := by
    rw [abs_of_nonneg hc.1]; exact hc.2
  calc _ ≤ 1 * (2 * ε) * (6 + 32 * (|c.Gs| + |c.Gh| + 1)) :=
        mul_le_mul (mul_le_mul hp hη (abs_nonneg _) zero_le_one) hres (abs_nonneg _)
          (by positivity)
    _ = ε * Kv c := by unfold Kv; ring

end
end MindFormal.A737AllaisWitness
