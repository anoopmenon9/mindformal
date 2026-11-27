import MindFormal.Equations.TargetLipschitz
import MindFormal.Equations.AssembledDrift

set_option linter.style.header false

/-! 10.16's declared homogeneous subclass at its free constants, and the printed
box constant L_K of (C6) proved to bound the complete drift on the box. The
subclass fixes only the forms: ψ(z)=[z]₊, no residue, D(u,q,v)=u+q/8, c(r)=r at
one trace rate, constant gain m and identity response; σ, g, β, ν, λ, m, the value
rates and horizons and the number of value axes stay free. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set
open scoped BigOperators

variable {N n : ℕ} {T : Type*} [Fintype T]

/-- The declared homogeneous subclass, as conditions on the drift data. -/
structure HomSubclass (d : MindDriftData (Fin N) n T Unit) (m : ℝ) : Prop where
  transform : ∀ z, d.transform.ψ z = max z 0
  residue : ∀ r, d.residue r = 0
  drive : ∀ u q v, d.drive u q v = u + q / 8
  presence : ∀ r, d.presence r = r ()
  presenceDerivative : ∀ r : Unit → ℝ, 0 ≤ r () → d.presenceDerivative r () = 1
  gain : ∀ z, d.gain z = m
  response : ∀ z b, d.response z b = z b

/-- The box of (C6): activities and traces in [0,X], links in [-K,K], values in
[-V,V]. -/
def HomBox (X K V : ℝ) (s : MindState (Fin N) n T Unit) : Prop :=
  (∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ X) ∧
  (∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ X) ∧
  (∀ i j, |mindRelation s i j| ≤ K) ∧
  ∀ i b a, |mindValue s i b a| ≤ V

/-- The printed L_x, L_r, L_W, L_v and their maximum L_K. -/
def homLx (d : MindDriftData (Fin N) n T Unit) (X K : ℝ) : ℝ :=
  d.activity.ν * (1 + ((N : ℝ) + 1) * N * (X + K) / d.activity.σ)
def homLr (d : MindDriftData (Fin N) n T Unit) : ℝ := 2 * d.rate ()
def homLW (d : MindDriftData (Fin N) n T Unit) (m U X K : ℝ) : ℝ :=
  m * ((1 - d.β) * (U + 2 * N * K * X + N * X ^ 2) + d.β * (3 * X + K))
def homLv (d : MindDriftData (Fin N) n T Unit) (R ηmax τmin X V : ℝ) : ℝ :=
  ηmax * (R + N * X * (2 * d.rate () + 1 / τmin) * V +
    X * N * (2 * d.rate () + 1 / τmin) * (V + X))
def homLK (d : MindDriftData (Fin N) n T Unit) (m U R ηmax τmin X K V : ℝ) : ℝ :=
  max (max (homLx d X K) (homLr d)) (max (homLW d m U X K) (homLv d R ηmax τmin X V))

theorem hom_coordinate (s t : MindState (Fin N) n T Unit)
    (c : CoordinateIndex (Fin N) n T Unit) : |s c - t c| ≤ ‖s - t‖ :=
  norm_le_pi_norm (s - t) c

theorem hom_product (a b c e : ℝ) : |a * b - c * e| ≤ |a - c| * |b| + |c| * |b - e| := by
  calc
    _ = |(a - c) * b + c * (b - e)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - e)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul]

omit [Fintype T] in
theorem hom_prediction_bound {X K V : ℝ} (hK : 0 ≤ K)
    {s : MindState (Fin N) n T Unit} (hs : HomBox X K V s) (i : Fin N) :
    |∑ j, mindRelation s i j * mindActivity s j| ≤ N * K * X := by
  calc
    _ ≤ ∑ j, |mindRelation s i j * mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, K * X := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (hs.1 j).1]
      exact mul_le_mul (hs.2.2.1 i j) (hs.1 j).2 (hs.1 j).1 hK
    _ = _ := by simp; ring

theorem hom_prediction_difference {X K V : ℝ} (hK : 0 ≤ K)
    {s t : MindState (Fin N) n T Unit} (hs : HomBox X K V s) (ht : HomBox X K V t)
    (i : Fin N) :
    |(∑ j, mindRelation s i j * mindActivity s j) -
      ∑ j, mindRelation t i j * mindActivity t j| ≤ N * (X + K) * ‖s - t‖ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |mindRelation s i j * mindActivity s j -
        mindRelation t i j * mindActivity t j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, (X + K) * ‖s - t‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply (hom_product _ _ _ _).trans
      rw [abs_of_nonneg (hs.1 j).1]
      have hw := hom_coordinate s t (.inl (i, j))
      have hx := hom_coordinate s t (.inr (.inl j))
      change |mindRelation s i j - mindRelation t i j| ≤ ‖s - t‖ at hw
      change |mindActivity s j - mindActivity t j| ≤ ‖s - t‖ at hx
      calc
        _ ≤ ‖s - t‖ * X + K * ‖s - t‖ :=
          add_le_add (mul_le_mul hw (hs.1 j).2 (hs.1 j).1 (norm_nonneg _))
            (mul_le_mul (ht.2.2.1 i j) hx (abs_nonneg _) hK)
        _ = _ := by ring
    _ = _ := by simp; ring

variable {d : MindDriftData (Fin N) n T Unit} {m : ℝ}

omit [Fintype T] in
theorem hom_inputs (hd : HomSubclass d m) (u : Fin N → ℝ) (s : MindState (Fin N) n T Unit)
    (i : Fin N) :
    assembledInputs d u 0 s i = max (u i + ∑ j, mindRelation s i j * mindActivity s j) 0 := by
  simp only [assembledInputs, rawInput, hd.transform, hd.drive, hd.residue, Pi.zero_apply,
    zero_div, add_zero]

omit [Fintype T] in
theorem hom_relation (hd : HomSubclass d m) (u : Fin N → ℝ) (s : MindState (Fin N) n T Unit)
    (i j : Fin N) :
    assembledDrift d u 0 s (.inl (i, j)) =
      m * ((1 - d.β) * mindTrace s j () *
        (u i - ∑ l, mindRelation s i l * mindActivity s l) +
      d.β * mindActivity s i * (mindTrace s j () - mindRelation s i j)) := by
  simp only [assembledDrift, Sum.elim_inl, hd.gain, hd.presence, hd.drive, Pi.zero_apply,
    zero_div, add_zero]
  ring

omit [Fintype T] in
theorem hom_activity (u : Fin N → ℝ) (s : MindState (Fin N) n T Unit) (i : Fin N) :
    assembledDrift d u 0 s (.inr (.inl i)) =
      d.activity.ν * (normalizedTarget d.activity.σ d.activity.g (assembledInputs d u 0 s) i -
        mindActivity s i) := rfl

omit [Fintype T] in
theorem hom_trace (u : Fin N → ℝ) (s : MindState (Fin N) n T Unit) (i : Fin N) :
    assembledDrift d u 0 s (.inr (.inr (.inr (i, ())))) =
      d.rate () * (mindActivity s i - mindTrace s i ()) := rfl

omit [Fintype T] in
theorem hom_residual (hd : HomSubclass d m) (u : Fin N → ℝ) (s : MindState (Fin N) n T Unit)
    (hs : ∀ i, 0 ≤ mindTrace s i ()) (a : T) (b : Fin n) :
    assembledResidual d u s a b = d.reward u b + ∑ j, (d.rate () *
      (mindActivity s j - mindTrace s j ()) - mindTrace s j () / d.τ a) *
        mindValue s j b a := by
  simp only [assembledResidual, assembledPresenceRate, Fintype.sum_unique, hd.presence,
    hd.presenceDerivative _ (hs _), one_mul]

omit [Fintype T] in
theorem hom_value (hd : HomSubclass d m) (u : Fin N → ℝ) (s : MindState (Fin N) n T Unit)
    (hs : ∀ i, 0 ≤ mindTrace s i ()) (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift d u 0 s (.inr (.inr (.inl (i, b, a)))) =
      mindTrace s i () * d.η b * (d.reward u b + ∑ j, (d.rate () *
        (mindActivity s j - mindTrace s j ()) - mindTrace s j () / d.τ a) *
          mindValue s j b a) := by
  change d.presence _ * d.η b * d.response _ b = _
  rw [hd.presence, hd.response, hom_residual hd u s hs]

theorem hom_input_difference (hd : HomSubclass d m) (u : Fin N → ℝ) {X K V : ℝ} (hK : 0 ≤ K)
    {s t : MindState (Fin N) n T Unit} (hs : HomBox X K V s) (ht : HomBox X K V t)
    (i : Fin N) :
    |assembledInputs d u 0 s i - assembledInputs d u 0 t i| ≤ N * (X + K) * ‖s - t‖ := by
  rw [hom_inputs hd, hom_inputs hd]
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  simpa only [add_sub_add_left_eq_sub] using hom_prediction_difference hK hs ht i

theorem hom_activity_difference (hd : HomSubclass d m) (u : Fin N → ℝ) {X K V : ℝ}
    (hX : 0 ≤ X) (hK : 0 ≤ K) {s t : MindState (Fin N) n T Unit} (hs : HomBox X K V s)
    (ht : HomBox X K V t) (i : Fin N) :
    |assembledDrift d u 0 s (.inr (.inl i)) - assembledDrift d u 0 t (.inr (.inl i))| ≤
      homLx d X K * ‖s - t‖ := by
  have hσ := d.activity.σ_pos
  have hν := d.activity.ν_pos.le
  have hnn (z : MindState (Fin N) n T Unit) (j : Fin N) : 0 ≤ assembledInputs d u 0 z j := by
    rw [hom_inputs hd]; exact le_max_right _ _
  have hsum : ∑ j, |assembledInputs d u 0 s j - assembledInputs d u 0 t j| ≤
      (N : ℝ) * (N * (X + K) * ‖s - t‖) := by
    calc
      _ ≤ ∑ _ : Fin N, N * (X + K) * ‖s - t‖ :=
        Finset.sum_le_sum fun j _ ↦ hom_input_difference hd u hK hs ht j
      _ = _ := by simp
  have hT : |normalizedTarget d.activity.σ d.activity.g (assembledInputs d u 0 s) i -
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u 0 t) i| ≤
        (((N : ℝ) + 1) * N * (X + K) / d.activity.σ) * ‖s - t‖ := by
    calc
      _ ≤ (1 / d.activity.σ) * ∑ j, |assembledInputs d u 0 s j - assembledInputs d u 0 t j| :=
        normalizedTarget_lipschitz hσ _ _ (hnn s) (hnn t) i
      _ ≤ (1 / d.activity.σ) * ((N : ℝ) * (N * (X + K) * ‖s - t‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ _ := by
        have hp : 0 ≤ (N : ℝ) * (X + K) * ‖s - t‖ :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hX hK)) (norm_nonneg _)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ]
        nlinarith
  have hx := hom_coordinate s t (.inr (.inl i))
  rw [hom_activity, hom_activity, ← mul_sub, abs_mul, abs_of_nonneg hν]
  calc
    _ = d.activity.ν * |(normalizedTarget d.activity.σ d.activity.g (assembledInputs d u 0 s) i -
        normalizedTarget d.activity.σ d.activity.g (assembledInputs d u 0 t) i) -
          (mindActivity s i - mindActivity t i)| := by congr 2; ring
    _ ≤ d.activity.ν * ((((N : ℝ) + 1) * N * (X + K) / d.activity.σ) * ‖s - t‖ + ‖s - t‖) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hT hx)) hν
    _ = _ := by dsimp only [homLx]; ring

theorem hom_trace_difference (hrate : 0 ≤ d.rate ()) (u : Fin N → ℝ)
    (s t : MindState (Fin N) n T Unit) (i : Fin N) :
    |assembledDrift d u 0 s (.inr (.inr (.inr (i, ())))) -
      assembledDrift d u 0 t (.inr (.inr (.inr (i, ()))))| ≤ homLr d * ‖s - t‖ := by
  have hx := hom_coordinate s t (.inr (.inl i))
  have hr := hom_coordinate s t (.inr (.inr (.inr (i, ()))))
  rw [hom_trace, hom_trace, ← mul_sub, abs_mul, abs_of_nonneg hrate]
  calc
    _ = d.rate () * |(mindActivity s i - mindActivity t i) -
        (mindTrace s i () - mindTrace t i ())| := by congr 2; ring
    _ ≤ d.rate () * (‖s - t‖ + ‖s - t‖) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hx hr)) hrate
    _ = _ := by dsimp only [homLr]; ring

theorem hom_relation_difference (hd : HomSubclass d m) (hm : 0 ≤ m) (hβ0 : 0 ≤ d.β)
    (hβ1 : d.β ≤ 1) (u : Fin N → ℝ) {U X K V : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hU : ∀ i, |u i| ≤ U) {s t : MindState (Fin N) n T Unit} (hs : HomBox X K V s)
    (ht : HomBox X K V t) (i j : Fin N) :
    |assembledDrift d u 0 s (.inl (i, j)) - assembledDrift d u 0 t (.inl (i, j))| ≤
      homLW d m U X K * ‖s - t‖ := by
  let D := ‖s - t‖
  let ps := ∑ l, mindRelation s i l * mindActivity s l
  let pt := ∑ l, mindRelation t i l * mindActivity t l
  have hps : |ps| ≤ N * K * X := hom_prediction_bound hK hs i
  have hpd : |ps - pt| ≤ N * (X + K) * D := hom_prediction_difference hK hs ht i
  have he : |u i - ps| ≤ U + N * K * X := (abs_sub _ _).trans (add_le_add (hU i) hps)
  have her : |(u i - ps) - (u i - pt)| ≤ N * (X + K) * D := by
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hpd
  have hr : |mindTrace s j () - mindTrace t j ()| ≤ D :=
    hom_coordinate s t (.inr (.inr (.inr (j, ()))))
  have hx : |mindActivity s i - mindActivity t i| ≤ D := hom_coordinate s t (.inr (.inl i))
  have hw : |mindRelation s i j - mindRelation t i j| ≤ D := hom_coordinate s t (.inl (i, j))
  have hrt : |mindTrace t j ()| ≤ X := by rw [abs_of_nonneg (ht.2.1 j).1]; exact (ht.2.1 j).2
  have hxt : |mindActivity t i| ≤ X := by rw [abs_of_nonneg (ht.1 i).1]; exact (ht.1 i).2
  have hpred : |mindTrace s j () * (u i - ps) - mindTrace t j () * (u i - pt)| ≤
      (U + 2 * N * K * X + N * X ^ 2) * D := by
    calc
      _ ≤ |mindTrace s j () - mindTrace t j ()| * |u i - ps| +
          |mindTrace t j ()| * |(u i - ps) - (u i - pt)| := hom_product _ _ _ _
      _ ≤ D * (U + N * K * X) + X * (N * (X + K) * D) :=
        add_le_add (mul_le_mul hr he (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hrt her (abs_nonneg _) hX)
      _ = _ := by ring
  have hdist : |(mindTrace s j () - mindRelation s i j) -
      (mindTrace t j () - mindRelation t i j)| ≤ 2 * D := by
    calc
      _ = |(mindTrace s j () - mindTrace t j ()) -
          (mindRelation s i j - mindRelation t i j)| := by congr 1; ring
      _ ≤ D + D := (abs_sub _ _).trans (add_le_add hr hw)
      _ = _ := by ring
  have hdiff : |mindTrace s j () - mindRelation s i j| ≤ X + K := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (hs.2.1 j).1]
    exact add_le_add (hs.2.1 j).2 (hs.2.2.1 i j)
  have hbind : |mindActivity s i * (mindTrace s j () - mindRelation s i j) -
      mindActivity t i * (mindTrace t j () - mindRelation t i j)| ≤ (3 * X + K) * D := by
    calc
      _ ≤ |mindActivity s i - mindActivity t i| * |mindTrace s j () - mindRelation s i j| +
          |mindActivity t i| * |(mindTrace s j () - mindRelation s i j) -
            (mindTrace t j () - mindRelation t i j)| := hom_product _ _ _ _
      _ ≤ D * (X + K) + X * (2 * D) :=
        add_le_add (mul_le_mul hx hdiff (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hxt hdist (abs_nonneg _) hX)
      _ = _ := by ring
  have hζ : 0 ≤ 1 - d.β := by linarith
  rw [hom_relation hd, hom_relation hd, ← mul_sub, abs_mul, abs_of_nonneg hm]
  calc
    _ ≤ m * ((1 - d.β) * ((U + 2 * N * K * X + N * X ^ 2) * D) + d.β * ((3 * X + K) * D)) := by
      apply mul_le_mul_of_nonneg_left _ hm
      calc
        _ = |(1 - d.β) * (mindTrace s j () * (u i - ps) - mindTrace t j () * (u i - pt)) +
            d.β * (mindActivity s i * (mindTrace s j () - mindRelation s i j) -
              mindActivity t i * (mindTrace t j () - mindRelation t i j))| := by
          congr 1; dsimp only [ps, pt]; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul, abs_of_nonneg hζ]; exact mul_le_mul_of_nonneg_left hpred hζ)
          (by rw [abs_mul, abs_of_nonneg hβ0]; exact mul_le_mul_of_nonneg_left hbind hβ0))
    _ = _ := by dsimp only [homLW, D]; ring

theorem hom_value_difference (hd : HomSubclass d m) (hrate : 0 ≤ d.rate ()) (u : Fin N → ℝ)
    {R ηmax τmin X K V : ℝ} (hX : 0 ≤ X) (hV : 0 ≤ V) (hR : ∀ b, |d.reward u b| ≤ R)
    (hη : ∀ b, |d.η b| ≤ ηmax) (hτ : 0 < τmin) (hτa : ∀ a, τmin ≤ d.τ a)
    {s t : MindState (Fin N) n T Unit} (hs : HomBox X K V s) (ht : HomBox X K V t)
    (i : Fin N) (b : Fin n) (a : T) :
    |assembledDrift d u 0 s (.inr (.inr (.inl (i, b, a)))) -
      assembledDrift d u 0 t (.inr (.inr (.inl (i, b, a))))| ≤
        homLv d R ηmax τmin X V * ‖s - t‖ := by
  let D := ‖s - t‖
  have hτp : 0 < d.τ a := hτ.trans_le (hτa a)
  have hinv : 1 / d.τ a ≤ 1 / τmin := one_div_le_one_div_of_le hτ (hτa a)
  have hinv0 : 0 ≤ 1 / d.τ a := by positivity
  have hηm : 0 ≤ ηmax := (abs_nonneg _).trans (hη b)
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR b)
  let c := fun (z : MindState (Fin N) n T Unit) (j : Fin N) ↦
    d.rate () * (mindActivity z j - mindTrace z j ()) - mindTrace z j () / d.τ a
  let δ := fun (z : MindState (Fin N) n T Unit) ↦
    d.reward u b + ∑ j, c z j * mindValue z j b a
  have hc_bound (z : MindState (Fin N) n T Unit) (hz : HomBox X K V z) (j : Fin N) :
      |c z j| ≤ X * (d.rate () + 1 / τmin) := by
    have hxr : |mindActivity z j - mindTrace z j ()| ≤ X := by
      rw [abs_le]; constructor <;> linarith [(hz.1 j).1, (hz.1 j).2, (hz.2.1 j).1, (hz.2.1 j).2]
    have hrτ : |mindTrace z j () / d.τ a| ≤ X * (1 / τmin) := by
      rw [abs_div, abs_of_nonneg (hz.2.1 j).1, abs_of_pos hτp, div_eq_mul_one_div]
      exact mul_le_mul (hz.2.1 j).2 hinv hinv0 hX
    calc
      _ ≤ |d.rate () * (mindActivity z j - mindTrace z j ())| +
          |mindTrace z j () / d.τ a| := abs_sub _ _
      _ ≤ d.rate () * X + X * (1 / τmin) := by
        rw [abs_mul, abs_of_nonneg hrate]
        exact add_le_add (mul_le_mul_of_nonneg_left hxr hrate) hrτ
      _ = _ := by ring
  have hc_diff (j : Fin N) : |c s j - c t j| ≤ (2 * d.rate () + 1 / τmin) * D := by
    have hx := hom_coordinate s t (.inr (.inl j))
    have hr := hom_coordinate s t (.inr (.inr (.inr (j, ()))))
    change |mindActivity s j - mindActivity t j| ≤ D at hx
    change |mindTrace s j () - mindTrace t j ()| ≤ D at hr
    calc
      _ = |d.rate () * ((mindActivity s j - mindActivity t j) -
          (mindTrace s j () - mindTrace t j ())) -
            (mindTrace s j () - mindTrace t j ()) * (1 / d.τ a)| := by
        congr 1; dsimp only [c]; ring
      _ ≤ d.rate () * (D + D) + D * (1 / τmin) := by
        apply (abs_sub _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg hrate, abs_of_nonneg hinv0]
        exact add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hx hr))
          hrate) (mul_le_mul hr hinv hinv0 (norm_nonneg _))
      _ = _ := by ring
  have hδ_bound : |δ s| ≤ R + N * X * (d.rate () + 1 / τmin) * V := by
    calc
      _ ≤ |d.reward u b| + ∑ j, |c s j * mindValue s j b a| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ R + ∑ _ : Fin N, X * (d.rate () + 1 / τmin) * V := by
        refine add_le_add (hR b) (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul (hc_bound s hs j) (hs.2.2.2 j b a) (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  have hδ_diff : |δ s - δ t| ≤ N * ((2 * d.rate () + 1 / τmin) * V +
      X * (d.rate () + 1 / τmin)) * D := by
    have : δ s - δ t = ∑ j, (c s j * mindValue s j b a - c t j * mindValue t j b a) := by
      dsimp only [δ]; rw [Finset.sum_sub_distrib]; ring
    rw [this]
    calc
      _ ≤ ∑ j, |c s j * mindValue s j b a - c t j * mindValue t j b a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, ((2 * d.rate () + 1 / τmin) * V + X * (d.rate () + 1 / τmin)) * D := by
        refine Finset.sum_le_sum fun j _ ↦ (hom_product _ _ _ _).trans ?_
        have hv := hom_coordinate s t (.inr (.inr (.inl (j, b, a))))
        change |mindValue s j b a - mindValue t j b a| ≤ D at hv
        calc
          _ ≤ (2 * d.rate () + 1 / τmin) * D * V + X * (d.rate () + 1 / τmin) * D :=
            add_le_add (mul_le_mul (hc_diff j) (hs.2.2.2 j b a) (abs_nonneg _)
              (by positivity)) (mul_le_mul (hc_bound t ht j) hv (abs_nonneg _) (by positivity))
          _ = _ := by ring
      _ = _ := by simp; ring
  have hr := hom_coordinate s t (.inr (.inr (.inr (i, ()))))
  change |mindTrace s i () - mindTrace t i ()| ≤ D at hr
  have hrt : |mindTrace t i ()| ≤ X := by rw [abs_of_nonneg (ht.2.1 i).1]; exact (ht.2.1 i).2
  rw [hom_value hd u s (fun j ↦ (hs.2.1 j).1), hom_value hd u t (fun j ↦ (ht.2.1 j).1)]
  change |mindTrace s i () * d.η b * δ s - mindTrace t i () * d.η b * δ t| ≤ _
  have hprod : |mindTrace s i () * δ s - mindTrace t i () * δ t| ≤
      (R + N * X * (2 * d.rate () + 1 / τmin) * V +
        X * N * (2 * d.rate () + 1 / τmin) * (V + X)) * D := by
    have hτ0 : 0 ≤ 1 / τmin := by positivity
    calc
      _ ≤ |mindTrace s i () - mindTrace t i ()| * |δ s| + |mindTrace t i ()| * |δ s - δ t| :=
        hom_product _ _ _ _
      _ ≤ D * (R + N * X * (d.rate () + 1 / τmin) * V) +
          X * (N * ((2 * d.rate () + 1 / τmin) * V + X * (d.rate () + 1 / τmin)) * D) :=
        add_le_add (mul_le_mul hr hδ_bound (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hrt hδ_diff (abs_nonneg _) hX)
      _ ≤ _ := by
        have hD : 0 ≤ D := norm_nonneg _
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        have h1 : N * X * (d.rate () + 1 / τmin) * V ≤ N * X * (2 * d.rate () + 1 / τmin) * V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg hN hX)) hV
        have h2 : X * (N * X * (d.rate () + 1 / τmin)) ≤
            X * (N * X * (2 * d.rate () + 1 / τmin)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg hN hX)) hX
        nlinarith [mul_le_mul_of_nonneg_right h1 hD, mul_le_mul_of_nonneg_right h2 hD]
  calc
    _ = |d.η b| * |mindTrace s i () * δ s - mindTrace t i () * δ t| := by
      rw [← abs_mul]; congr 1; ring
    _ ≤ ηmax * ((R + N * X * (2 * d.rate () + 1 / τmin) * V +
        X * N * (2 * d.rate () + 1 / τmin) * (V + X)) * D) :=
      mul_le_mul (hη b) hprod (abs_nonneg _) hηm
    _ = _ := by dsimp only [homLv, D]; ring

/-- (C6)'s printed L_K is a valid rectangular box constant for the complete drift
(I with its full pool, both II writers, every III axis and horizon, D4) of every
member of the declared subclass, at all of its free constants, for any input
bounded by U whose primary delivery is bounded by R. -/
theorem hom_drift_difference (hd : HomSubclass d m) (hm : 0 ≤ m) (hβ0 : 0 ≤ d.β)
    (hβ1 : d.β ≤ 1) (hrate : 0 ≤ d.rate ()) (u : Fin N → ℝ)
    {U R ηmax τmin X K V : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hU : ∀ i, |u i| ≤ U) (hR : ∀ b, |d.reward u b| ≤ R) (hη : ∀ b, |d.η b| ≤ ηmax)
    (hτ : 0 < τmin) (hτa : ∀ a, τmin ≤ d.τ a)
    {s t : MindState (Fin N) n T Unit} (hs : HomBox X K V s) (ht : HomBox X K V t) :
    ‖assembledDrift d u 0 s - assembledDrift d u 0 t‖ ≤
      homLK d m U R ηmax τmin X K V * ‖s - t‖ := by
  have hD := norm_nonneg (s - t)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg ?_ hD)).mpr
  · intro c
    change |assembledDrift d u 0 s c - assembledDrift d u 0 t c| ≤ _
    rcases c with ⟨i, j⟩ | (i | (⟨i, b, a⟩ | ⟨i, l⟩))
    · exact (hom_relation_difference hd hm hβ0 hβ1 u hX hK hU hs ht i j).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hD)
    · exact (hom_activity_difference hd u hX hK hs ht i).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hD)
    · exact (hom_value_difference hd hrate u hX hV hR hη hτ hτa hs ht i b a).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hD)
    · cases l
      exact (hom_trace_difference hrate u s t i).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hD)
  · exact (by unfold homLr; positivity : 0 ≤ homLr d).trans
      ((le_max_right _ _).trans (le_max_left _ _))

end
end MindFormal.A798CoPresentRecruit
