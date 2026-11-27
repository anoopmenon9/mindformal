import MindFormal.Chapters.Ch04.ValueWrites
import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch07.CouplingReads
import MindFormal.Chapters.Ch07.PairingHistory
import MindFormal.Run.OwnRun
import MindFormal.Run.StateOwn
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 8's value writer (13.13–13.20): Equation III's vector drift at a state, its exact
accounting along the verified continuing reference and along the actual run on the mind's own
noise, and the closed forms of the named held-presence comparisons. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology

/-! ### The vector writer at a state -/

section fields

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- The compiled drift data's coefficient fields are the instance's own. -/
theorem instance_drift_fields (I : EquationInstance N n T Λ J) :
    I.drift.presence = I.presence ∧ I.drift.η = I.η ∧ I.drift.response = I.response ∧
      I.drift.τ = I.τ ∧ I.drift.β = I.β ∧ I.drift.drive = I.drive :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end fields

section pointwise

variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

/-- 13.13 (1): the value coordinate (i,b,a) of the complete drift is c(r_i)η_bk_b(δ(a)). -/
theorem valueDrift_eq (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift d u q s (.inr (.inr (.inl (i, b, a)))) =
      d.presence (mindTrace s i) * d.η b * d.response (assembledResidual d u s a) b := rfl

/-- 13.13 (2): the simultaneous vector relation 𝒞_jb_i^v−𝒞_ib_j^v=0. -/
theorem valueDrift_ratio (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) (b : Fin n) (a : T) :
    d.presence (mindTrace s j) * assembledDrift d u q s (.inr (.inr (.inl (i, b, a)))) -
      d.presence (mindTrace s i) * assembledDrift d u q s (.inr (.inr (.inl (j, b, a)))) = 0 := by
  rw [valueDrift_eq, valueDrift_eq]; ring

/-- 13.13 (3): for a fixed content contrast ℓ, ℓ^T(drift)_b=η_b(ℓ^T𝒞)k_b(δ). -/
theorem valueDrift_contrast (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (ℓ : Fin N → ℝ) (b : Fin n) (a : T) :
    ∑ i, ℓ i * assembledDrift d u q s (.inr (.inr (.inl (i, b, a)))) =
      d.η b * (∑ i, ℓ i * d.presence (mindTrace s i)) *
        d.response (assembledResidual d u s a) b := by
  simp only [valueDrift_eq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end pointwise

/-! ### The exact accounting along the actual run on its own noise -/

section actual

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 13.13 (2), 13.14 (H1): on the actual run of every draw, a value coordinate is its start plus the
integral of its complete III drift plus its own accumulated innovation (values are not reflected).
-/
theorem actual_value_accounting (G : PhysicalGlobalData N n T Λ) (t : ℝ) (ht : 0 ≤ t)
    (i : Fin N) (b : Fin n) (a : T) :
    mindValue (G.state t) i b a - mindValue (G.state 0) i b a =
      (∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) i) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) +
      G.driver t.toNNReal (.inr (.inr (.inl (i, b, a)))) := by
  have e := physicalGlobal_coordinate_equation G t ht (.inr (.inr (.inl (i, b, a))))
  simp only [add_zero] at e
  change G.state t _ - G.state 0 _ = _
  rw [e]
  simp only [valueDrift_eq]
  ring

/-- 13.13 (3), 13.14 (H5): on the actual run, a fixed content contrast ℓ of element b changes by
η_b∫(ℓ^T𝒞)k_b(δ) plus the contrast of its own innovations. -/
theorem actual_contrast_accounting (G : PhysicalGlobalData N n T Λ) (t : ℝ) (ht : 0 ≤ t)
    (ℓ : Fin N → ℝ) (b : Fin n) (a : T) :
    ∑ i, ℓ i * mindValue (G.state t) i b a - ∑ i, ℓ i * mindValue (G.state 0) i b a =
      (∫ s in (0:ℝ)..t, G.data.η b * (∑ i, ℓ i * G.data.presence (mindTrace (G.state s) i)) *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) +
      ∑ i, ℓ i * G.driver t.toNNReal (.inr (.inr (.inl (i, b, a)))) := by
  have hint (i : Fin N) : IntervalIntegrable (fun s ↦ G.data.presence (mindTrace (G.state s) i) *
      G.data.η b * G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)
      volume 0 t :=
    (physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i, b, a)))) le_rfl ht)
  have hsum : (fun s ↦ G.data.η b * (∑ i, ℓ i * G.data.presence (mindTrace (G.state s) i)) *
      G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) =
      fun s ↦ ∑ i, ℓ i * (G.data.presence (mindTrace (G.state s) i) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) := by
    funext s
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, intervalIntegral.integral_finsetSum (fun i _ ↦ (hint i).const_mul (ℓ i)),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← mul_sub, actual_value_accounting G t ht i b a]
  ring

/-- 13.13 (5): on the actual run, an element contrast ℓ of content i with Σ_bℓ_bη_bk_b(z)=0 for
every z moves exactly by its own innovations. -/
theorem actual_null_contrast (G : PhysicalGlobalData N n T Λ) (t : ℝ) (ht : 0 ≤ t) (i : Fin N)
    (a : T) (ℓ : Fin n → ℝ) (hnull : ∀ z, ∑ b, ℓ b * G.data.η b * G.data.response z b = 0) :
    ∑ b, ℓ b * mindValue (G.state t) i b a - ∑ b, ℓ b * mindValue (G.state 0) i b a =
      ∑ b, ℓ b * G.driver t.toNNReal (.inr (.inr (.inl (i, b, a)))) := by
  have hint (b : Fin n) : IntervalIntegrable (fun s ↦ G.data.presence (mindTrace (G.state s) i) *
      G.data.η b * G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)
      volume 0 t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i, b, a)))) le_rfl ht
  have hzero : ∑ b, ℓ b * (∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) i) *
      G.data.η b * G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) = 0 := by
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun b _ ↦ (hint b).const_mul (ℓ b))]
    have : ∀ s, ∑ b, ℓ b * (G.data.presence (mindTrace (G.state s) i) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) = 0 := by
      intro s
      have h := hnull (assembledResidual G.data (G.input s) (G.state s) a)
      calc ∑ b, ℓ b * (G.data.presence (mindTrace (G.state s) i) * G.data.η b *
            G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) =
          G.data.presence (mindTrace (G.state s) i) * ∑ b, ℓ b * G.data.η b *
            G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = 0 := by rw [h, mul_zero]
    simp [this]
  rw [← Finset.sum_sub_distrib]
  have : ∀ b, ℓ b * mindValue (G.state t) i b a - ℓ b * mindValue (G.state 0) i b a =
      ℓ b * (∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) i) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) +
      ℓ b * G.driver t.toNNReal (.inr (.inr (.inl (i, b, a)))) := by
    intro b
    rw [← mul_add, ← actual_value_accounting G t ht i b a]
    ring
  simp only [this, Finset.sum_add_distrib, hzero, zero_add]

/-- 13.13 (5): on the actual run, when k_{b₊}=k_{b₋} the contrast Z_i=v_{ib₊}/η_{b₊}−v_{ib₋}/η_{b₋}
moves exactly by 𝒩_{ib₊}/η_{b₊}−𝒩_{ib₋}/η_{b₋}. -/
theorem actual_swap_contrast (G : PhysicalGlobalData N n T Λ) (t : ℝ) (ht : 0 ≤ t) (i : Fin N)
    (a : T) (bp bm : Fin n) (hp : G.data.η bp ≠ 0) (hm : G.data.η bm ≠ 0)
    (hk : ∀ z, G.data.response z bp = G.data.response z bm) :
    (mindValue (G.state t) i bp a / G.data.η bp - mindValue (G.state t) i bm a / G.data.η bm) -
        (mindValue (G.state 0) i bp a / G.data.η bp -
          mindValue (G.state 0) i bm a / G.data.η bm) =
      G.driver t.toNNReal (.inr (.inr (.inl (i, bp, a)))) / G.data.η bp -
        G.driver t.toNNReal (.inr (.inr (.inl (i, bm, a)))) / G.data.η bm := by
  have e (b : Fin n) (hb : G.data.η b ≠ 0) :
      mindValue (G.state t) i b a / G.data.η b - mindValue (G.state 0) i b a / G.data.η b =
        (∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) i) *
          G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) +
        G.driver t.toNNReal (.inr (.inr (.inl (i, b, a)))) / G.data.η b := by
    have h := actual_value_accounting G t ht i b a
    have hη : (∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) i) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) =
        G.data.η b * ∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) i) *
          G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hη] at h
    rw [← sub_div, h]
    field_simp
  have ep := e bp hp
  have em := e bm hm
  simp only [hk] at ep
  linarith

/-- 13.14 (H5): on the actual run, the contrast v_iba−v_jba changes by ∫(c_i−c_j)η_bk_b(δ(a)) plus
the contrast of the two own innovations. -/
theorem actual_pair_contrast (G : PhysicalGlobalData N n T Λ) (t : ℝ) (ht : 0 ≤ t) (i j : Fin N)
    (b : Fin n) (a : T) :
    (mindValue (G.state t) i b a - mindValue (G.state t) j b a) -
        (mindValue (G.state 0) i b a - mindValue (G.state 0) j b a) =
      (∫ s in (0:ℝ)..t, (G.data.presence (mindTrace (G.state s) i) -
          G.data.presence (mindTrace (G.state s) j)) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) +
      (G.driver t.toNNReal (.inr (.inr (.inl (i, b, a)))) -
        G.driver t.toNNReal (.inr (.inr (.inl (j, b, a))))) := by
  have hi := actual_value_accounting G t ht i b a
  have hj := actual_value_accounting G t ht j b a
  have hint (k : Fin N) : IntervalIntegrable (fun s ↦ G.data.presence (mindTrace (G.state s) k) *
      G.data.η b * G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)
      volume 0 t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (k, b, a)))) le_rfl ht
  have heq : (∫ s in (0:ℝ)..t, (G.data.presence (mindTrace (G.state s) i) -
      G.data.presence (mindTrace (G.state s) j)) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) =
      (∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) i) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) -
      ∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) j) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b := by
    rw [← intervalIntegral.integral_sub (hint i) (hint j)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [heq]
  linarith

/-- 13.19 (VF2): on the actual run, a fixed read 𝔉_z=Σ_{a,b}ℓ_{ab}v_zba of content z changes by
∫c(r_z)Σℓ_{ab}η_bk_b(δ(a)) plus the read of its own innovations. -/
theorem actual_read_accounting (G : PhysicalGlobalData N n T Λ) (t : ℝ) (ht : 0 ≤ t) (z : Fin N)
    (ℓ : T → Fin n → ℝ) :
    ∑ a, ∑ b, ℓ a b * mindValue (G.state t) z b a - ∑ a, ∑ b, ℓ a b * mindValue (G.state 0) z b a =
      (∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) z) *
        ∑ a, ∑ b, ℓ a b * (G.data.η b *
          G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)) +
      ∑ a, ∑ b, ℓ a b * G.driver t.toNNReal (.inr (.inr (.inl (z, b, a)))) := by
  have hint (a : T) (b : Fin n) : IntervalIntegrable (fun s ↦ G.data.presence
      (mindTrace (G.state s) z) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) volume 0 t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (z, b, a)))) le_rfl ht
  have hfun : (fun s ↦ G.data.presence (mindTrace (G.state s) z) *
      ∑ a, ∑ b, ℓ a b * (G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)) =
      fun s ↦ ∑ a, ∑ b, ℓ a b * (G.data.presence (mindTrace (G.state s) z) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b) := by
    funext s
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hsplit : (∫ s in (0:ℝ)..t, ∑ a, ∑ b, ℓ a b * (G.data.presence (mindTrace (G.state s) z) *
      G.data.η b * G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)) =
      ∑ a, ∑ b, ℓ a b * ∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) z) *
        G.data.η b * G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b := by
    have hint2 : ∀ a, IntervalIntegrable (fun s ↦ ∑ b, ℓ a b * (G.data.presence
        (mindTrace (G.state s) z) * G.data.η b *
          G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)) volume 0 t := by
      intro a
      have := IntervalIntegrable.sum Finset.univ (fun b _ ↦ (hint a b).const_mul (ℓ a b))
      exact this.congr (fun s _ ↦ by simp [Finset.sum_apply])
    rw [intervalIntegral.integral_finsetSum (fun a _ ↦ hint2 a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun b _ ↦ (hint a b).const_mul (ℓ a b))]
    simp only [intervalIntegral.integral_const_mul]
  have hI : (∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) z) *
      ∑ a, ∑ b, ℓ a b * (G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b)) =
      ∑ a, ∑ b, ℓ a b * ∫ s in (0:ℝ)..t, G.data.presence (mindTrace (G.state s) z) *
        G.data.η b * G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b := by
    rw [← hsplit]
    exact intervalIntegral.integral_congr fun s _ ↦ congrFun hfun s
  rw [hI, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_sub, actual_value_accounting G t ht z b a]
  ring

end actual

/-! ### Element contrasts, the balance's value condition and the first variation -/

section contrasts

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

omit [Fintype T] in
/-- 13.13 (5): an element contrast ℓ of content i has drift c(r_i)Σ_bℓ_bη_bk_b(δ(a)). -/
theorem elementContrast_drift (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (a : T) (ℓ : Fin n → ℝ) :
    ∑ b, ℓ b * assembledDrift d u q s (.inr (.inr (.inl (i, b, a)))) =
      d.presence (mindTrace s i) * ∑ b, ℓ b * d.η b * d.response (assembledResidual d u s a) b := by
  simp only [valueDrift_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- 13.13 (5), the converse: with a nontrivial presence function (some r ≥ 0 with c(r)≠0), an
element contrast of content i whose drift vanishes at every state, input and mode lies in 𝒰^⊥:
Σ_bℓ_bη_bk_b(z)=0 for every z. At equal activity and traces m (no presence rate), zero input (no
delivery) and a signed bank on content i, the surprise is any prescribed vector. -/
theorem nullContrast_converse {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (i : Fin N) (a : T) (ℓ : Fin n → ℝ) (hc : ∃ r, 0 ≤ r ∧ I.presence r ≠ 0)
    (h : ∀ u q s, ∑ b, ℓ b * assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) = 0) :
    ∀ z, ∑ b, ℓ b * I.η b * I.response z b = 0 := by
  classical
  intro z
  obtain ⟨r, hr0, hr⟩ := hc
  set m : ℝ := ∑ l, |r l|
  have hm : r ≤ fun _ ↦ m := fun l ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun l ↦ |r l|) (fun l _ ↦ abs_nonneg _) (Finset.mem_univ l))
  have hm0 : (0 : Λ → ℝ) ≤ fun _ ↦ m := hr0.trans hm
  have hP : 0 < I.presence (fun _ ↦ m) := by
    have h1 := A.presence_monotone hr0 hm0 hm
    have h2 := A.presence_nonnegative r hr0
    exact lt_of_lt_of_le (lt_of_le_of_ne h2 (Ne.symm hr)) h1
  set P := I.presence (fun _ ↦ m)
  let s : MindState (Fin N) n T Λ := fun k ↦ match k with
    | .inl _ => 0
    | .inr (.inl _) => m
    | .inr (.inr (.inl (j, b, a'))) => if j = i ∧ a' = a then -(I.τ a * z b / P) else 0
    | .inr (.inr (.inr _)) => m
  have htr : ∀ j, mindTrace s j = fun _ ↦ m := fun j ↦ rfl
  have hrate : ∀ j, assembledPresenceRate I.drift s j = 0 := by
    intro j
    simp only [assembledPresenceRate]
    exact Finset.sum_eq_zero fun l _ ↦ by
      change _ * _ * (m - m) = 0
      ring
  have hτ : I.τ a ≠ 0 := (A.horizon_positive a).ne'
  have hres : assembledResidual I.drift 0 s a = z := by
    funext b
    simp only [assembledResidual, hrate, htr, zero_sub]
    have h0 : I.drift.reward 0 b = 0 := by
      rw [instance_reward_primary]
      change I.delivery 0 b = 0
      rw [A.delivery_zero]; rfl
    rw [h0, zero_add, Finset.sum_eq_single i (fun j _ hj ↦ by
      change _ * (if j = i ∧ a = a then _ else _) = 0
      simp [hj]) (by simp)]
    change -(P / I.τ a) * (if i = i ∧ a = a then -(I.τ a * z b / P) else 0) = z b
    simp only [and_self, ite_true]
    field_simp
  have h1 := h 0 0 s
  rw [elementContrast_drift, htr, hres] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hP.ne'
  · exact h2

omit [Fintype T] in
/-- 13.13 (6), 13.14 (H6): at a state whose traces equal its activities (no presence rate), the
surprise is K−Π/τ, Π_b=Σ_jc(r_j)v_jb(a); at positive presence the value condition c(r_i)k(K−Π/τ)=0
holds exactly when k(K−Π/τ)=0, and, when k vanishes only at zero, exactly when Π=τK. -/
theorem settled_value_condition (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (a : T)
    (hrate : ∀ j, assembledPresenceRate d s j = 0) (hτ : d.τ a ≠ 0) (i : Fin N)
    (hpos : 0 < d.presence (mindTrace s i)) :
    assembledResidual d u s a =
      (fun b ↦ d.reward u b - (∑ j, d.presence (mindTrace s j) * mindValue s j b a) / d.τ a) ∧
    ((∀ b, d.presence (mindTrace s i) * d.response (assembledResidual d u s a) b = 0) ↔
      d.response (assembledResidual d u s a) = 0) ∧
    ((∀ z, d.response z = 0 → z = 0) → (∀ y, y = 0 → d.response y = 0) →
      ((∀ b, d.presence (mindTrace s i) * d.response (assembledResidual d u s a) b = 0) ↔
        ∀ b, (∑ j, d.presence (mindTrace s j) * mindValue s j b a) = d.τ a * d.reward u b)) := by
  have hres : assembledResidual d u s a =
      fun b ↦ d.reward u b - (∑ j, d.presence (mindTrace s j) * mindValue s j b a) / d.τ a := by
    funext b
    simp only [assembledResidual, hrate, Finset.sum_div, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hiff : (∀ b, d.presence (mindTrace s i) * d.response (assembledResidual d u s a) b = 0) ↔
      d.response (assembledResidual d u s a) = 0 := by
    constructor
    · intro h; funext b
      exact (mul_eq_zero.mp (h b)).resolve_left hpos.ne'
    · intro h b; rw [h]; simp
  refine ⟨hres, hiff, fun hk0 hk1 ↦ hiff.trans ⟨fun h b ↦ ?_, fun h ↦ hk1 _ ?_⟩⟩
  · have := congrFun (hk0 _ h) b
    rw [hres] at this
    simp only [Pi.zero_apply] at this
    field_simp at this
    linarith
  · rw [hres]; funext b; rw [h b]; field_simp; simp

/-- 13.13 (8): the first variation of the vector writer c·η_b·k_b(δ) along a differentiable
one-parameter family of presence, rate and surprise, the response differentiable at the surprise:
ΔC·ηk+CΔηk+Cη(J_k(δ)Δδ)_b. -/
theorem valueWriter_variation {C η : ℝ → ℝ} {δ : ℝ → Fin n → ℝ} {k : (Fin n → ℝ) → Fin n → ℝ}
    {p C' η' : ℝ} {δ' : Fin n → ℝ} {Dk : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (b : Fin n)
    (hC : HasDerivAt C C' p) (hη : HasDerivAt η η' p) (hδ : HasDerivAt δ δ' p)
    (hk : HasFDerivAt k Dk (δ p)) :
    HasDerivAt (fun p ↦ C p * η p * k (δ p) b)
      (C' * η p * k (δ p) b + C p * η' * k (δ p) b + C p * η p * Dk δ' b) p := by
  have hkb : HasDerivAt (fun p ↦ k (δ p) b) (Dk δ' b) p := by
    have := (hk.comp_hasDerivAt p hδ)
    exact (hasDerivAt_pi.mp this) b
  convert (hC.mul hη).mul hkb using 1
  simp only [Pi.mul_apply]
  ring

/-- 13.13 (8): the first variation of the surprise K+Σ_j(Ċ_j−C_j/τ)v_j along a differentiable
family, the horizon included: ΔK+Σ_j{(ΔĊ_j−ΔC_j/τ)v_j+(Ċ_j−C_j/τ)Δv_j}+ΠΔτ/τ², Π=Σ_jC_jv_j. -/
theorem surprise_variation {K τ : ℝ → ℝ} {Cp Dp vp : Fin N → ℝ → ℝ} {p K' τ' : ℝ}
    {C' D' v' : Fin N → ℝ} (hτ : τ p ≠ 0) (hK : HasDerivAt K K' p) (hτd : HasDerivAt τ τ' p)
    (hC : ∀ j, HasDerivAt (Cp j) (C' j) p) (hD : ∀ j, HasDerivAt (Dp j) (D' j) p)
    (hv : ∀ j, HasDerivAt (vp j) (v' j) p) :
    HasDerivAt (fun p ↦ K p + ∑ j, (Dp j p - Cp j p / τ p) * vp j p)
      (K' + ∑ j, ((D' j - C' j / τ p) * vp j p + (Dp j p - Cp j p / τ p) * v' j) +
        (∑ j, Cp j p * vp j p) * τ' / τ p ^ 2) p := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
    (((hD j).sub ((hC j).div hτd hτ)).mul (hv j)))
  convert hK.add hsum using 1
  rw [add_assoc]
  congr 1
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

end contrasts

/-! ### The reference's no-write test, the all-element criterion and a rectangular delivery -/

section reference

/-- On [t₀,t₁], an integrable g whose integral from t₀ vanishes at every time is zero at almost
every time of (t₀,t₁). -/
theorem ae_zero_of_integral_zero_from {g : ℝ → ℝ} {t0 t1 : ℝ} (h01 : t0 ≤ t1)
    (hg : IntervalIntegrable g volume t0 t1)
    (h0 : ∀ t ∈ Icc t0 t1, ∫ w in t0..t, g w = 0) : ∀ᵐ w, w ∈ Ioo t0 t1 → g w = 0 := by
  filter_upwards [hg.ae_hasDerivAt_integral] with w hw hwI
  have hd := hw (by rw [uIcc_of_le h01]; exact Ioo_subset_Icc_self hwI) t0
    (by rw [uIcc_of_le h01]; exact ⟨le_rfl, h01⟩)
  have hloc : (fun x ↦ ∫ t in t0..x, g t) =ᶠ[𝓝 w] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hwI.1 hwI.2] with x hx
    exact h0 x (Ioo_subset_Icc_self hx)
  exact hd.unique ((hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq hloc)

/-- The integral over [t₀,s] of a function zero at almost every time of (t₀,t₁) vanishes for s ∈
[t₀,t₁]. -/
theorem integral_zero_of_ae_zero {g : ℝ → ℝ} {t0 t1 s : ℝ} (hs : s ∈ Icc t0 t1)
    (h : ∀ᵐ w, w ∈ Ioo t0 t1 → g w = 0) : ∫ w in t0..s, g w = 0 := by
  have hne : ∀ᵐ w : ℝ, w ≠ t1 := by simp [ae_iff, measure_singleton]
  have : ∫ w in t0..s, g w = ∫ w in t0..s, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h, hne] with w hw hw1 hwI
    rw [uIoc_of_le hs.1] at hwI
    exact hw ⟨hwI.1, lt_of_le_of_ne (hwI.2.trans hs.2) hw1⟩
  rw [this, intervalIntegral.integral_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 13.13 (17): on the verified continuing reference of draw z, content i's value element b at
horizon a stays constant through [t₀,t₁] exactly when c(r_i)k_b(δ(a))=0 at almost every time of
(t₀,t₁) (η_b>0). -/
theorem reference_noWrite_iff (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (b : Fin n)
    (a : T) (hη : 0 < C.data.toPhysicalNoiseData.data.η b) {t0 t1 : ℝ} (h0 : 0 ≤ t0)
    (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) :
    (∀ s ∈ Icc t0 t1, C.refValue z i b a s = C.refValue z i b a t0) ↔
      ∀ᵐ w, w ∈ Ioo t0 t1 → C.refPresence z i w *
        C.data.toPhysicalNoiseData.data.response (fun b' ↦ C.refSurprise z a b' w) b = 0 := by
  set g := fun w ↦ C.refDrift z w (.inr (.inr (.inl (i, b, a))))
  have hg : IntervalIntegrable g volume t0 t1 := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (.inr (.inr (.inl (i, b, a))))
    have hall : IntervalIntegrable g volume 0 C.horizon :=
      ⟨proj.integrable_comp (C.reference z).integrable.1,
        proj.integrable_comp (C.reference z).integrable.2⟩
    exact hall.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le C.horizon.coe_nonneg]; exact Icc_subset_Icc h0 h1)
  have hch : ∀ s ∈ Icc t0 t1, C.refValue z i b a s - C.refValue z i b a t0 = ∫ w in t0..s, g w :=
    fun s hs ↦ learningRun_value_change C z i b a h0 hs.1 (hs.2.trans h1)
  have hgeq : ∀ w, g w = C.data.toPhysicalNoiseData.data.η b * (C.refPresence z i w *
      C.data.toPhysicalNoiseData.data.response (fun b' ↦ C.refSurprise z a b' w) b) := by
    intro w
    simp only [g, learningRun_value_drift_response C]
    ring
  constructor
  · intro h
    have hz := ae_zero_of_integral_zero_from h01 hg (fun t ht ↦ by
      rw [← hch t ht, h t ht, sub_self])
    filter_upwards [hz] with w hw hwI
    have := hw hwI
    rw [hgeq] at this
    exact (mul_eq_zero.mp this).resolve_left hη.ne'
  · intro h s hs
    have hz : ∀ᵐ w, w ∈ Ioo t0 t1 → g w = 0 := by
      filter_upwards [h] with w hw hwI
      rw [hgeq, hw hwI, mul_zero]
    have := hch s hs
    rw [integral_zero_of_ae_zero hs hz] at this
    linarith

end reference

section allElements

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- 13.13 paragraph 8: for γ ≥ 0 and a nonnegative integrable delivery K on [0,t],
0<∫_0^te^{−γ(t−w)}K(w)dw exactly when 0<∫_0^tK, exactly when K is positive on a set of positive
measure in (0,t]. -/
theorem weighted_delivery_pos_iff {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) {K : ℝ → ℝ}
    (hK : IntervalIntegrable K volume 0 t) (hK0 : ∀ w ∈ Icc 0 t, 0 ≤ K w) :
    (0 < ∫ w in (0:ℝ)..t, Real.exp (-γ * (t - w)) * K w ↔ 0 < ∫ w in (0:ℝ)..t, K w) ∧
    (0 < ∫ w in (0:ℝ)..t, K w ↔ 0 < t ∧ 0 < volume (Function.support K ∩ Ioc 0 t)) := by
  have hE : IntervalIntegrable (fun w ↦ Real.exp (-γ * (t - w)) * K w) volume 0 t :=
    hK.continuousOn_mul (by fun_prop : Continuous (fun w ↦ Real.exp (-γ * (t - w)))).continuousOn
  have hup : ∫ w in (0:ℝ)..t, Real.exp (-γ * (t - w)) * K w ≤ ∫ w in (0:ℝ)..t, K w :=
    intervalIntegral.integral_mono_on ht hE hK fun w hw ↦ by
      have : Real.exp (-γ * (t - w)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hw.2]
      nlinarith [hK0 w hw]
  have hlow : Real.exp (-γ * t) * ∫ w in (0:ℝ)..t, K w ≤
      ∫ w in (0:ℝ)..t, Real.exp (-γ * (t - w)) * K w := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht (hK.const_mul _) hE fun w hw ↦ by
      have : Real.exp (-γ * t) ≤ Real.exp (-γ * (t - w)) :=
        Real.exp_le_exp.mpr (by nlinarith [hw.1])
      nlinarith [hK0 w hw]
  refine ⟨⟨fun h ↦ h.trans_le hup, fun h ↦ (mul_pos (Real.exp_pos _) h).trans_le hlow⟩, ?_⟩
  have hnn : 0 ≤ᵐ[volume.restrict (uIoc 0 t)] K := by
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    exact hK0 w ⟨hw.1.le, hw.2⟩
  exact intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn hK

/-- 13.13 (12): a continuous f against a delivery equal on (0,t] to K₀ on (d,d+L] and zero elsewhere
(0≤d, L≥0, d+L≤t): ∫_0^tf·K=K₀∫_d^{d+L}f. -/
theorem integral_rectangular {f K : ℝ → ℝ} (hf : Continuous f) {t d L K0 : ℝ} (hd : 0 ≤ d)
    (hL : 0 ≤ L) (hdt : d + L ≤ t)
    (hK : ∀ w ∈ Ioc 0 t, K w = (Ioc d (d + L)).indicator (fun _ ↦ K0) w) :
    ∫ w in (0:ℝ)..t, f w * K w = K0 * ∫ w in d..d + L, f w := by
  have hdL : d ≤ d + L := by linarith
  have hcongr : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → (∫ w in a..b, f w * K w) =
      ∫ w in a..b, f w * (Ioc d (d + L)).indicator (fun _ ↦ K0) w := by
    intro a b ha hab hb
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ w : ℝ, w ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with w hw0 hwI
    rw [uIoc_of_le hab] at hwI
    rw [hK w ⟨lt_of_le_of_ne (ha.trans hwI.1.le) (Ne.symm hw0), hwI.2.trans hb⟩]
  have hint : ∀ a b, IntervalIntegrable (fun w ↦ f w * (Ioc d (d + L)).indicator (fun _ ↦ K0) w)
      volume a b := by
    intro a b
    have : (fun w ↦ f w * (Ioc d (d + L)).indicator (fun _ ↦ K0) w) =
        (Ioc d (d + L)).indicator (fun w ↦ f w * K0) := by
      funext w; by_cases h : w ∈ Ioc d (d + L) <;> simp [h]
    rw [this]
    have h := (by fun_prop : Continuous (fun w ↦ f w * K0)).intervalIntegrable (μ := volume) a b
    exact ⟨h.1.indicator measurableSet_Ioc, h.2.indicator measurableSet_Ioc⟩
  rw [hcongr 0 t le_rfl (hd.trans (hdL.trans hdt)) le_rfl,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 d) (hint d t),
    ← intervalIntegral.integral_add_adjacent_intervals (hint d (d + L)) (hint (d + L) t)]
  have z1 : ∫ w in (0:ℝ)..d, f w * (Ioc d (d + L)).indicator (fun _ ↦ K0) w = 0 := by
    have : ∫ w in (0:ℝ)..d, f w * (Ioc d (d + L)).indicator (fun _ ↦ K0) w =
        ∫ w in (0:ℝ)..d, (0:ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun w hw ↦ ?_)
      rw [uIoc_of_le hd] at hw
      simp [show w ∉ Ioc d (d + L) from fun h ↦ absurd hw.2 (not_le.mpr h.1)]
    rw [this, intervalIntegral.integral_zero]
  have z3 : ∫ w in (d + L)..t, f w * (Ioc d (d + L)).indicator (fun _ ↦ K0) w = 0 := by
    have : ∫ w in (d + L)..t, f w * (Ioc d (d + L)).indicator (fun _ ↦ K0) w =
        ∫ w in (d + L)..t, (0:ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun w hw ↦ ?_)
      rw [uIoc_of_le hdt] at hw
      simp [show w ∉ Ioc d (d + L) from fun h ↦ absurd h.2 (not_le.mpr hw.1)]
    rw [this, intervalIntegral.integral_zero]
  have z2 : ∫ w in d..d + L, f w * (Ioc d (d + L)).indicator (fun _ ↦ K0) w =
      K0 * ∫ w in d..d + L, f w := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun w hw ↦ ?_)
    rw [uIoc_of_le hdL] at hw
    simp [hw, mul_comm]
  rw [z1, z2, z3]
  ring

end allElements

/-! ### Value comparisons with a prescribed presence pattern -/

section comparison

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- 13.13 paragraphs 4, 5 and 8, 13.14 (H2), 13.18 (P2)–(P8), 13.19 (VF7), 13.20 (MX2): a value
comparison of instance I at horizon a. Its value bank solves III exactly with the innovations
removed; every other coordinate of its path (activities, traces, relations, hence presences and
their rates) is prescribed by the comparison, and its input is a declared schedule. -/
structure ValueComparison (I : EquationInstance N n T Λ J) (a : T) where
  path : ℝ → MindState (Fin N) n T Λ
  input : ℝ → Fin N → ℝ
  mode : ℝ → Fin N → ℝ
  value_integrable : ∀ t, 0 ≤ t → ∀ i b, IntervalIntegrable
    (fun w ↦ assembledDrift I.drift (input w) (mode w) (path w) (.inr (.inr (.inl (i, b, a)))))
    volume 0 t
  value : ∀ t, 0 ≤ t → ∀ i b, mindValue (path t) i b a = mindValue (path 0) i b a +
    ∫ w in (0:ℝ)..t, assembledDrift I.drift (input w) (mode w) (path w)
      (.inr (.inr (.inl (i, b, a))))

namespace ValueComparison

variable {I : EquationInstance N n T Λ J} {a : T}

/-- The comparison's forecast Π_b=Σ_jF_jv_jb(a) along a fixed pattern F. -/
def forecast (C : ValueComparison I a) (F : Fin N → ℝ) (b : Fin n) (w : ℝ) : ℝ :=
  ∑ j, F j * mindValue (C.path w) j b a

theorem value_continuousOn (C : ValueComparison I a) {t : ℝ} (ht : 0 ≤ t) (i : Fin N)
    (b : Fin n) : ContinuousOn (fun w ↦ mindValue (C.path w) i b a) (Icc 0 t) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (C.value_integrable t ht i b)
    left_mem_uIcc
  rw [uIcc_of_le ht] at h
  exact (continuousOn_const.add h).congr fun w hw ↦ C.value w hw.1 i b

theorem forecast_continuousOn (C : ValueComparison I a) {t : ℝ} (ht : 0 ≤ t)
    (F : Fin N → ℝ) (b : Fin n) : ContinuousOn (C.forecast F b) (Icc 0 t) :=
  continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (C.value_continuousOn ht j b)

/-- 13.13 (9), (12), (20): a comparison whose presences are a fixed pattern F times a time profile
φ, with presence rates F times ψ, under the identity response. Every coordinate moves along F:
v_i(t)=v_i(0)+(F_i/Ω)(Π(t)−Π(0)), Ω=ΣF_j², and the forecast Π=F^Tv solves the scalar linear equation
Π'=Ωηφ[K+(ψ−φ/τ)Π]: Π(t)=e^{∫_0^tΩηφ(ψ−φ/τ)}(Π(0)+∫_0^te^{−∫_0^sΩηφ(ψ−φ/τ)}ΩηφK), K the delivered
rate of element b. -/
theorem profile (C : ValueComparison I a) (hk : ∀ z, I.response z = z) (F : Fin N → ℝ)
    (φ ψ : ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ) (b : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (hC : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j * φ w)
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = F j * ψ w)
    (hΩ : ∑ j, F j ^ 2 ≠ 0)
    (hK : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t) :
    (∀ i, mindValue (C.path t) i b a = mindValue (C.path 0) i b a +
      F i / (∑ j, F j ^ 2) * (C.forecast F b t - C.forecast F b 0)) ∧
    C.forecast F b t = Real.exp (-∫ w in (0:ℝ)..t,
      -((∑ j, F j ^ 2) * I.η b * φ w * (ψ w - φ w / I.τ a))) * (C.forecast F b 0 +
      ∫ s in (0:ℝ)..t, Real.exp (∫ w in (0:ℝ)..s,
        -((∑ j, F j ^ 2) * I.η b * φ w * (ψ w - φ w / I.τ a))) *
        ((∑ j, F j ^ 2) * I.η b * φ s * I.drift.reward (C.input s) b)) := by
  set Ω := ∑ j, F j ^ 2 with hΩdef
  set μ := fun w ↦ -(Ω * I.η b * φ w * (ψ w - φ w / I.τ a)) with hμdef
  set P := C.forecast F b
  set K := fun w ↦ I.drift.reward (C.input w) b
  set g := fun w ↦ φ w * I.η b * (K w + (ψ w - φ w / I.τ a) * P w)
  -- every value drift on [0,t] is F_i g
  have hdrift : ∀ w ∈ Icc 0 t, ∀ i, assembledDrift I.drift (C.input w) (C.mode w) (C.path w)
      (.inr (.inr (.inl (i, b, a)))) = F i * g w := by
    intro w hw i
    rw [valueDrift_eq]
    change I.presence _ * I.η b * I.response _ b = _
    rw [hk, hC w hw i]
    have hres : assembledResidual I.drift (C.input w) (C.path w) a b =
        K w + (ψ w - φ w / I.τ a) * P w := by
      simp only [assembledResidual, K, P, forecast, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hD w hw j]
      change (F j * ψ w - I.presence (mindTrace (C.path w) j) / I.τ a) * _ = _
      rw [hC w hw j]
      ring
    rw [hres]
    simp only [g]
    ring
  have hPc := C.forecast_continuousOn ht F b
  have hgi : IntervalIntegrable g volume 0 t := by
    have h1 : IntervalIntegrable (fun w ↦ φ w * I.η b * K w) volume 0 t :=
      (hK.continuousOn_mul ((hφ.mul continuous_const).continuousOn))
    have h2 : IntervalIntegrable (fun w ↦ φ w * I.η b * ((ψ w - φ w / I.τ a) * P w)) volume 0 t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht]
        exact ((hφ.mul continuous_const).continuousOn).mul
          ((hψ.sub (hφ.div_const _)).continuousOn.mul hPc))
    exact (h1.add h2).congr fun w _ ↦ by simp only [g]; ring
  have hsub : ∀ s ∈ Icc 0 t, IntervalIntegrable g volume 0 s := fun s hs ↦
    hgi.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hs.2)
  have hval : ∀ s ∈ Icc 0 t, ∀ i, mindValue (C.path s) i b a =
      mindValue (C.path 0) i b a + F i * ∫ w in (0:ℝ)..s, g w := by
    intro s hs i
    rw [C.value s hs.1 i b, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [uIcc_of_le hs.1] at hw
    exact hdrift w ⟨hw.1, hw.2.trans hs.2⟩ i
  have hP : ∀ s ∈ Icc 0 t, P s = P 0 + Ω * ∫ w in (0:ℝ)..s, g w := by
    intro s hs
    simp only [P, forecast, hval s hs, mul_add, Finset.sum_add_distrib, Ω, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hΩ' : Ω ≠ 0 := hΩ
    rw [hval t ⟨ht, le_rfl⟩ i, hP t ⟨ht, le_rfl⟩, add_sub_cancel_left]
    field_simp
  · apply segment_linear ht P μ (fun w ↦ Ω * I.η b * φ w * K w) hPc
    · exact (show Continuous μ by simp only [μ]; fun_prop).intervalIntegrable _ _
    · exact hK.continuousOn_mul (show Continuous (fun w ↦ Ω * I.η b * φ w) by fun_prop).continuousOn
    · intro s hs
      rw [hP s hs, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      simp only [g, μ, K]
      ring

/-- 13.13 (9): the held-presence comparison (presences held at F, rates zero, identity response):
v_i(t)=v_i(0)+(F_i/Ω)(Π(t)−Π(0)) and Π(t)=e^{−γt}Π(0)+η_bΩ∫_0^te^{−γ(t−w)}K(w)dw, γ=η_bΩ/τ, for any
integrable delivery schedule K of element b. -/
theorem held (C : ValueComparison I a) (hk : ∀ z, I.response z = z) (F : Fin N → ℝ) (b : Fin n)
    {t : ℝ} (ht : 0 ≤ t) (hC : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hΩ : ∑ j, F j ^ 2 ≠ 0)
    (hK : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t) :
    let Ω := ∑ j, F j ^ 2
    let γ := I.η b * Ω / I.τ a
    (∀ i, mindValue (C.path t) i b a =
      mindValue (C.path 0) i b a + F i / Ω * (C.forecast F b t - C.forecast F b 0)) ∧
    C.forecast F b t = Real.exp (-γ * t) * C.forecast F b 0 +
      I.η b * Ω * ∫ w in (0:ℝ)..t, Real.exp (-γ * (t - w)) * I.drift.reward (C.input w) b := by
  intro Ω γ
  obtain ⟨h1, h2⟩ := C.profile hk F (fun _ ↦ 1) (fun _ ↦ 0) continuous_const continuous_const b ht
    (fun w hw j ↦ by rw [hC w hw j, mul_one]) (fun w hw j ↦ by rw [hD w hw j, mul_zero]) hΩ hK
  refine ⟨h1, ?_⟩
  have hμ : ∀ s, (∫ w in (0:ℝ)..s, -((∑ j, F j ^ 2) * I.η b * 1 * (0 - 1 / I.τ a))) = γ * s := by
    intro s
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, γ, Ω]
    ring
  rw [h2, hμ t]
  simp_rw [hμ]
  rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  · ring_nf
  · refine intervalIntegral.integral_congr fun w _ ↦ ?_
    simp only [Ω]
    rw [show -γ * (t - w) = -(γ * t) + γ * w by ring, Real.exp_add]
    ring

/-- 13.13 (12): the fading-presence comparison (presences Fe^{−λw}, rates −λFe^{−λw}, identity
response) from a zero entering bank: v_i(t)=η_bF_ie^{χe^{−2λt}}∫_0^te^{−λw−χe^{−2λw}}K(w)dw,
χ=η_b(λ+1/τ)Ω/(2λ), the correction after the delivery retained. -/
theorem fading (C : ValueComparison I a) (hk : ∀ z, I.response z = z) (F : Fin N → ℝ) (b : Fin n)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    (hC : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j * Real.exp (-lam * w))
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j =
      F j * (-lam * Real.exp (-lam * w)))
    (hΩ : ∑ j, F j ^ 2 ≠ 0) (hzero : ∀ j, mindValue (C.path 0) j b a = 0)
    (hK : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t) :
    let Ω := ∑ j, F j ^ 2
    let χ := I.η b * (lam + 1 / I.τ a) * Ω / (2 * lam)
    ∀ i, mindValue (C.path t) i b a = I.η b * F i * Real.exp (χ * Real.exp (-2 * lam * t)) *
      ∫ w in (0:ℝ)..t, Real.exp (-lam * w - χ * Real.exp (-2 * lam * w)) *
        I.drift.reward (C.input w) b := by
  intro Ω χ i
  have hφ : Continuous (fun w : ℝ ↦ Real.exp (-lam * w)) := by fun_prop
  have hψ : Continuous (fun w : ℝ ↦ -lam * Real.exp (-lam * w)) := by fun_prop
  obtain ⟨h1, h2⟩ := C.profile hk F (fun w ↦ Real.exp (-lam * w))
    (fun w ↦ -lam * Real.exp (-lam * w)) hφ hψ b ht hC hD hΩ hK
  have hΩ' : Ω ≠ 0 := hΩ
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hP0 : C.forecast F b 0 = 0 := by simp [forecast, hzero]
  -- the integrating exponent ∫_0^s μ = χ(1−e^{−2λs})
  have hμ : ∀ s, (∫ w in (0:ℝ)..s, -((∑ j, F j ^ 2) * I.η b * Real.exp (-lam * w) *
      (-lam * Real.exp (-lam * w) - Real.exp (-lam * w) / I.τ a))) =
      χ * (1 - Real.exp (-2 * lam * s)) := by
    intro s
    have hder : ∀ x ∈ uIcc 0 s, HasDerivAt (fun w ↦ -(χ * Real.exp (-2 * lam * w)))
        (-((∑ j, F j ^ 2) * I.η b * Real.exp (-lam * x) *
          (-lam * Real.exp (-lam * x) - Real.exp (-lam * x) / I.τ a))) x := by
      intro x _
      have h0 : HasDerivAt (fun w : ℝ ↦ -2 * lam * w) (-2 * lam) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 * lam)
      have h3 := (h0.exp.const_mul χ).neg
      convert h3 using 1
      simp only [χ, Ω]
      rw [show -2 * lam * x = -lam * x + -lam * x by ring, Real.exp_add]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous (fun w : ℝ ↦ -((∑ j, F j ^ 2) * I.η b * Real.exp (-lam * w) *
        (-lam * Real.exp (-lam * w) - Real.exp (-lam * w) / I.τ a)))).intervalIntegrable _ _)]
    simp
    ring
  rw [h1 i, hzero i, h2, hP0, hμ t]
  simp_rw [hμ]
  simp only [zero_add, sub_zero]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ ↦ ?_
  rw [show -(χ * (1 - Real.exp (-2 * lam * t))) = -χ + χ * Real.exp (-2 * lam * t) by ring,
    show χ * (1 - Real.exp (-2 * lam * w)) = χ + -(χ * Real.exp (-2 * lam * w)) by ring,
    show -lam * w - χ * Real.exp (-2 * lam * w) =
      -lam * w + -(χ * Real.exp (-2 * lam * w)) by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg]
  field_simp

/-- 13.13 (20): the rising-presence comparison (presences Fe^{χw}, rates χFe^{χw}, identity
response, no primary delivery): v_i(t)=v_i(0)+(F_i/Ω)[exp{η_bΩ(χ−1/τ)J_χ(t)}−1]F^Tv(0), with
J_χ(t)=∫_0^te^{2χw}dw ((e^{2χt}−1)/(2χ), or t at χ=0). -/
theorem rising (C : ValueComparison I a) (hk : ∀ z, I.response z = z) (F : Fin N → ℝ) (b : Fin n)
    {χ t : ℝ} (ht : 0 ≤ t)
    (hC : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j * Real.exp (χ * w))
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j =
      F j * (χ * Real.exp (χ * w)))
    (hΩ : ∑ j, F j ^ 2 ≠ 0) (hK : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = 0) :
    let Ω := ∑ j, F j ^ 2
    ∀ i, mindValue (C.path t) i b a = mindValue (C.path 0) i b a + F i / Ω *
      (Real.exp (I.η b * Ω * (χ - 1 / I.τ a) * ∫ w in (0:ℝ)..t, Real.exp (2 * χ * w)) - 1) *
        C.forecast F b 0 := by
  intro Ω i
  have hKi : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t :=
    (intervalIntegrable_const (c := (0:ℝ))).congr (fun w hw ↦ by
      rw [uIoc_of_le ht] at hw; rw [hK w ⟨hw.1.le, hw.2⟩])
  obtain ⟨h1, h2⟩ := C.profile hk F (fun w ↦ Real.exp (χ * w)) (fun w ↦ χ * Real.exp (χ * w))
    (by fun_prop) (by fun_prop) b ht hC hD hΩ hKi
  have hzero : (∫ s in (0:ℝ)..t, Real.exp (∫ w in (0:ℝ)..s,
      -((∑ j, F j ^ 2) * I.η b * Real.exp (χ * w) *
      (χ * Real.exp (χ * w) - Real.exp (χ * w) / I.τ a))) *
        ((∑ j, F j ^ 2) * I.η b * Real.exp (χ * s) * I.drift.reward (C.input s) b)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp only [hK s hs, mul_zero])]
    simp
  have hexp : (-∫ w in (0:ℝ)..t, -((∑ j, F j ^ 2) * I.η b * Real.exp (χ * w) *
      (χ * Real.exp (χ * w) - Real.exp (χ * w) / I.τ a))) =
      I.η b * Ω * (χ - 1 / I.τ a) * ∫ w in (0:ℝ)..t, Real.exp (2 * χ * w) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    simp only [neg_neg]
    rw [show 2 * χ * w = χ * w + χ * w by ring, Real.exp_add]
    ring
  rw [h1 i, h2, hzero, add_zero, hexp]
  ring

end ValueComparison

end comparison

end
end MindFormal
