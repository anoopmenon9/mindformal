import MindFormal.Example.Coholding.CH1.HeldClocks
import MindFormal.Example.Coholding.CH1.MovingDose
set_option linter.style.header false

/-! CH1.5--8 from complete II and III in the explicitly held writing comparison.
Input and attention feedback are prescribed parameters of this comparison. All incoming
links learn from zero, every value contributor is retained, and gain is evaluated
on the original assembled residual. This does not assert native I/IV/V holds. -/

namespace MindFormal.CoholdingCH1
noncomputable section
open Set
open scoped BigOperators

/-- The section 4 comparison's granted holds and original writer equations.
`h_presence_rate` spells out zero derivative in the fixed-presence hold, as in
the existing ValueComparison held contract. No row profile, residual solution,
gain primitive, crossing event or time is a field. Attention is held; the
received stream may vary while primary delivery, receiver drive and the complete
cutoff obey their named holds. No native event or feedback solution is presumed. -/
structure HeldWriterComparison {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype Λ] (d : MindDriftData C n T Λ) (H : ℝ) (i : C) where
  state : ℝ → MindState C n T Λ
  input : ℝ → C → ℝ
  focus : C → ℝ
  delivery : Fin n → ℝ
  activity : C → ℝ
  presence : C → ℝ
  drive : ℝ
  h_activity : ∀ t ∈ Icc 0 H, mindActivity (state t) = activity
  h_presence : ∀ t ∈ Icc 0 H, ∀ k, d.presence (mindTrace (state t) k) = presence k
  h_presence_rate : ∀ t ∈ Icc 0 H, ∀ k, assembledPresenceRate d (state t) k = 0
  h_drive : ∀ t ∈ Icc 0 H, d.drive (input t i) (focus i) (mindValue (state t) i) = drive
  h_delivery : ∀ t ∈ Icc 0 H, d.reward (input t) = delivery
  zero_row : ∀ j, mindRelation (state 0) i j = 0
  equationII : ∀ j t, t ∈ Icc 0 H → HasDerivWithinAt
    (fun z => mindRelation (state z) i j)
    (assembledDrift d (input t) focus (state t) (.inl (i, j))) (Icc 0 H) t
  equationIII : ∀ k b a t, t ∈ Icc 0 H → HasDerivWithinAt
    (fun z => mindValue (state z) k b a)
    (assembledDrift d (input t) focus (state t) (.inr (.inr (.inl (k, b, a)))))
      (Icc 0 H) t

namespace HeldWriterComparison
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]
  {d : MindDriftData C n T Λ} {H : ℝ} {i : C}

def damping (A : HeldWriterComparison d H i) : ℝ :=
  rowDamping d.β (A.activity i) A.presence A.activity

def limit (A : HeldWriterComparison d H i) (j : C) : ℝ :=
  rowBalance d.β (A.activity i) A.drive A.presence A.activity j

def valueRate (A : HeldWriterComparison d H i) (b : Fin n) (a : T) : ℝ :=
  d.η b / d.τ a * ∑ k, A.presence k ^ 2

def initialError (A : HeldWriterComparison d H i) (b : Fin n) (a : T) : ℝ :=
  A.delivery b - (∑ k, A.presence k * mindValue (A.state 0) k b a) / d.τ a

theorem residual_eq (A : HeldWriterComparison d H i) {t : ℝ} (ht : t ∈ Icc 0 H)
    (b : Fin n) (a : T) :
    assembledResidual d (A.input t) (A.state t) a b =
      A.delivery b - (∑ k, A.presence k * mindValue (A.state t) k b a) / d.τ a := by
  simp only [assembledResidual, A.h_delivery t ht, A.h_presence_rate t ht, A.h_presence t ht,
    zero_sub, neg_mul, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- CH1.6 for any selected element and horizon, each at its own rate.
The residual and the value solution are derived from the original full III. -/
theorem values (A : HeldWriterComparison d H i)
    (hk : ∀ z, d.response z = z) (b : Fin n) (a : T)
    (hγ : A.valueRate b a ≠ 0) :
    (∀ t ∈ Icc 0 H, assembledResidual d (A.input t) (A.state t) a b =
      A.initialError b a * Real.exp (-A.valueRate b a * t)) ∧
    (∀ t ∈ Icc 0 H, ∀ k, mindValue (A.state t) k b a =
      mindValue (A.state 0) k b a + d.η b * A.presence k * A.initialError b a /
        A.valueRate b a * (1 - Real.exp (-A.valueRate b a * t))) := by
  have hv : ∀ k t, t ∈ Icc 0 H → HasDerivWithinAt
      (fun z => mindValue (A.state z) k b a)
      (d.η b * A.presence k *
        (A.delivery b - (∑ l, A.presence l * mindValue (A.state t) l b a) /
          d.τ a)) (Icc 0 H) t := by
    intro k t ht
    have hh := A.equationIII k b a t ht
    change HasDerivWithinAt _ (d.presence (mindTrace (A.state t) k) * d.η b *
      d.response (assembledResidual d (A.input t) (A.state t) a) b) (Icc 0 H) t at hh
    rw [A.h_presence t ht k, hk, A.residual_eq ht b a] at hh
    convert hh using 1; ring
  obtain ⟨hδ, hvalues⟩ := held_delivery_solution hγ hv
  refine ⟨fun t ht => ?_, hvalues⟩
  rw [A.residual_eq ht b a]
  exact hδ t ht

theorem row (A : HeldWriterComparison d H i) (D : ℝ → ℝ)
    (hd : A.damping ≠ 0) (hD0 : D 0 = 0)
    (hD : ∀ t ∈ Icc 0 H, HasDerivWithinAt D
      (d.gain (fun a b => |assembledResidual d (A.input t) (A.state t) a b|)) (Icc 0 H) t) :
    ∀ t ∈ Icc 0 H, ∀ j,
      mindRelation (A.state t) i j = heldLink (A.limit j) A.damping (D t) := by
  exact original_held_row_solution d A.input (fun _ => A.focus) A.state i
    A.presence A.activity A.drive H D hd hD0 A.zero_row
    A.h_activity A.h_presence A.h_drive hD A.equationII

/-- CH1.8: the complete incoming-row solution and all strict/equality clock
tests. They apply only while the named comparison holds. -/
theorem constant_clock (A : HeldWriterComparison d H i) (j : C) (base cutoff : ℝ)
    (hb : 0 < base) (hd : 0 < A.damping) (hL : 0 < A.limit j) (hχ : 0 < cutoff)
    (hgain : ∀ z, (0 : T → Fin n → ℝ) ≤ z → d.gain z = base) :
    (∀ t ∈ Icc 0 H, ∀ k,
      mindRelation (A.state t) i k = heldLink (A.limit k) A.damping (base * t)) ∧
    (A.limit j ≤ cutoff → ∀ t ∈ Icc 0 H, mindRelation (A.state t) i j < cutoff) ∧
    (cutoff < A.limit j →
      0 < fixedHelpTime (A.limit j) A.damping cutoff base ∧
      ∀ t ∈ Icc 0 H,
        (mindRelation (A.state t) i j < cutoff ↔
          t < fixedHelpTime (A.limit j) A.damping cutoff base) ∧
        (mindRelation (A.state t) i j = cutoff ↔
          t = fixedHelpTime (A.limit j) A.damping cutoff base) ∧
        (cutoff < mindRelation (A.state t) i j ↔
          fixedHelpTime (A.limit j) A.damping cutoff base < t)) := by
  have hD : ∀ t ∈ Icc 0 H, HasDerivWithinAt (fun t => base * t)
      (d.gain (fun a b => |assembledResidual d (A.input t) (A.state t) a b|)) (Icc 0 H) t := by
    intro t _
    rw [hgain _ (fun a b => abs_nonneg _)]
    simpa using ((hasDerivAt_id t).const_mul base).hasDerivWithinAt
  have hw := A.row (fun t => base * t) hd.ne' (by simp) hD
  refine ⟨hw, ?_, ?_⟩
  · intro hbad t ht
    rw [hw t ht j]
    exact heldLink_no_finite_help hL hbad _
  · intro hgood
    obtain ⟨hpos, hclock⟩ := fixedHelpTime_exact hχ hgood hd hb
    refine ⟨hpos, fun t ht => ?_⟩
    rw [hw t ht j]
    exact hclock t

end HeldWriterComparison

namespace HeldWriterComparison
variable {C Λ : Type*} [Fintype C] [Fintype Λ]
  {d : MindDriftData C 1 Unit Λ} {H : ℝ} {i : C}

/-- The gain is computed from the original complete residual, using III's
derived decay. Its initial absolute error and rate are not proposed trajectories. -/
theorem moving_gain (A : HeldWriterComparison d H i) (base : ℝ)
    (hk : ∀ z, d.response z = z) (hγ : A.valueRate 0 () ≠ 0)
    (hgain : ∀ z, (0 : Unit → Fin 1 → ℝ) ≤ z →
      d.gain z = base * (1 + z () 0 / (1 + z () 0)))
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    d.gain (fun a b => |assembledResidual d (A.input t) (A.state t) a b|) =
      deliveryGain base |A.initialError 0 ()| (A.valueRate 0 ()) t := by
  rw [hgain _ (fun a b => abs_nonneg _), (A.values hk 0 () hγ).1 t ht]
  simp only [abs_mul, abs_of_pos (Real.exp_pos _), deliveryGain]

/-- CH1.7: exact complete row, integrated changing gain and inverted crossing
clock from the specified TD dynamics. Equality is first; strict help is later.
At or above the limiting link the cutoff is never reached on a finite window. -/
theorem moving_clock (A : HeldWriterComparison d H i) (j : C) (base cutoff : ℝ)
    (hb : 0 < base) (hd : 0 < A.damping) (hL : 0 < A.limit j) (hχ : 0 < cutoff)
    (hk : ∀ z, d.response z = z) (hγ : 0 < A.valueRate 0 ())
    (hgain : ∀ z, (0 : Unit → Fin 1 → ℝ) ≤ z →
      d.gain z = base * (1 + z () 0 / (1 + z () 0))) :
    (∀ t ∈ Icc 0 H,
      assembledResidual d (A.input t) (A.state t) () 0 =
        A.initialError 0 () * Real.exp (-A.valueRate 0 () * t)) ∧
    (∀ t ∈ Icc 0 H, d.gain (fun a b => |assembledResidual d (A.input t) (A.state t) a b|) =
      deliveryGain base |A.initialError 0 ()| (A.valueRate 0 ()) t) ∧
    (∀ t ∈ Icc 0 H, ∀ k, mindRelation (A.state t) i k =
      heldLink (A.limit k) A.damping
        (deliveryDose base |A.initialError 0 ()| (A.valueRate 0 ()) t)) ∧
    (A.limit j ≤ cutoff → ∀ t ∈ Icc 0 H, mindRelation (A.state t) i j < cutoff) ∧
    (cutoff < A.limit j →
      0 < movingHelpTime base |A.initialError 0 ()| (A.valueRate 0 ())
        (helpDose (A.limit j) A.damping cutoff) ∧
      ∀ t ∈ Icc 0 H,
        (mindRelation (A.state t) i j < cutoff ↔
          t < movingHelpTime base |A.initialError 0 ()| (A.valueRate 0 ())
            (helpDose (A.limit j) A.damping cutoff)) ∧
        (mindRelation (A.state t) i j = cutoff ↔
          t = movingHelpTime base |A.initialError 0 ()| (A.valueRate 0 ())
            (helpDose (A.limit j) A.damping cutoff)) ∧
        (cutoff < mindRelation (A.state t) i j ↔
          movingHelpTime base |A.initialError 0 ()| (A.valueRate 0 ())
            (helpDose (A.limit j) A.damping cutoff) < t)) := by
  have hg (t : ℝ) (ht : t ∈ Icc 0 H) := A.moving_gain base hk hγ.ne' hgain ht
  have hD : ∀ t ∈ Icc 0 H,
      HasDerivWithinAt (deliveryDose base |A.initialError 0 ()| (A.valueRate 0 ()))
        (d.gain (fun a b => |assembledResidual d (A.input t) (A.state t) a b|)) (Icc 0 H) t := by
    intro t ht
    rw [hg t ht]
    exact (deliveryDose_deriv (abs_nonneg _) hγ.ne' t).hasDerivWithinAt
  have hw := A.row _ hd.ne' (deliveryDose_zero _ _ _) hD
  refine ⟨(A.values hk 0 () hγ.ne').1, hg, hw, ?_, ?_⟩
  · intro hbad t ht
    rw [hw t ht j]
    exact heldLink_no_finite_help hL hbad _
  · intro hgood
    have he := movingHelpTime_exact hb (abs_nonneg (A.initialError 0 ())) hγ
      (helpDose_pos hχ hgood hd)
    refine ⟨he.1, fun t ht => ?_⟩
    rw [hw t ht j]
    have hc := heldLink_cutoff_iff hχ hgood hd
      (deliveryDose base |A.initialError 0 ()| (A.valueRate 0 ()) t)
    exact ⟨hc.1.trans (he.2 t).1, hc.2.1.trans (he.2 t).2.1,
      hc.2.2.trans (he.2 t).2.2⟩

end HeldWriterComparison
end
end MindFormal.CoholdingCH1
