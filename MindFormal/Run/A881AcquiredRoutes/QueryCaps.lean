import MindFormal.Equations.A881AcquiredRoutes.QueryBounds
import MindFormal.Run.CountableContinuationRepair.SharpNative
set_option linter.style.header false

/-! R5 removes the relation stop using only activity and relation budgets.
There is no cap, event or suppressed innovation on the value coordinates. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory CountableContinuationRepair

variable {N n : ℕ} {T : Type*} [Fintype T]

def queryBankError (F : FormationPlan N n T) (H X E K εW bW : ℝ) : ℝ :=
  εW + F.m * H * queryWriterBound (N := N) F.β X E K + bW

/-- Every full row stays inside the strict artificial cap. The complete
original native path supplies the integral equations, reflection and D4;
only the printed x/W innovation budgets are used. -/
theorem native_query_caps (F : FormationPlan N n T) (P : SharpPath N n T Unit)
    (hd : P.data = F.data) (G : Fin N → Fin N → ℝ)
    {H X E K εW bx bW : ℝ} (hX : 0 ≤ X) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (hbx : 0 ≤ bx)
    (hentry : ∀ i j, |mindRelation (P.state 0) i j - G i j| ≤ εW)
    (hr0 : ∀ i, mindTrace (P.state 0) i () ≤ X)
    (he : ∀ t ∈ Icc 0 H, ∀ i, |P.input t i + F.d * P.pulse t i| ≤ E)
    (hξx : ∀ t ∈ Icc 0 H, ∀ i, |P.driver t.toNNReal (.inr (.inl i))| ≤ bx)
    (hξW : ∀ t ∈ Icc 0 H, ∀ i j, |P.driver t.toNNReal (.inl (i, j))| ≤ bW)
    (hcapW : ∀ i j, |G i j| + queryBankError F H X E K εW bW < K)
    (hcapx : ∀ i, max (mindActivity (P.state 0) i) (1 - P.data.activity.g) + 4 * bx < X) :
    ∀ t ∈ Icc 0 H,
      (∀ i, mindActivity (P.state t) i < X) ∧
      (∀ i, mindTrace (P.state t) i () ≤ X) ∧
      (∀ i j, |mindRelation (P.state t) i j| < K) ∧
      (∀ i j, |mindRelation (P.state t) i j - G i j| ≤
        queryBankError F H X E K εW bW) := by
  let KW := F.m * queryWriterBound (N := N) F.β X E K
  have hKW : 0 ≤ KW := by
    dsimp [KW, queryWriterBound]
    exact mul_nonneg F.gain_positive.le (add_nonneg
      (mul_nonneg (mul_nonneg (sub_pos.mpr F.beta_lt_one).le hX)
        (add_nonneg hE (by positivity)))
      (mul_nonneg (mul_nonneg F.beta_positive.le hX) (add_nonneg hX hK)))
  have hact (t) (ht : t ∈ Icc 0 H) (i) : mindActivity (P.state t) i < X := by
    have hh := P.activity_near_targetConv i (fun s hs => hξx s hs i) t ht
    have hm := P.targetConv_le i ht.1
    have hc := hcapx i
    linarith [(abs_le.mp hh).2]
  have htr (t) (ht : t ∈ Icc 0 H) (i) : mindTrace (P.state t) i () ≤ X :=
    P.trace_le ht.1 le_rfl (fun j _ => hr0 j)
      (fun s hs j => (hact s ⟨hs.1, hs.2.trans ht.2⟩ j).le) i ()
  have hdrift (t) (ht : t ∈ Icc 0 H)
      (hW : ∀ i j, |mindRelation (P.state t) i j| ≤ K) (i j) :
      |assembledDrift P.data (P.input t) (P.pulse t) (P.state t) (.inl (i, j))| ≤ KW := by
    rw [hd]
    exact F.relation_drift_bound _ _ _ hX hK
      (fun i => by rw [abs_of_nonneg ((P.physical t).1 i)]; exact (hact t ht i).le)
      (fun i => by rw [abs_of_nonneg ((P.physical t).2 i ())]; exact htr t ht i)
      hW (he t ht) i j
  let Bad : Set ℝ := Icc 0 H ∩ ⋃ i, ⋃ j, {t | K ≤ |mindRelation (P.state t) i j|}
  have hclosed : IsClosed Bad := by
    refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun j => ?_)
    change IsClosed {t | K ≤ |P.state t (.inl (i, j))|}
    exact isClosed_le continuous_const (by fun_prop)
  have hempty : Bad = ∅ := by
    by_contra hne
    have hn := Set.nonempty_iff_ne_empty.mpr hne
    have hbdd : BddBelow Bad := ⟨0, fun _ ht => ht.1.1⟩
    let τ := sInf Bad
    have hτ : τ ∈ Bad := hclosed.csInf_mem hn hbdd
    have hbefore (t) (ht : t ∈ Ioo 0 τ) (i j) : |mindRelation (P.state t) i j| ≤ K := by
      by_contra hh
      have hm : t ∈ Bad := ⟨⟨ht.1.le, ht.2.le.trans hτ.1.2⟩,
        Set.mem_iUnion₂.mpr ⟨i, j, (not_le.mp hh).le⟩⟩
      exact (not_le.mpr ht.2) (csInf_le hbdd hm)
    obtain ⟨i, j, hij⟩ := Set.mem_iUnion₂.mp hτ.2
    change K ≤ |mindRelation (P.state τ) i j| at hij
    have hm := P.coord_bound (.inl (i, j)) rfl hτ.1.1
      (fun t ht => hdrift t ⟨ht.1.le, ht.2.le.trans hτ.1.2⟩ (hbefore t ht) i j)
    have hnW := hξW τ hτ.1 i j
    have hent := hentry i j
    have hsum := abs_sub_le (mindRelation (P.state τ) i j)
      (mindRelation (P.state 0) i j) (G i j)
    have htri : |mindRelation (P.state τ) i j| ≤
        |mindRelation (P.state τ) i j - G i j| + |G i j| := by
      simpa using abs_add_le (mindRelation (P.state τ) i j - G i j) (G i j)
    have htime := mul_le_mul_of_nonneg_left hτ.1.2 hKW
    have hc := hcapW i j
    dsimp [queryBankError] at hc
    change |mindRelation (P.state τ) i j - mindRelation (P.state 0) i j| ≤ _ at hm
    dsimp [KW] at htime hm
    nlinarith
  have hW (t) (ht : t ∈ Icc 0 H) (i j) : |mindRelation (P.state t) i j| < K := by
    by_contra hh
    have hm : t ∈ Bad := ⟨ht, Set.mem_iUnion₂.mpr ⟨i, j, not_lt.mp hh⟩⟩
    rw [hempty] at hm
    exact hm
  intro t ht
  refine ⟨hact t ht, htr t ht, hW t ht, fun i j => ?_⟩
  have hm := P.coord_bound (.inl (i, j)) rfl ht.1
    (fun s hs => hdrift s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      (fun i j => (hW s ⟨hs.1.le, hs.2.le.trans ht.2⟩ i j).le) i j)
  have hnW := hξW t ht i j
  have hent := hentry i j
  have hsum := abs_sub_le (mindRelation (P.state t) i j)
    (mindRelation (P.state 0) i j) (G i j)
  have htime := mul_le_mul_of_nonneg_left ht.2 hKW
  dsimp [queryBankError]
  change |mindRelation (P.state t) i j - mindRelation (P.state 0) i j| ≤ _ at hm
  dsimp [KW] at htime hm
  nlinarith

end
end MindFormal.A881AcquiredRoutes
