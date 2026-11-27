import MindTag
import MindFormal.Run.A641Awareness.Probe
import MindFormal.Run.A641Awareness.CompleteProjection

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

namespace JointProbe
variable (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

def stored (H : ℝ≥0) (ω : Ω) (a : A) : Fin (N a) → Fin (N a) → ℝ :=
  mindRelation (E.observed.path a H ω)

def bound {D : A → Type*} [∀ a,Fintype (D a)]
    (b : (a:A) → D a → Fin (N a) → ℝ) (H : ℝ≥0)
    (allowance : (a:A) → Fin (N a) → D a → ℝ) (ω : Ω) (a : A) (i : Fin (N a)) : ℝ :=
  doseRetention (loss E a ω i) H * ‖CompleteProjected.vector E a ω i (b a) 0‖+
    forcingBill (loss E a ω i) (CompleteProjected.vectorForcing E a ω i (b a)) H+
      2*Real.sqrt (∑ d,allowance a i d^2)

/-- The stored relation bill, actual native probe comparison, and all
requested carrier exclusions hold on one constructed finite event. The frame
identity is the deterministic orthonormal-coordinate identity for every row;
it does not supply a retained contrast or a successful read. -/
@[clause "23.10" 36]
theorem result_23_10_36_L645
    (P Q : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none)
    (same : ∀ a,Q.observed.member a=P.observed.member a)
    (hpl : ∀ a i,(P.normal.range a).lower (.inr (.inl i))=some 0)
    (hpu : ∀ a i,(P.normal.range a).upper (.inr (.inl i))=none)
    (hql : ∀ a i,(Q.normal.range a).lower (.inr (.inl i))=some 0)
    (hqu : ∀ a i,(Q.normal.range a).upper (.inr (.inl i))=none)
    (S : (a:A) → Submodule ℝ (EuclideanSpace ℝ (Fin (N a))))
    {D : A → Type*} [∀ a,Fintype (D a)]
    (b : (a:A) → D a → Fin (N a) → ℝ)
    (frame : ∀ a (w : Fin (N a) → ℝ),
      ‖(S a)ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 w)‖=
        ‖WithLp.toLp 2 (fun d ↦ ∑ j,b a d j*w j)‖)
    (R : (a:A) → Finset (Fin (N a)))
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (allowance cap : (a:A) → Fin (N a) → D a → ℝ)
    (ha : ∀ a i d,0<allowance a i d) (hcap : ∀ a i d,0≤cap a i d)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1-ε≤μ.real enclosure)
    (hstop : ∀ ω∈enclosure,(H:WithTop ℝ≥0)≤τ ω)
    (hbracket : ∀ ω∈enclosure,∀ a i d,
      CountableScopeRepair.CompleteProjection.stoppedBracket E a
        (ProjectedHistory.rowFunctional i (b a d)) H τ ω≤ENNReal.ofReal (cap a i d))
    (Hp : ℝ≥0) (c : HorizonTime Hp) (Z d₀ L : A → ℝ)
    (hd₀ : ∀ a,0≤d₀ a)
    (other : Ω → (a:A) → Fin (N a) → ℝ) :
    ∃ good : Set Ω,MeasurableSet good ∧ good⊆enclosure ∧
      1-min 1 (ε+∑ p:(a:A)×(Fin (N a)×D a),
        CountableScopeRepair.rowPrice (allowance p.1 p.2.1 p.2.2)
          (cap p.1 p.2.1 p.2.2))≤μ.real good ∧
      ∀ ω∈good,∀ a,
        (∀ i,‖(S a)ᗮ.orthogonalProjectionOnto
          (WithLp.toLp 2 (stored E H ω a i))‖≤bound E b H allowance ω a i) ∧
        ∀ C : Probe.Conditions P Q a Hp c ω (S a) (R a)
            (stored E H ω a) (bound E b H allowance ω a) (other ω a)
            (Z a) (d₀ a) (L a),
          ∀ s : HorizonTime ((Hp:ℝ)-c),
            ‖fun i:R a ↦ (shiftPath c (Probe.activity P a Hp ω i)) s-
              (shiftPath c (Probe.activity Q a Hp ω i)) s‖≤
              d₀ a*Real.exp ((P.observed.member a).activity.ν*(L a-1)*s)+
                Probe.offset C.Lψ (P.observed.member a).activity.σ (Z a)
                  (bound E b H allowance ω a) (other ω a)*
                    probeFactor (P.observed.member a).activity.ν (L a) s ∧
            ∀ (α margin : ℝ),
              d₀ a*Real.exp ((P.observed.member a).activity.ν*(L a-1)*s)+
                Probe.offset C.Lψ (P.observed.member a).activity.σ (Z a)
                  (bound E b H allowance ω a) (other ω a)*
                    probeFactor (P.observed.member a).activity.ν (L a) s<2*margin →
              ∀ i:R a,¬(α+margin≤(shiftPath c (Probe.activity P a Hp ω i)) s ∧
                (shiftPath c (Probe.activity Q a Hp ω i)) s≤α-margin) := by
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨g,hgm,hge,hgp,hgb⟩ :=
    CompleteProjected.joint_bill E lower upper b H τ hτ allowance cap ha hcap
      enclosure hm he hstop hbracket
  have hn := ae_all_iff.mpr fun a ↦ Probe.native_comparison P Q a Hp c
    (same a) (hpl a) (hpu a) (hql a) (hqu a) (S a) (R a)
    (fun ω ↦ stored E H ω a) (fun ω ↦ bound E b H allowance ω a)
    (fun ω ↦ other ω a) (Z a) (d₀ a) (L a) (hd₀ a)
  obtain ⟨good,hgoodm,hgoodg,hgood,hgoodp⟩ := finite_certificate_event μ g hgm hgp
    (fun i:Fin 0 ↦ Fin.elim0 i) (fun i:Fin 0 ↦ Fin.elim0 i)
    (fun i ↦ Fin.elim0 i) hn
  refine ⟨good,hgoodm,hgoodg.trans hge,?_,?_⟩
  · simpa only [Fin.sum_univ_zero,add_zero,← min_assoc,min_self] using hgoodp
  · intro ω hω a
    have hK (i : Fin (N a)) :
        ‖(S a)ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 (stored E H ω a i))‖≤
          bound E b H allowance ω a i := by
      rw [frame]
      have hv := hgb ω (hgoodg hω) a i H le_rfl
      simpa only [CompleteProjected.vector,row,state,Real.toNNReal_coe,stored,bound] using hv
    refine ⟨hK,?_⟩
    intro C s
    have hs := (hgood ω hω).1 a C hK s
    refine ⟨hs,?_⟩
    intro α margin hmargin i hi
    have hi' : |(shiftPath c (Probe.activity P a Hp ω i)) s-
        (shiftPath c (Probe.activity Q a Hp ω i)) s|≤
        ‖fun i:R a ↦ (shiftPath c (Probe.activity P a Hp ω i)) s-
          (shiftPath c (Probe.activity Q a Hp ω i)) s‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm
        (fun i:R a ↦ (shiftPath c (Probe.activity P a Hp ω i)) s-
          (shiftPath c (Probe.activity Q a Hp ω i)) s) i
    have hlow := le_abs_self ((shiftPath c (Probe.activity P a Hp ω i)) s-
      (shiftPath c (Probe.activity Q a Hp ω i)) s)
    linarith [hi.1,hi.2]

end JointProbe
end
end MindFormal.A641Awareness

