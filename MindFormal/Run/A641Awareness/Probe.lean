import MindFormal.Run.A641Awareness.Activity
import MindFormal.Tools.PairedReflection
import MindFormal.Tools.ScalarRestart
import MindFormal.Equations.TargetLipschitz
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A641Awareness.Probe
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped BigOperators NNReal
/-- A vector in the projected subspace reads only the projected row. -/
theorem projected_inner_bound {N : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (W z : EuclideanSpace ℝ (Fin N)) (hz : z ∈ Sᗮ) {K Z : ℝ}
    (hK : ‖Sᗮ.orthogonalProjectionOnto W‖ ≤ K) (hZ : ‖z‖ ≤ Z) :
    |inner ℝ W z| ≤ K*Z := by
  let z' : Sᗮ := ⟨z,hz⟩
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z' W]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hK hZ (norm_nonneg _) ((norm_nonneg _).trans hK))

/-- PV20.1.8 implies the entry's complete target bound, including every pool
contributor. The receiver set is arbitrary; source support is unnecessary once
the complete raw-input bill is given. Thus the source/complement case is included. -/
theorem target_bound {N : ℕ} (σ g : ℝ) (hσ : 0<σ)
    (ψ : ℝ → ℝ) (hψnonneg : ∀ x,0≤ψ x) (I I' : Fin N → ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (R : Finset (Fin N))
    (xp xm : Fin N → ℝ) (W : Fin N → Fin N → ℝ) (K other : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N))
    {Z : ℝ} (hz : z ∈ Sᗮ) (hZ : ‖z‖ ≤ Z)
    (hK : ∀ j, ‖Sᗮ.orthogonalProjectionOnto (WithLp.toLp 2 (W j))‖ ≤ K j)
    (inputs : Set ℝ) (Lψ : ℝ≥0) (hψ : LipschitzOnWith Lψ ψ inputs)
    (hI : ∀ j, I j ∈ inputs ∧ I' j ∈ inputs)
    (hbill : ∀ j, |I j - I' j - inner ℝ (WithLp.toLp 2 (W j)) z -
      ∑ k : R, W j k * (xp k - xm k)| ≤ other j) :
    ∀ i, |normalizedTarget σ g (fun j ↦ ψ (I j)) i-normalizedTarget σ g (fun j ↦ ψ (I' j)) i| ≤
      (Lψ/σ)*(Z*∑ j, K j + ∑ j, other j) +
      ((Lψ/σ)*∑ j, ∑ k : R, |W j k|)*
        ‖fun k : R ↦ xp k - xm k‖ := by
  let d := ‖fun k : R ↦ xp k - xm k‖
  have hraw (j : Fin N) : |I j - I' j| ≤
      K j*Z + (∑ k : R, |W j k|)*d + other j := by
    have hzj := projected_inner_bound S (WithLp.toLp 2 (W j)) z hz (hK j) hZ
    have hfeed : |∑ k : R, W j k*(xp k - xm k)| ≤ (∑ k : R, |W j k|)*d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (by simpa only [Real.norm_eq_abs] using
        norm_le_pi_norm (fun k : R ↦ xp k - xm k) k)
    have hsplit : I j - I' j =
        (I j - I' j - inner ℝ (WithLp.toLp 2 (W j)) z -
          ∑ k : R, W j k*(xp k - xm k)) +
          inner ℝ (WithLp.toLp 2 (W j)) z + ∑ k : R, W j k*(xp k - xm k) := by ring
    calc
      _ ≤ |I j - I' j - inner ℝ (WithLp.toLp 2 (W j)) z -
          ∑ k : R, W j k*(xp k - xm k)| +
          |inner ℝ (WithLp.toLp 2 (W j)) z| + |∑ k : R, W j k*(xp k - xm k)| := by
        conv_lhs => rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith [hbill j]
  have hJ (j : Fin N) : |ψ (I j)-ψ (I' j)| ≤
      Lψ*(K j*Z+(∑ k : R, |W j k|)*d+other j) := by
    have hp := hψ.dist_le_mul _ (hI j).1 _ (hI j).2
    rw [Real.dist_eq,Real.dist_eq] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (hraw j) Lψ.coe_nonneg)
  intro i
  have ht := normalizedTarget_lipschitz (g:=g) hσ
    (fun j ↦ ψ (I j)) (fun j ↦ ψ (I' j))
    (fun _ ↦ hψnonneg _) (fun _ ↦ hψnonneg _) i
  apply ht.trans
  calc
    _ ≤ (1/σ)*∑ j, Lψ*(K j*Z+(∑ k : R, |W j k|)*d+other j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hJ j)
        (div_nonneg zero_le_one hσ.le)
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
      dsimp only [d]
      ring


def feedback {N : ℕ} (Lψ σ : ℝ) (R : Finset (Fin N)) (W : Fin N → Fin N → ℝ) : ℝ :=
  (Lψ/σ)*∑ j,∑ k:R,|W j k|
def offset {N : ℕ} (Lψ σ Z : ℝ) (K other : Fin N → ℝ) : ℝ :=
  (Lψ/σ)*(Z*∑ j,K j+∑ j,other j)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

def activity (a : A) (H : ℝ≥0) (ω : Ω) (i : Fin (N a)) : C(HorizonTime H,ℝ) :=
  ⟨fun t ↦ GivenCompleteHistory.activity E.observed a ⟨t,t.property.1⟩ ω i,
    (GivenCompleteHistory.activity_continuous E.observed a ω i).comp
      (by fun_prop)⟩

def raw (a : A) (t : ℝ≥0) (ω : Ω) (i : Fin (N a)) : ℝ :=
  let d := (E.observed.member a).drift
  let x := E.observed.path a t ω
  rawInput (fun j ↦ d.drive (E.observed.input t ω a j) (E.observed.rawMode t ω a j)
    (mindValue x j)) (fun j ↦ d.residue (mindTrace x j)) (mindRelation x) (mindActivity x) i

omit [Fintype J] in
/-- Translation of the actual native floor equation to a probe window.
The driver remains the original coordinate innovation, centered at the cut. -/
theorem native_window (a : A) (H : ℝ≥0) (c : HorizonTime H) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i))=some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i))=none) :
    ∀ᵐ ω ∂μ,∃ w : C(HorizonTime ((H:ℝ)-c),ℝ),
      (∀ t,w t=CountableScopeRepair.CompleteProjection.coordinateInnovation E a
        (.inr (.inl i)) ⟨c+t,add_nonneg c.property.1 t.property.1⟩ ω) ∧
      ScalarDynamics (sub_nonneg.mpr c.property.2) (shiftPath c (activity E a H ω i)) w
        (fun s ↦ (E.observed.member a).activity.ν*
          (GivenCompleteHistory.target E.observed a (c+s).toNNReal ω i-
            (shiftPath c (activity E a H ω i)).IccExtend
              (sub_nonneg.mpr c.property.2) s)) := by
  filter_upwards [native_activity E a H i hlo hup] with ω hω
  obtain ⟨x,w,f,hx,hw,hf,hd,_⟩ := hω
  have hxe : x=activity E a H ω i := by ext t; exact hx t
  rw [hxe] at hf hd
  have hd' := hd.shift c
  refine ⟨shiftPath c w,fun t ↦ hw (shiftTime c t),?_⟩
  apply hd'.congr_forcing
  intro s hs
  let t : HorizonTime ((H:ℝ)-c) := ⟨s,hs.1.le,hs.2.le⟩
  have hct : c+s ∈ Icc (0:ℝ) H :=
    ⟨add_nonneg c.property.1 hs.1.le,by linarith [c.property.2,hs.2]⟩
  have he := hf (shiftTime c t)
  change f (c+s)=_ at he
  dsimp only
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem (sub_nonneg.mpr c.property.2) _ ⟨hs.1.le,hs.2.le⟩]
  rw [he]
  congr 2
  exact congrArg (fun u : ℝ≥0 ↦ GivenCompleteHistory.target E.observed a u ω i)
    (by ext; exact (Real.coe_toNNReal _ hct.1).symm)

variable (P Q : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- The entire probe bill is checked at every time and for every pool entry.
The feedback set contains every carrier for which selectivity is requested.
Every native writer, mode, clock and strict-past return remains inside raw. -/
structure Conditions (a : A) (H : ℝ≥0) (c : HorizonTime H) (ω : Ω)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin (N a))))
    (R : Finset (Fin (N a))) (W : Fin (N a) → Fin (N a) → ℝ)
    (K other : Fin (N a) → ℝ) (Z d₀ L : ℝ) where
  z : HorizonTime ((H:ℝ)-c) → EuclideanSpace ℝ (Fin (N a))
  transverse : ∀ s,z s∈Sᗮ
  source_bound : ∀ s,‖z s‖≤Z
  inputs : Set ℝ
  Lψ : ℝ≥0
  transform : LipschitzOnWith Lψ (P.observed.member a).drift.transform.ψ inputs
  input_range : ∀ s : HorizonTime ((H:ℝ)-c),∀ j,
    raw P a ⟨c+s,add_nonneg c.property.1 s.property.1⟩ ω j∈inputs ∧
      raw Q a ⟨c+s,add_nonneg c.property.1 s.property.1⟩ ω j∈inputs
  bill : ∀ s : HorizonTime ((H:ℝ)-c),∀ j,
    |raw P a ⟨c+s,add_nonneg c.property.1 s.property.1⟩ ω j-
      raw Q a ⟨c+s,add_nonneg c.property.1 s.property.1⟩ ω j-
      inner ℝ (WithLp.toLp 2 (W j)) (z s)-
      ∑ k:R,W j k*((shiftPath c (activity P a H ω k)) s-
        (shiftPath c (activity Q a H ω k)) s)|≤other j
  drivers : ∀ s : HorizonTime ((H:ℝ)-c),∀ i:R,
    CountableScopeRepair.CompleteProjection.coordinateInnovation P a (.inr (.inl i))
      ⟨c+s,add_nonneg c.property.1 s.property.1⟩ ω-
      CountableScopeRepair.CompleteProjection.coordinateInnovation P a (.inr (.inl i))
        ⟨c,c.property.1⟩ ω=
    CountableScopeRepair.CompleteProjection.coordinateInnovation Q a (.inr (.inl i))
      ⟨c+s,add_nonneg c.property.1 s.property.1⟩ ω-
      CountableScopeRepair.CompleteProjection.coordinateInnovation Q a (.inr (.inl i))
        ⟨c,c.property.1⟩ ω
  start : ‖fun i:R ↦ activity P a H ω i c-activity Q a H ω i c‖≤d₀
  feedback_bound : feedback Lψ (P.observed.member a).activity.σ R W≤L

omit [Fintype J] in
/-- PV20.1.9 directly on supplied complete native histories, including
arbitrary integrable actual input paths and a nonzero observation cut.
No bounded counterfactual-world constructor is used. -/
theorem native_comparison (a : A) (H : ℝ≥0) (c : HorizonTime H)
    (same : Q.observed.member a=P.observed.member a)
    (hpl : ∀ i,(P.normal.range a).lower (.inr (.inl i))=some 0)
    (hpu : ∀ i,(P.normal.range a).upper (.inr (.inl i))=none)
    (hql : ∀ i,(Q.normal.range a).lower (.inr (.inl i))=some 0)
    (hqu : ∀ i,(Q.normal.range a).upper (.inr (.inl i))=none)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin (N a)))) (R : Finset (Fin (N a)))
    (W : Ω → Fin (N a) → Fin (N a) → ℝ) (K other : Ω → Fin (N a) → ℝ)
    (Z d₀ L : ℝ) (hd₀ : 0≤d₀) :
    ∀ᵐ ω ∂μ,∀ C : Conditions P Q a H c ω S R (W ω) (K ω) (other ω) Z d₀ L,
      (∀ j,‖Sᗮ.orthogonalProjectionOnto (WithLp.toLp 2 (W ω j))‖≤K ω j) →
      ∀ s : HorizonTime ((H:ℝ)-c),
      ‖fun i:R ↦ (shiftPath c (activity P a H ω i)) s-
        (shiftPath c (activity Q a H ω i)) s‖≤
        d₀*Real.exp ((P.observed.member a).activity.ν*(L-1)*s)+
          offset C.Lψ (P.observed.member a).activity.σ Z (K ω) (other ω)*
            probeFactor (P.observed.member a).activity.ν L s := by
  have hp := ae_all_iff.mpr (fun i ↦ native_window P a H c i (hpl i) (hpu i))
  have hq := ae_all_iff.mpr (fun i ↦ native_window Q a H c i (hql i) (hqu i))
  filter_upwards [hp,hq] with ω hp hq C hK
  choose wp hwp hdp using hp
  choose wq hwq hdq using hq
  have hk0 (j) : 0≤K ω j := (norm_nonneg _).trans (hK j)
  let zero : HorizonTime ((H:ℝ)-c) := ⟨0,le_rfl,sub_nonneg.mpr c.property.2⟩
  have ho0 (j) : 0≤other ω j := (abs_nonneg _).trans (C.bill zero j)
  have hz0 : 0≤Z := (norm_nonneg _).trans (C.source_bound zero)
  have hfeed : 0≤feedback C.Lψ (P.observed.member a).activity.σ R (W ω) :=
    mul_nonneg (div_nonneg C.Lψ.coe_nonneg (P.observed.member a).activity.σ_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hΔ : 0≤offset C.Lψ (P.observed.member a).activity.σ Z (K ω) (other ω) :=
    mul_nonneg (div_nonneg C.Lψ.coe_nonneg (P.observed.member a).activity.σ_pos.le)
      (add_nonneg (mul_nonneg hz0 (Finset.sum_nonneg fun j _ ↦ hk0 j))
        (Finset.sum_nonneg fun j _ ↦ ho0 j))
  have hh := paired_reflected_comparison (sub_nonneg.mpr c.property.2)
    (P.observed.member a).activity.ν_pos hΔ (hfeed.trans C.feedback_bound) hd₀
    (fun i:R ↦ shiftPath c (activity P a H ω i))
    (fun i:R ↦ shiftPath c (activity Q a H ω i))
    (fun i:R ↦ wp i) (fun i:R ↦ wq i)
    (fun i:R ↦ fun s ↦ GivenCompleteHistory.target P.observed a (c+s).toNNReal ω i)
    (fun i:R ↦ fun s ↦ GivenCompleteHistory.target Q.observed a (c+s).toNNReal ω i)
    (fun i ↦ hdp i) (fun i ↦ by have h:=hdq i;rw [same] at h;exact h)
    (by
      intro i s
      rw [hwp,hwq,hwp,hwq]
      simpa only [add_zero] using C.drivers s i)
    (by
      have he : shiftTime c zero=c := by ext;exact add_zero _
      change ‖fun i:R ↦ activity P a H ω i (shiftTime c zero)-
        activity Q a H ω i (shiftTime c zero)‖≤d₀
      rw [he]
      exact C.start)
    (by
      intro s i
      have ht := target_bound (P.observed.member a).activity.σ (P.observed.member a).activity.g
        (P.observed.member a).activity.σ_pos (P.observed.member a).drift.transform.ψ
        (P.observed.member a).drift.transform.nonneg
        (raw P a ⟨c+s,add_nonneg c.property.1 s.property.1⟩ ω)
        (raw Q a ⟨c+s,add_nonneg c.property.1 s.property.1⟩ ω)
        S R (fun j ↦ (shiftPath c (activity P a H ω j)) s)
        (fun j ↦ (shiftPath c (activity Q a H ω j)) s)
        (W ω) (K ω) (other ω) (C.z s) (C.transverse s) (C.source_bound s)
        hK C.inputs C.Lψ C.transform (C.input_range s) (C.bill s) i
      have he : (c+(s:ℝ)).toNNReal=⟨c+s,add_nonneg c.property.1 s.property.1⟩ := by
        ext;exact Real.coe_toNNReal _ (add_nonneg c.property.1 s.property.1)
      rw [he]
      change |normalizedTarget _ _ (fun j ↦ (P.observed.member a).drift.transform.ψ
        (raw P a _ ω j)) i-normalizedTarget _ _ (fun j ↦ (Q.observed.member a).drift.transform.ψ
          (raw Q a _ ω j)) i|≤_
      rw [same]
      exact ht.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right C.feedback_bound (norm_nonneg _))))
  intro s
  simpa only [probe_gronwall (P.observed.member a).activity.ν_pos] using hh s

end
end MindFormal.A641Awareness.Probe
