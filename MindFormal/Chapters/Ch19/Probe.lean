import MindFormal.Run.ProjectedHistory
import MindFormal.Run.OwnGaussian
import MindFormal.Tools.PairedReflection
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ProjectedProbe
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The complete raw input before ψ, on the actual run. -/
def raw (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) : ℝ :=
  rawInput (G.e t) (G.residue t) (G.W t) (G.x t) i

/-- A vector in the projected subspace reads only the projected row. -/
theorem projected_inner_bound (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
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
theorem target_bound (G G' : PhysicalGlobalData N n T Λ) (hd : G'.data = G.data)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (R : Finset (Fin N))
    (W : Fin N → Fin N → ℝ) (K other : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N))
    {Z t : ℝ} (hz : z ∈ Sᗮ) (hZ : ‖z‖ ≤ Z)
    (hK : ∀ j, ‖Sᗮ.orthogonalProjectionOnto (WithLp.toLp 2 (W j))‖ ≤ K j)
    (inputs : Set ℝ) (Lψ : ℝ≥0) (hψ : LipschitzOnWith Lψ G.data.transform.ψ inputs)
    (hI : ∀ j, raw G t j ∈ inputs ∧ raw G' t j ∈ inputs)
    (hbill : ∀ j, |raw G t j - raw G' t j - inner ℝ (WithLp.toLp 2 (W j)) z -
      ∑ k : R, W j k * (G.x t k - G'.x t k)| ≤ other j) :
    ∀ i, |G.target i t-G'.target i t| ≤
      (Lψ/G.data.activity.σ)*(Z*∑ j, K j + ∑ j, other j) +
      ((Lψ/G.data.activity.σ)*∑ j, ∑ k : R, |W j k|)*
        ‖fun k : R ↦ G.x t k - G'.x t k‖ := by
  let d := ‖fun k : R ↦ G.x t k - G'.x t k‖
  have hraw (j : Fin N) : |raw G t j - raw G' t j| ≤
      K j*Z + (∑ k : R, |W j k|)*d + other j := by
    have hzj := projected_inner_bound S (WithLp.toLp 2 (W j)) z hz (hK j) hZ
    have hfeed : |∑ k : R, W j k*(G.x t k - G'.x t k)| ≤ (∑ k : R, |W j k|)*d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (by simpa only [Real.norm_eq_abs] using
        norm_le_pi_norm (fun k : R ↦ G.x t k - G'.x t k) k)
    have hsplit : raw G t j - raw G' t j =
        (raw G t j - raw G' t j - inner ℝ (WithLp.toLp 2 (W j)) z -
          ∑ k : R, W j k*(G.x t k - G'.x t k)) +
          inner ℝ (WithLp.toLp 2 (W j)) z + ∑ k : R, W j k*(G.x t k - G'.x t k) := by ring
    calc
      _ ≤ |raw G t j - raw G' t j - inner ℝ (WithLp.toLp 2 (W j)) z -
          ∑ k : R, W j k*(G.x t k - G'.x t k)| +
          |inner ℝ (WithLp.toLp 2 (W j)) z| + |∑ k : R, W j k*(G.x t k - G'.x t k)| := by
        conv_lhs => rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith [hbill j]
  have hJ (j : Fin N) : |G.J t j-G'.J t j| ≤
      Lψ*(K j*Z+(∑ k : R, |W j k|)*d+other j) := by
    have hp := hψ.dist_le_mul _ (hI j).1 _ (hI j).2
    rw [Real.dist_eq,Real.dist_eq] at hp
    have he : G.J t j = G.data.transform.ψ (raw G t j) := rfl
    have he' : G'.J t j = G.data.transform.ψ (raw G' t j) := by
      change G'.data.transform.ψ (raw G' t j) = _
      rw [hd]
    rw [he,he']
    exact hp.trans (mul_le_mul_of_nonneg_left (hraw j) Lψ.coe_nonneg)
  intro i
  have ht := normalizedTarget_lipschitz (g := G.data.activity.g) G.data.activity.σ_pos
    (G.J t) (G'.J t) (fun _ ↦ G.data.transform.nonneg _)
    (fun _ ↦ G'.data.transform.nonneg _) i
  have he : G'.target i t = normalizedTarget G.data.activity.σ G.data.activity.g (G'.J t) i := by
    change normalizedTarget G'.data.activity.σ G'.data.activity.g (G'.J t) i = _
    rw [hd]
  change |G.target i t-normalizedTarget G.data.activity.σ G.data.activity.g (G'.J t) i| ≤ _ at ht
  rw [← he] at ht
  apply ht.trans
  calc
    _ ≤ (1/G.data.activity.σ)*∑ j, Lψ*(K j*Z+(∑ k : R, |W j k|)*d+other j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hJ j)
        (div_nonneg zero_le_one G.data.activity.σ_pos.le)
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
      dsimp only [d]
      ring

/-- Actual activity on a window beginning at a possibly nonzero time. -/
def activityWindow (G : PhysicalGlobalData N n T Λ) (a : ℝ) {H : ℝ} (i : Fin N) :
    C(HorizonTime H,ℝ) :=
  ⟨fun t ↦ G.x (a+t) i, by unfold PhysicalGlobalData.x mindActivity; fun_prop⟩

def noiseWindow (G : PhysicalGlobalData N n T Λ) (a : ℝ) {H : ℝ} (i : Fin N) :
    C(HorizonTime H,ℝ) := ⟨fun t ↦ G.driver (a+t).toNNReal (.inr (.inl i)), by fun_prop⟩

/-- The scalar equation and floor properties on a window are consequences of
the actual global run, including the accumulated push before the window. -/
theorem window_dynamics (G : PhysicalGlobalData N n T Λ) {a H : ℝ}
    (ha : 0 ≤ a) (hH : 0 ≤ H) (i : Fin N) :
    ScalarDynamics hH (activityWindow G a i) (noiseWindow G a i)
      (fun s ↦ G.data.activity.ν*(G.target i (a+s)-(activityWindow G a i).IccExtend hH s)) := by
  let f : ℝ → ℝ := fun s ↦ G.data.activity.ν*(G.target i (a+s)-G.x (a+s) i)
  have hi : IntervalIntegrable f volume 0 H := by
    have hb := physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) ha
      (show a ≤ a+H by linarith)
    change IntervalIntegrable (fun s ↦ G.data.activity.ν*(G.target i s-G.x s i))
      volume a (a+H) at hb
    simpa only [sub_self,add_sub_cancel_left] using hb.comp_add_left a
  have heq : ∀ s ∈ Icc 0 H,
      G.data.activity.ν*(G.target i (a+s)-(activityWindow G a i).IccExtend hH s) = f s := by
    intro s hs
    change G.data.activity.ν*(G.target i (a+s)-Set.IccExtend hH (activityWindow G a i) s) = _
    rw [Set.IccExtend_of_mem hH _ hs]
    rfl
  have hi' : IntervalIntegrable
      (fun s ↦ G.data.activity.ν*(G.target i (a+s)-(activityWindow G a i).IccExtend hH s))
      volume 0 H := hi.congr (fun s hs ↦ by
        rw [uIoc_of_le hH] at hs
        exact (heq s ⟨hs.1.le,hs.2⟩).symm)
  let k : C(HorizonTime H,ℝ) :=
    ⟨fun t ↦ G.realPush (a+t) i-G.realPush a i, by fun_prop⟩
  have hk := physicalGlobal_reflection_field G i
  refine ⟨hi',⟨k,by simp [k],?_,?_,?_⟩,?_⟩
  · intro s t hst
    change G.realPush (a+s) i-G.realPush a i ≤ G.realPush (a+t) i-G.realPush a i
    exact sub_le_sub_right (hk.2.2.1 (show a+s ∈ Ici 0 from add_nonneg ha s.property.1)
      (show a+t ∈ Ici 0 from add_nonneg ha t.property.1)
      (add_le_add le_rfl (show (s:ℝ) ≤ t from hst))) _
  · intro s t hst hp
    change G.realPush (a+s) i-G.realPush a i = G.realPush (a+t) i-G.realPush a i
    congr 1
    apply hk.2.2.2 (a+s) (a+t) (add_nonneg ha s.property.1)
      (add_le_add le_rfl (show (s : ℝ) ≤ t from hst))
    intro r hr
    rcases hr with ⟨hrlo,hrhi⟩
    let u : HorizonTime H := ⟨r-a,by linarith [s.property.1],by linarith [t.property.2]⟩
    have hu : u ∈ Icc s t := ⟨by change (s:ℝ) ≤ r-a; linarith,by change r-a ≤ (t:ℝ); linarith⟩
    have hh := hp u hu
    simpa only [activityWindow,ContinuousMap.coe_mk,PhysicalGlobalData.x,u,add_sub_cancel] using hh
  · intro t
    have hh := G.activity_increment i ha (show a ≤ a+t by linarith [t.property.1])
    have hint : (∫ s in (0:ℝ)..(t:ℝ),
        G.data.activity.ν*(G.target i (a+s)-(activityWindow G a i).IccExtend hH s)) =
        ∫ s in a..(a+t), G.data.activity.ν*(G.target i s-G.x s i) := by
      calc
        _ = ∫ s in (0:ℝ)..(t:ℝ), f s := intervalIntegral.integral_congr_Ioo_of_le t.property.1
          (fun s hs ↦ heq s ⟨hs.1.le,hs.2.le.trans t.property.2⟩)
        _ = _ := by
          dsimp only [f]
          simpa only [add_zero] using intervalIntegral.integral_comp_add_left
            (fun s ↦ G.data.activity.ν*(G.target i s-G.x s i)) (a := 0) (b := (t:ℝ)) a
    rw [hint]
    change G.x (a+t) i = G.x (a+0) i + _ +
      (G.driver (a+t).toNNReal (.inr (.inl i))-G.driver (a+0).toNNReal (.inr (.inl i))) +
      (G.realPush (a+t) i-G.realPush a i)
    simp only [add_zero]
    change G.x (a+t) i-G.x a i =
      (∫ s in a..(a+t), G.data.activity.ν*(G.target i s-G.x s i)) + _ + _ at hh
    linarith
  · intro t
    exact (G.realPath (a+t)).property.1 i

end
end MindFormal.ProjectedProbe
