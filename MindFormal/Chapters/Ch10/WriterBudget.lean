import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch07Concepts.TargetAlgebra
import MindFormal.Run.ActualWriting
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Complete Equation II coefficients and the full-pool competitive bill.
These are pointwise identities; no scalar coefficient is held unless a theorem says so. -/
namespace MindFormal.Logic
noncomputable section
open Set Finset
open scoped BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

def otherPrediction (s : MindState (Fin N) n T Λ) (i j : Fin N) : ℝ :=
  ∑ l ∈ univ.erase j, mindRelation s i l * mindActivity s l

def linkForcing (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) : ℝ :=
  currentGain d u s * d.presence (mindTrace s j) *
    ((1-d.β) * (d.drive (u i) (q i) (mindValue s i) - otherPrediction s i j) +
      d.β * mindActivity s i)

def linkDamping (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) : ℝ :=
  currentGain d u s * ((1-d.β) * d.presence (mindTrace s j) * mindActivity s j +
    d.β * mindActivity s i)

theorem writer_coefficients (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u q s (.inl (i,j)) =
      linkForcing d u q s i j - linkDamping d u s i j * mindRelation s i j := by
  rw [relation_drift_eq]
  simp only [structuralBracket, linkForcing, linkDamping, otherPrediction]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  ring

theorem untraced_writer (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    (hC : d.presence (mindTrace s j) = 0) :
    assembledDrift d u q s (.inl (i,j)) =
      -currentGain d u s * d.β * mindActivity s i * mindRelation s i j := by
  rw [relation_drift_eq]
  simp only [structuralBracket,hC]
  ring

theorem inactive_writer (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) (hx : mindActivity s i = 0) :
    assembledDrift d u q s (.inl (i,j)) = currentGain d u s * (1-d.β) *
      d.presence (mindTrace s j) *
      (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l) := by
  rw [relation_drift_eq]
  simp only [structuralBracket,hx]
  ring

theorem zero_row_writer (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hx : mindActivity s i = 0)
    (he : d.drive (u i) (q i) (mindValue s i) = 0) (hW : ∀ j, mindRelation s i j = 0) :
    ∀ j, assembledDrift d u q s (.inl (i,j)) = 0 := by
  intro j
  rw [inactive_writer d u q s i j hx]
  simp [he,hW]

theorem forcing_negative_iff {M C β x e P : ℝ} (hM : 0 < M) (hC : 0 ≤ C)
    (hβ : β < 1) :
    M*C*((1-β)*(e-P)+β*x) < 0 ↔ 0 < C ∧ β*x/(1-β) < P-e := by
  have hb : 0 < 1-β := by linarith
  have hbr : (1-β)*(e-P)+β*x < 0 ↔ β*x/(1-β) < P-e := by
    rw [div_lt_iff₀ hb]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    have hcp : 0 < C := by
      by_contra hn
      have hz : C = 0 := le_antisymm (not_lt.mp hn) hC
      simp [hz] at h
    refine ⟨hcp, hbr.mp ?_⟩
    nlinarith [mul_pos hM hcp]
  · rintro ⟨hcp,h⟩
    exact mul_neg_of_pos_of_neg (mul_pos hM hcp) (hbr.mpr h)

theorem absent_forcing (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    (hx : mindActivity s i = 0) (he : d.drive (u i) (q i) (mindValue s i) = 0)
    (hp : otherPrediction s i j = 0) : linkForcing d u q s i j = 0 := by
  simp [linkForcing,hx,he,hp]

theorem zero_link_negative_iff (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    (hM : 0 < currentGain d u s) (hC : 0 ≤ d.presence (mindTrace s j))
    (hβ : d.β < 1) (hW : mindRelation s i j = 0) :
    assembledDrift d u q s (.inl (i,j)) < 0 ↔
      0 < d.presence (mindTrace s j) ∧
      d.β * mindActivity s i / (1-d.β) <
        otherPrediction s i j - d.drive (u i) (q i) (mindValue s i) := by
  rw [writer_coefficients, hW, mul_zero, sub_zero]
  exact forcing_negative_iff hM hC hβ

theorem link_damping_nonneg (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) (hM : 0 ≤ currentGain d u s)
    (hβ0 : 0 ≤ d.β) (hβ1 : d.β ≤ 1) (hC : 0 ≤ d.presence (mindTrace s j))
    (hi : 0 ≤ mindActivity s i) (hj : 0 ≤ mindActivity s j) :
    0 ≤ linkDamping d u s i j :=
  mul_nonneg hM (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ1) hC) hj)
    (mul_nonneg hβ0 hi))

theorem suppression_bill (z P dz other θ : ℝ) :
    (z+dz)-θ*(P+dz+other) = (z-θ*P) - (θ*other-(1-θ)*dz) ∧
    ((z+dz)-θ*(P+dz+other) < 0 ↔ z-θ*P < θ*other-(1-θ)*dz) := by
  constructor
  · ring
  · constructor <;> intro h <;> nlinarith

theorem relief_bill (z P dz removed added θ : ℝ) :
    0 ≤ (z+dz)-θ*(P+dz-removed+added) ↔
      -(z-θ*P) ≤ (1-θ)*dz+θ*(removed-added) := by
  constructor <;> intro h <;> nlinarith

theorem added_load_no_relief {z P added θ : ℝ} (hm : z-θ*P < 0)
    (ha : 0 ≤ added) (hθ : 0 ≤ θ) : z-θ*(P+added) < 0 := by
  nlinarith [mul_nonneg hθ ha]

theorem disinhibition_share (z P removed added : ℝ) (hP : P ≠ 0)
    (hP' : P-removed+added ≠ 0) :
    z/(P-removed+added)-z/P = z*(removed-added)/(P*(P-removed+added)) := by
  field_simp
  ring

theorem held_link_solves (F K w₀ t : ℝ) (hK : K ≠ 0) :
    HasDerivAt (fun s ↦ F/K+(w₀-F/K)*Real.exp (-K*s))
      (F-K*(F/K+(w₀-F/K)*Real.exp (-K*t))) t := by
  have hd := (((hasDerivAt_id t).const_mul (-K)).exp).const_mul (w₀-F/K)
  have hd' := hd.const_add (F/K)
  convert hd' using 1 <;> simp only [id_eq]
  field_simp
  ring

theorem held_link_zero (F K w₀ : ℝ) (hF : F < 0) (hK : 0 < K) (hw : 0 ≤ w₀) :
    F/K+(w₀-F/K)*Real.exp (-K*(Real.log (1+K*w₀/(-F))/K)) = 0 := by
  have hF0 : F ≠ 0 := ne_of_lt hF
  have hK0 := hK.ne'
  have hneg : 0 < -F := neg_pos.mpr hF
  have hpos : 0 < 1+K*w₀/(-F) := by positivity
  have hden : F-K*w₀ ≠ 0 := by nlinarith [mul_nonneg hK.le hw]
  have hexp : Real.exp (-K*(Real.log (1+K*w₀/(-F))/K)) =
      (1+K*w₀/(-F))⁻¹ := by
    rw [show -K*(Real.log (1+K*w₀/(-F))/K) = -Real.log (1+K*w₀/(-F)) by field_simp]
    rw [Real.exp_neg,Real.exp_log hpos]
  rw [hexp]
  rw [show 1+K*w₀/(-F) = (F-K*w₀)/F by field_simp; ring, inv_div]
  field_simp [hden]
  ring

variable [Fintype T]

theorem actual_trace_convolution (G : PhysicalGlobalData N n T Λ) (j : Fin N) (l : Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state t) j l = Real.exp (-G.data.rate l*t)*mindTrace (G.state 0) j l +
      G.data.rate l * ∫ s in (0:ℝ)..t,
        Real.exp (-G.data.rate l*(t-s))*mindActivity (G.state s) j := by
  set lr := G.data.rate l
  have ha : Continuous (fun s ↦ mindActivity (G.state s) j) :=
    (continuous_apply _).comp G.state.continuous
  have hr : Continuous (fun s ↦ mindTrace (G.state s) j l) :=
    (continuous_apply _).comp G.state.continuous
  have hw : ∀ s ∈ Icc 0 t, mindTrace (G.state s) j l = mindTrace (G.state 0) j l +
      (∫ u in (0:ℝ)..s, lr*mindActivity (G.state u) j-lr*mindTrace (G.state u) j l) +
        (fun _ ↦ (0:ℝ)) s := by
    intro s hs
    have h := physicalGlobal_increment G (.inr (.inr (.inr (j,l)))) rfl le_rfl hs.1
    change mindTrace (G.state s) j l-mindTrace (G.state 0) j l =
      (∫ u in (0:ℝ)..s, lr*(mindActivity (G.state u) j-mindTrace (G.state u) j l)) +
        (mindTrace (G.driver s.toNNReal) j l-mindTrace (G.driver (0:ℝ).toNNReal) j l) at h
    rw [G.driver_trace,G.driver_trace] at h
    have he : (∫ u in (0:ℝ)..s, lr*(mindActivity (G.state u) j-mindTrace (G.state u) j l)) =
        ∫ u in (0:ℝ)..s, lr*mindActivity (G.state u) j-lr*mindTrace (G.state u) j l := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    rw [he] at h
    linarith
  have h := linear_variation ht (fun s ↦ mindTrace (G.state s) j l) (fun _ ↦ 0)
    (fun _ ↦ lr) (fun s ↦ lr*mindActivity (G.state s) j) intervalIntegrable_const
    ((continuous_const.mul ha).intervalIntegrable _ _) hr continuous_const hw
  simp only [mul_zero,sub_zero,intervalIntegral.integral_zero,add_zero,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
  rw [h,mul_add,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  congr 1
  · congr 2
    ring
  · apply intervalIntegral.integral_congr
    intro s _
    change Real.exp (-(t*lr))*(Real.exp (s*lr)*(lr*mindActivity (G.state s) j)) = _
    dsimp only
    rw [show -lr*(t-s) = -(t*lr)+s*lr by ring,Real.exp_add]
    ring

end
end MindFormal.Logic
