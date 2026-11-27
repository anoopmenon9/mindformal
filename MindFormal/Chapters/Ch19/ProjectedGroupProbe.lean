import MindFormal.Chapters.Ch19.ProjectedGroup
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ProjectedGroup
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
open ProjectedHistory ProjectedProbe
variable {Ω A J : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A] [Fintype J]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- PV20.1.8–9 simultaneously in the constructed group. Stored row bounds
are the computed PV20.1.3 bills. The only loading charges are the projected
learning rows; equal probe loading matrices discharge innovation matching.
Every member has its own subspace, coefficients, raw-input bounds and probe. -/
theorem joint_probe_event (E E₀ E₁ : AdmittedGroup Ω A N n T Λ J)
    (hg₀ : E₀.ground = E.ground) (hg₁ : E₁.ground = E₀.ground)
    (hload : ∀ a, (E₁.constant a).matrix = (E₀.constant a).matrix)
    (hmind₀ : E₀.mind = E.mind) (hmind₁ : E₁.mind = E₀.mind)
    (D : A → Type*) [∀ a, Fintype (D a)]
    (S : ∀ a, Submodule ℝ (EuclideanSpace ℝ (Fin (N a))))
    (b : ∀ a, OrthonormalBasis (D a) ℝ (S a)ᗮ)
    (t₀ : ℝ≥0) {H : ℝ} (hH : 0 ≤ H)
    (allowance σ : ∀ a, Fin (N a) → D a → ℝ)
    (ha : ∀ a i d, 0 < allowance a i d)
    (hrow : ∀ a i d, ∑ j, (loading E a i (b a d).val j) ^ 2 ≤ (σ a i d) ^ 2)
    (R : ∀ a, Finset (Fin (N a))) (other : ∀ a, Fin (N a) → ℝ)
    (Z d₀ : A → ℝ) (hd₀ : ∀ a, 0 ≤ d₀ a)
    (z : Ω → ∀ a, HorizonTime H → EuclideanSpace ℝ (Fin (N a)))
    (inputs : A → Set ℝ) (Lψ : A → ℝ≥0)
    (hψ : ∀ a, LipschitzOnWith (Lψ a) (E.mind a).transform.ψ (inputs a))
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ E.ground.μ.real enclosure)
    (hz : ∀ ω ∈ enclosure, ∀ a s, z ω a s ∈ (S a)ᗮ)
    (hZ : ∀ ω ∈ enclosure, ∀ a s, ‖z ω a s‖ ≤ Z a)
    (hI : ∀ ω ∈ enclosure, ∀ a (s : HorizonTime H) j,
      raw (memberRun E₀ ω a) (t₀ + s) j ∈ inputs a ∧
      raw (memberRun E₁ ω a) (t₀ + s) j ∈ inputs a)
    (hbill : ∀ ω ∈ enclosure, ∀ a (s : HorizonTime H) j,
      |raw (memberRun E₀ ω a) (t₀ + s) j - raw (memberRun E₁ ω a) (t₀ + s) j -
        inner ℝ (WithLp.toLp 2 ((memberRun E ω a).W t₀ j)) (z ω a s) -
        ∑ k : R a, (memberRun E ω a).W t₀ j k *
          ((memberRun E₀ ω a).x (t₀ + s) k - (memberRun E₁ ω a).x (t₀ + s) k)| ≤ other a j)
    (hstart : ∀ ω ∈ enclosure, ∀ a,
      ‖fun i : R a ↦ (memberRun E₀ ω a).x t₀ i-(memberRun E₁ ω a).x t₀ i‖ ≤ d₀ a) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ p : (a : A) × (Fin (N a) × D a),
        ItoFiltration.projectedNoisePrice (allowance p.1 p.2.1 p.2.2)
          (σ p.1 p.2.1 p.2.2) t₀) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ a (s : HorizonTime H),
        let L := feedback (Lψ a) (E.mind a).activity.σ (R a) ((memberRun E ω a).W t₀)
        let K := bill E ω a (fun d ↦ (b a d).val)
          (fun i ↦ Real.sqrt (∑ d, allowance a i d ^ 2)) t₀
        let bound := d₀ a * Real.exp ((E.mind a).activity.ν*(L-1)*s) +
          offset (Lψ a) (E.mind a).activity.σ (Z a) K (other a) *
            probeFactor (E.mind a).activity.ν L s
        ‖fun i : R a ↦ (memberRun E₀ ω a).x (t₀ + s) i-
          (memberRun E₁ ω a).x (t₀ + s) i‖ ≤ bound ∧
        ∀ i : R a, ∀ bar μ, bound < 2*μ →
          ¬ (bar+μ ≤ (memberRun E₀ ω a).x (t₀ + s) i ∧
            (memberRun E₁ ω a).x (t₀ + s) i ≤ bar-μ) := by
  have hm' := matched_protocols E₀ E₁ hg₁ hload
  rw [hg₀] at hm'
  obtain ⟨good,hgm,hge,hprice,hgood⟩ := joint_event E D (fun a d ↦ (b a d).val)
    t₀ allowance σ ha hrow enclosure hm he hm'
  refine ⟨good,hgm,hge,hprice,?_⟩
  intro ω hω a s
  have hK (j : Fin (N a)) :
      ‖(S a)ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 ((memberRun E ω a).W t₀ j))‖ ≤
        bill E ω a (fun d ↦ (b a d).val)
          (fun i ↦ Real.sqrt (∑ d, allowance a i d ^ 2)) t₀ j := by
    rw [← orthogonal_projection_coordinates (S a) (b a)]
    exact ((hgood ω hω).2.2 a j t₀ ⟨t₀.property,le_rfl⟩).2
  have hd : (memberRun E₁ ω a).data = (memberRun E₀ ω a).data := by
    change canonicalPresenceData (E₁.mind a).drift = canonicalPresenceData (E₀.mind a).drift
    rw [hmind₁]
  have hd₀' : (memberRun E₀ ω a).data = canonicalPresenceData (E.mind a).drift := by
    change canonicalPresenceData (E₀.mind a).drift = _
    rw [hmind₀]
  have hp := probe_comparison (memberRun E₀ ω a) (memberRun E₁ ω a) hd (S a) (R a)
    ((memberRun E ω a).W t₀)
    (bill E ω a (fun d ↦ (b a d).val) (fun i ↦ Real.sqrt (∑ d, allowance a i d ^ 2)) t₀)
    (other a) t₀.property hH (hd₀ a) (z ω a) (hz ω (hge hω) a) (hZ ω (hge hω) a)
    hK (inputs a) (Lψ a) (by rw [hd₀']; exact hψ a) (hI ω (hge hω) a)
    (hbill ω (hge hω) a) (fun s i ↦ (hgood ω hω).1 a _ _ _) (hstart ω (hge hω) a)
  rw [hd₀'] at hp
  dsimp only
  refine ⟨hp s,fun i bar μ hmargin ↦ selective_exclusion (le_trans ?_ (hp s)) hmargin⟩
  convert norm_le_pi_norm
    (fun i : R a ↦ (memberRun E₀ ω a).x (t₀ + s) i-(memberRun E₁ ω a).x (t₀ + s) i) i using 1
  rfl

end
end MindFormal.ProjectedGroup
