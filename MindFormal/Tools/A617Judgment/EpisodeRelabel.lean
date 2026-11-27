import MindFormal.Tools.A617Judgment.EpisodeExposure
set_option linter.style.header false

/-! Transport primitive episode ports to the native finite content indices.
This preserves the generator, occupancies, irreducibility and exact resolvent. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Finset
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
namespace Generator
variable (G : Generator I) (e : I ≃ J)

def relabel : Generator J where
  Q := Matrix.reindex e e G.Q
  off_nonneg := by
    intro i j hij
    exact G.off_nonneg (e.symm i) (e.symm j) (fun h ↦ hij (e.symm.injective h))
  row_zero := by
    intro i
    exact (e.symm.sum_comp (fun j ↦ G.Q (e.symm i) j)).trans (G.row_zero _)

theorem relabel_stationary (d : I → ℝ) (hd : d ᵥ* G.Q = 0) :
    (d ∘ e.symm) ᵥ* (G.relabel e).Q = 0 := by
  ext j
  change (∑ i, d (e.symm i)*G.Q (e.symm i) (e.symm j))=0
  exact (e.symm.sum_comp (fun i ↦ d i*G.Q i (e.symm j))).trans
    (congrFun hd (e.symm j))

theorem relabel_irreducible (hir : G.Irreducible) : (G.relabel e).Irreducible := by
  intro i j
  have h := hir (e.symm i) (e.symm j)
  have hh : Relation.ReflTransGen (fun a b ↦ 0 < (G.relabel e).Q a b)
      (e (e.symm i)) (e (e.symm j)) :=
    Relation.ReflTransGen.lift e (fun a b hab ↦ by
      change 0 < G.Q (e.symm (e a)) (e.symm (e b))
      simpa only [Equiv.symm_apply_apply] using hab) (e.symm i) (e.symm j) h
  simpa only [Equiv.apply_symm_apply] using hh

theorem relabel_shifted (z : ℝ) :
    (G.relabel e).shifted z = Matrix.reindex e e (G.shifted z) := by
  ext i j
  change (if i=j then z else 0)-G.Q (e.symm i) (e.symm j) =
    (if e.symm i=e.symm j then z else 0)-G.Q (e.symm i) (e.symm j)
  simp only [e.symm.injective.eq_iff]

theorem relabel_resolvent (z : ℝ) (i j : J) :
    (G.relabel e).resolvent z i j = G.resolvent z (e.symm i) (e.symm j) := by
  unfold resolvent
  rw [G.relabel_shifted e,Matrix.inv_reindex]
  rfl

end Generator
end
end MindFormal.A617Judgment.Episodes
