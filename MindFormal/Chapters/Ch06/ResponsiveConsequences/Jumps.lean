import MindFormal.Chapters.Ch06.AccumulatedReserve
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Balance
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Algebra of SR3, with clipped shares retained outside the positive branch.
The log equation is asserted only when both useful inputs are positive. -/
theorem jump_algebra {Jp Jm Hp Hm g θ : ℝ}
    (hJp : 0 ≤ Jp) (hJm : 0 ≤ Jm) (hHp : 0 < Hp) (hHm : 0 < Hm)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    (Jp/(Jp+Hp)-Jm/(Jm+Hm) =
      (Jp*Hm-Jm*Hp)/((Jp+Hp)*(Jm+Hm))) ∧
    (g < Jp/(Jp+Hp) → g < Jm/(Jm+Hm) →
      max (Jp/(Jp+Hp)-g) 0-max (Jm/(Jm+Hm)-g) 0 =
        (Jp*Hm-Jm*Hp)/((Jp+Hp)*(Jm+Hm))) ∧
    (0 < Jp → 0 < Jm →
      Real.log ((1-θ)*Jp/(θ*Hp))-Real.log ((1-θ)*Jm/(θ*Hm)) =
        Real.log (Jp/Jm)-Real.log (Hp/Hm) ∧
      (Jm/(Jm+Hm) < Jp/(Jp+Hp) ↔ Hp/Hm < Jp/Jm)) := by
  have hp : 0 < Jp+Hp := by linarith
  have hm : 0 < Jm+Hm := by linarith
  refine ⟨?_,?_,?_⟩
  · field_simp; ring
  · intro h1 h2
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    field_simp
    ; ring
  · intro h1 h2
    constructor
    · rw [Real.log_div (mul_pos (by linarith : 0 < 1-θ) h1).ne' (mul_pos hθ hHp).ne',
        Real.log_div (mul_pos (by linarith : 0 < 1-θ) h2).ne' (mul_pos hθ hHm).ne',
        Real.log_mul (by linarith : 1-θ ≠ 0) h1.ne',
        Real.log_mul (by linarith : 1-θ ≠ 0) h2.ne',
        Real.log_mul hθ.ne' hHp.ne', Real.log_mul hθ.ne' hHm.ne',
        Real.log_div h1.ne' h2.ne',Real.log_div hHp.ne' hHm.ne']
      ring
    · rw [div_lt_div_iff₀ hm hp,div_lt_div_iff₀ hHm h2]
      constructor <;> intro h <;> nlinarith

/-- The same continuous state is used on both sides of a returned-input or
native-focus boundary: only the direct drive jumps. The complete pool and
the nonsingular signed reserve include every other content. -/
theorem returned_jump (E : StateExperiment Ω N n T Λ J)
    (s : MindState (Fin N) n T Λ) (up um qp qm : Fin N → ℝ) (i : Fin N)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    let d := E.mind.drift
    let raw := fun u q ↦ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i
    let jp := assembledInputs d up qp s
    let jm := assembledInputs d um qm s
    raw up qp-raw um qm = d.drive (up i) (qp i) (mindValue s i)-
      d.drive (um i) (qm i) (mindValue s i) ∧
    type_of% (jump_algebra (Jp := jp i) (Jm := jm i)
      (E.mind.transform.nonneg _) (E.mind.transform.nonneg _)
      (show 0 < d.activity.σ+∑ j ∈ Finset.univ.erase i, jp j from by
        exact add_pos_of_pos_of_nonneg d.activity.σ_pos
          (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _))
      (show 0 < d.activity.σ+∑ j ∈ Finset.univ.erase i, jm j from by
        exact add_pos_of_pos_of_nonneg d.activity.σ_pos
          (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _)) hθ hθ1 (g := d.activity.g)) ∧
    normalizedTarget d.activity.σ d.activity.g jp i-
      normalizedTarget d.activity.σ d.activity.g jm i =
      max (jp i/(jp i+(d.activity.σ+∑ j ∈ Finset.univ.erase i, jp j))-d.activity.g) 0-
      max (jm i/(jm i+(d.activity.σ+∑ j ∈ Finset.univ.erase i, jm j))-d.activity.g) 0 ∧
    (∀ need, 0 < need →
      (need < normalizedTarget d.activity.σ d.activity.g jp i ↔
        (d.activity.g+need)*(d.activity.σ+∑ j ∈ Finset.univ.erase i, jp j) <
          (1-(d.activity.g+need))*jp i) ∧
      (need < normalizedTarget d.activity.σ d.activity.g jm i ↔
        (d.activity.g+need)*(d.activity.σ+∑ j ∈ Finset.univ.erase i, jm j) <
          (1-(d.activity.g+need))*jm i)) := by
  intro d raw jp jm
  refine ⟨?_,jump_algebra (d.transform.nonneg _) (d.transform.nonneg _) ?_ ?_ hθ hθ1,?_,?_⟩
  · dsimp [raw,rawInput]; ring
  · exact add_pos_of_pos_of_nonneg d.activity.σ_pos (Finset.sum_nonneg fun _ _ ↦
    d.transform.nonneg _)
  · exact add_pos_of_pos_of_nonneg d.activity.σ_pos (Finset.sum_nonneg fun _ _ ↦
    d.transform.nonneg _)
  · rw [target_eq_rest,target_eq_rest]; rfl
  · intro need hn
    exact ⟨target_reserve_iff d.activity.σ_pos jp (fun _ ↦ d.transform.nonneg _) i hn,
      target_reserve_iff d.activity.σ_pos jm (fun _ ↦ d.transform.nonneg _) i hn⟩

/-- SR4 with arbitrary actual event values. Outgoing and incoming jumps are
kept separately, so an entering jump at zero and an actual post-jump value
at the final deadline are charged exactly. -/
theorem accumulated_actual {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0)
    (hlt : ∀ k, e k < e (k+1)) (S : ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (hac : ∀ k < K, AbsolutelyContinuousOnInterval (G k) (e k) (e (k+1)))
    (hagree : ∀ k < K, ∀ t ∈ Ioo (e k) (e (k+1)), S t = G k t) :
    IntervalIntegrable (deriv S) volume 0 (e K) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k+1)),
      S t = S 0 + (∫ s in (0:ℝ)..t, deriv S s) +
        ∑ m ∈ Finset.range (k+1), (G m (e m)-S (e m)) +
        ∑ m ∈ Finset.Ioc 0 k, (S (e m)-G (m-1) (e m))) ∧
    (∀ k, 0 < k → k ≤ K →
      S (e k) = S 0 + (∫ s in (0:ℝ)..e k, deriv S s) +
        ∑ m ∈ Finset.range k, (G m (e m)-S (e m)) +
        ∑ m ∈ Finset.Ioc 0 k, (S (e m)-G (m-1) (e m))) := by
  have hi := (accumulated_identity e he0 hlt G S hac hagree).1
  have hd (k) (hk : k < K) : ∀ᵐ s, s ∈ Icc (e k) (e (k+1)) →
      deriv S s ≤ deriv (G k) s ∧ deriv (G k) s ≤ deriv S s := by
    filter_upwards [ae_ne_point (e k),ae_ne_point (e (k+1))] with s h1 h2 hs
    have hs' : s ∈ Ioo (e k) (e (k+1)) :=
      ⟨lt_of_le_of_ne hs.1 (Ne.symm h1),lt_of_le_of_ne hs.2 h2⟩
    have heq : G k =ᶠ[𝓝 s] S := by
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with t ht
      exact (hagree k hk t ht).symm
    rw [heq.deriv_eq]; exact ⟨le_rfl,le_rfl⟩
  have hh := actual_accumulate e he0 hlt S G (deriv S) (deriv S) hi hi
    (fun m ↦ G m (e m)-S (e m)) (fun m ↦ G m (e m)-S (e m))
    (fun m ↦ S (e m)-G (m-1) (e m)) (fun m ↦ S (e m)-G (m-1) (e m))
    hac hagree hd (fun _ _ ↦ ⟨le_rfl,le_rfl⟩) (fun _ _ _ ↦ ⟨le_rfl,le_rfl⟩)
  exact ⟨hi,fun k hk t ht ↦ le_antisymm (hh.1 k hk t ht).2 (hh.1 k hk t ht).1,
    fun k hk hK ↦ le_antisymm (hh.2 k hk hK).2 (hh.2 k hk hK).1⟩

end
end MindFormal.ResponsiveConsequences
