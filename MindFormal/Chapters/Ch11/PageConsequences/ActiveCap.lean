import MindFormal.Chapters.Ch11.PageConsequences.Persistence
import MindFormal.Run.OwnCorridor
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- TR2's eligible-attention comparison has live native pulses. Both II
writers close the full row cap with their actual possible focus increment. -/
theorem flat_active_cap {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (hsat : P.saturated=false) (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (H : ℝ≥0) (U X K0 K bx bw : ℝ) (hU : 0 ≤ U) (hb : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hK : 0 ≤ K) (hX : max (⨆ i, mindActivity (G.state 0) i) (1-P.activity.g)+2*bx ≤ X)
    (rstart : ∀ i, mindTrace (G.state 0) i () ≤ X)
    (Wstart : ∀ i j, |mindRelation (G.state 0) i j| ≤ K0)
    (input : ∀ t ∈ Icc (0:ℝ) H, ∀ i, G.input t i ≤ U)
    (nx : ∀ t ∈ Icc (0:ℝ) H, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ bx)
    (nW : ∀ t ∈ Icc (0:ℝ) H, ∀ i j, |G.driver t.toNNReal (.inl (i,j))| ≤ bw)
    (close : K0+P.gain*((1-P.β)*X*(U+P.focus+N*K*X)+P.β*X*(X+K))*H+bw < K) :
    ∀ t ∈ Icc (0:ℝ) H,
      (∀ i, mindActivity (G.state t) i ≤ X ∧ mindTrace (G.state t) i () ≤ X) ∧
      (∀ i j, |mindRelation (G.state t) i j| < K) := by
  classical
  let F := P.gain*((1-P.β)*X*(U+P.focus+N*K*X)+P.β*X*(X+K))
  have hg : G.data.activity.g=P.activity.g := by rw [hd]; rfl
  have hX0 : 0 ≤ X := by
    have hh := le_max_right (⨆ i, mindActivity (G.state 0) i) (1-P.activity.g)
    linarith [P.activity.g_lt_one]
  have hx : ∀ t ∈ Icc (0:ℝ) H, ∀ i, mindActivity (G.state t) i ≤ X := by
    intro t ht i
    have he := G.activity_near_targetConv i (fun s hs ↦ nx s hs i) t ht
    have hc := G.targetConv_le i ht.1
    rw [hg] at hc
    have hi : mindActivity (G.state 0) i ≤ ⨆ j, mindActivity (G.state 0) j :=
      le_ciSup (Finite.bddAbove_range _) i
    have hm := max_le_max_right (1-P.activity.g) hi
    linarith [(abs_le.mp he).2]
  have hr : ∀ t ∈ Icc (0:ℝ) H, ∀ i, mindTrace (G.state t) i () ≤ X := by
    intro t ht i
    exact G.trace_le ht.1 le_rfl (fun j _ ↦ rstart j)
      (fun s hs j ↦ hx s ⟨hs.1,hs.2.trans ht.2⟩ j) i ()
  have hF : 0 ≤ F := by
    have heps : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
    have hf := P.focus_pos.le
    have hβ := P.β_pos.le
    have hm := P.gain_pos.le
    dsimp [F]; positivity
  have hK0 : K0 < K := by nlinarith [mul_nonneg hF H.coe_nonneg]
  have cap := continuous_prefix_barrier (T := H)
    (fun t (ij : Fin N × Fin N) ↦ |mindRelation (G.state t) ij.1 ij.2|)
    (fun _ ↦ K) (fun _ ↦ by unfold mindRelation; fun_prop)
    (fun ij ↦ (Wstart ij.1 ij.2).trans hK0.le) (by
      intro t ht caps s hs ij
      have hsH : (s:ℝ) ≤ H := by exact_mod_cast hs.trans ht
      have move := G.coord_bound (.inl ij) rfl s.coe_nonneg (K := F) (by
        intro r hr'
        have hrH : r ∈ Icc (0:ℝ) H := ⟨hr'.1.le,hr'.2.le.trans hsH⟩
        rw [hd]
        apply PageReductions.Flat.relation_drift_bound P (G.state r) (G.input r) (G.pulse r)
          (G.realPath r).property (hx r hrH) ?_ ?_
          (fun i ↦ ⟨G.input_nonneg r i,input r hrH i⟩) (G.pulse_mem r) ij.1 ij.2
        · intro i
          change |PageFamily.presence P.saturated (mindTrace (G.state r) i)| ≤ X
          simp only [hsat,PageFamily.presence,Bool.false_eq_true,ite_false]
          rw [abs_of_nonneg (show 0 ≤ mindTrace (G.state r) i () from (G.realPath r).property.2
            i ())]
          exact hr r hrH i
        · intro i j
          have hh := caps r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (by
            have hst : (s:ℝ) ≤ t := by exact_mod_cast hs
            linarith [hr'.2])) (i,j)
          simpa only [Real.coe_toNNReal _ hr'.1.le] using hh)
      have hab := abs_sub_le (mindRelation (G.state s) ij.1 ij.2)
        (mindRelation (G.state 0) ij.1 ij.2) 0
      change |mindRelation (G.state s) ij.1 ij.2-mindRelation (G.state 0) ij.1 ij.2| ≤ _ at move
      simp only [Real.toNNReal_coe] at move
      simp only [sub_zero] at hab
      have hn := nW s ⟨s.coe_nonneg,hsH⟩ ij.1 ij.2
      simp only [Real.toNNReal_coe] at hn
      have hm := mul_le_mul_of_nonneg_left hsH hF
      dsimp only [F] at move hm
      linarith [Wstart ij.1 ij.2])
  intro t ht
  refine ⟨fun i ↦ ⟨hx t ht i,hr t ht i⟩,fun i j ↦ ?_⟩
  have hh := cap t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) (i,j)
  simpa only [Real.coe_toNNReal _ ht.1] using hh

/-- The recurrent target discrepancy retains the complete pool and every
currently active native focus. The comparison changes only the zero row. -/
theorem active_target_error {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (hres : P.residue=0) (z : MindState (Fin N) 1 Unit Unit) (u q : Fin N → ℝ)
    (hz : PhysicalMindState z) (hu : 0 ≤ u) (hq : ∀ i, 0 ≤ q i)
    {X K : ℝ} (hx : ∀ i, mindActivity z i ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ K)
    (i : Fin N) :
    |normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (PageReductions.Flat.mind P).drift) u q z) i-
      normalizedTarget P.activity.σ P.activity.g (fun j ↦ u j+P.focus*q j) i| ≤
        (N+1)*N*K*X/P.activity.σ := by
  let A := assembledInputs (canonicalPresenceData (PageReductions.Flat.mind P).drift) u q z
  let B := fun j ↦ u j+P.focus*q j
  have hB (j) : 0 ≤ B j := add_nonneg (hu j) (mul_nonneg P.focus_pos.le (hq j))
  have hD (j) : |A j-B j| ≤ N*K*X := by
    have hp := PageReductions.Flat.prediction_bound z (fun k ↦ by
      rw [abs_of_nonneg (hz.1 k)]; exact hx k) j (hW j)
    change |max _ 0 - B j| ≤ _
    rw [← max_eq_left (hB j)]
    apply (abs_max_sub_max_le_abs (u j+P.focus*q j+P.residue*mindTrace z j ()+
      (∑ k,mindRelation z j k*mindActivity z k)) (B j) (0:ℝ)).trans
    change |(u j+P.focus*q j)+P.residue*mindTrace z j ()+
      (∑ k,mindRelation z j k*mindActivity z k)-(u j+P.focus*q j)| ≤ _
    simpa only [hres,zero_mul,add_zero,add_sub_cancel_left] using hp
  have hK : 0 ≤ K := (abs_nonneg _).trans (hW i i)
  have hX : 0 ≤ X := (hz.1 i).trans (hx i)
  have he := normalizedTarget_lipschitz (g := P.activity.g) P.activity.σ_pos A B
    (fun _ ↦ le_max_right _ _) hB i
  have hs : (∑ j, |A j-B j|) ≤ N*(N*K*X) := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hD j)
  apply he.trans
  have hnum := add_le_add (hD i) hs
  calc
    1/P.activity.σ*(∑ j, |A j-B j|) ≤
        (|A i-B i|+(∑ j, |A j-B j|))/P.activity.σ := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_left
        (abs_nonneg _)) P.activity.σ_pos.le
    _ ≤ (N*K*X+N*(N*K*X))/P.activity.σ := div_le_div_of_nonneg_right hnum P.activity.σ_pos.le
    _ = _ := by ring

end
end MindFormal.PageConsequences
