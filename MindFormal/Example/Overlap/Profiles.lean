import MindFormal.Example.Overlap.MainBank
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The declared learned outgoing profiles use eight actual associate
contents in the single eighteen-content block. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set
open scoped BigOperators

def associate (h : Fin 8) : Fin 18 := ⟨8+h.val,by have := h.isLt; omega⟩
def concurrent (k : Fin 3) : Fin 4 := ⟨k.val+1,by have := k.isLt; omega⟩
def sourceCopy (i : Fin 4) (a : Fin 2) : Fin 18 := named (i.castLE (by decide : 4 ≤ 9)) a

theorem source_copies_distinct (i : Fin 4) : sourceCopy i 0 ≠ sourceCopy i 1 := by decide +kernel +revert

def outgoing (W : Fin 18 → Fin 18 → ℝ) (i : Fin 4) (h : Fin 8) : ℝ :=
  ∑ j ∈ sourceSet i, max (W (associate h) j) 0

theorem outgoing_pair (W : Fin 18 → Fin 18 → ℝ) (i : Fin 4) (h : Fin 8) :
    outgoing W i h = max (W (associate h) (sourceCopy i 0)) 0+
      max (W (associate h) (sourceCopy i 1)) 0 := by
  change (∑ j ∈ {sourceCopy i 0,sourceCopy i 1}, max (W (associate h) j) 0) = _
  rw [Finset.sum_pair (source_copies_distinct i)]

def idealProfileQ (i : Fin 4) (h : Fin 8) : ℚ :=
  mainRationalWeight (edgeIndex (associate h) (sourceCopy i 0))+
    mainRationalWeight (edgeIndex (associate h) (sourceCopy i 1))

def idealProfile (i : Fin 4) (h : Fin 8) : ℝ := idealProfileQ i h
def profileNorm (v : Fin 8 → ℝ) : ℝ := Real.sqrt (∑ h, v h^2)
def profileCosine (v w : Fin 8 → ℝ) : ℝ := (∑ h, v h*w h)/(profileNorm v*profileNorm w)

theorem ideal_profile_as_outgoing (i : Fin 4) : outgoing mainBank.matrix i = idealProfile i := by
  funext h
  rw [outgoing_pair]
  have hp (b : Fin 2) : 0 ≤ mainBank.matrix (associate h) (sourceCopy i b) := mainBank.nonnegative _
  rw [max_eq_left (hp 0),max_eq_left (hp 1)]
  simp only [idealProfile,idealProfileQ,Bank.matrix,mainBank,Rat.cast_add]

private theorem ideal_rational_levels : ∀ i h, idealProfileQ i h = 0 ∨ idealProfileQ i h = 1 := by decide +kernel
private theorem ideal_rational_strength : ∀ i, (∑ h, idealProfileQ i h) = 4 := by decide +kernel
private theorem ideal_rational_squares : ∀ i, (∑ h, (idealProfileQ i h)^2) = 4 := by decide +kernel
private theorem ideal_rational_overlap : ∀ k, (∑ h, idealProfileQ 0 h*idealProfileQ (concurrent k) h) = 2*(k.val : ℚ) := by decide +kernel

theorem ideal_profile_levels (i : Fin 4) (h : Fin 8) : idealProfile i h = 0 ∨ idealProfile i h = 1 := by
  rcases ideal_rational_levels i h with he | he
  · left; change (idealProfileQ i h : ℝ) = 0; rw [he]; norm_num
  · right; change (idealProfileQ i h : ℝ) = 1; rw [he]; norm_num

theorem ideal_profile_strength (i : Fin 4) : (∑ h, idealProfile i h) = 4 := by
  change (∑ h, (idealProfileQ i h : ℝ)) = 4
  exact_mod_cast ideal_rational_strength i

theorem ideal_profile_squares (i : Fin 4) : (∑ h, (idealProfile i h)^2) = 4 := by
  change (∑ h, (idealProfileQ i h : ℝ)^2) = 4
  exact_mod_cast ideal_rational_squares i

theorem ideal_profile_overlap (k : Fin 3) :
    (∑ h, idealProfile 0 h*idealProfile (concurrent k) h) = 2*(k.val : ℝ) := by
  change (∑ h, (idealProfileQ 0 h : ℝ)*(idealProfileQ (concurrent k) h : ℝ)) = _
  exact_mod_cast ideal_rational_overlap k

theorem ideal_profile_norm (i : Fin 4) : profileNorm (idealProfile i) = 2 := by
  rw [profileNorm,ideal_profile_squares]
  norm_num

theorem ideal_profile_cosine (k : Fin 3) :
    profileCosine (idealProfile 0) (idealProfile (concurrent k)) = (k.val : ℝ)/2 := by
  rw [profileCosine,ideal_profile_norm,ideal_profile_norm,ideal_profile_overlap]
  ring

/-- Actual noisy profiles are close to the declared ideal profiles; no
exact noisy orthogonality or exact equality of profile strengths is claimed. -/
theorem outgoing_error {W : Fin 18 → Fin 18 → ℝ} {δ : ℝ}
    (hW : ∀ i j, |W i j-mainBank.matrix i j| ≤ δ) (i : Fin 4) (h : Fin 8) :
    |outgoing W i h-idealProfile i h| ≤ 2*δ := by
  rw [← ideal_profile_as_outgoing,outgoing_pair,outgoing_pair]
  have h0 := (abs_max_sub_max_le_abs (W (associate h) (sourceCopy i 0))
    (mainBank.matrix (associate h) (sourceCopy i 0)) 0).trans (hW _ _)
  have h1 := (abs_max_sub_max_le_abs (W (associate h) (sourceCopy i 1))
    (mainBank.matrix (associate h) (sourceCopy i 1)) 0).trans (hW _ _)
  rw [show max (W (associate h) (sourceCopy i 0)) 0+max (W (associate h) (sourceCopy i 1)) 0-
      (max (mainBank.matrix (associate h) (sourceCopy i 0)) 0+
        max (mainBank.matrix (associate h) (sourceCopy i 1)) 0) =
      (max (W (associate h) (sourceCopy i 0)) 0-max (mainBank.matrix (associate h) (sourceCopy i 0)) 0)+
      (max (W (associate h) (sourceCopy i 1)) 0-max (mainBank.matrix (associate h) (sourceCopy i 1)) 0) by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem taught_profile_error (X : PhysicalGlobalData 18 1 Unit Unit) (ht : Taught mainBank X)
    (i : Fin 4) (h : Fin 8) :
    |outgoing (mindRelation (X.state (trainEnd mainBank))) i h-idealProfile i h| < gamma := by
  have hh := outgoing_error (δ := gamma/4) (W := mindRelation (X.state (trainEnd mainBank))) (fun r s ↦ by
    simpa only [Bank.matrix,(edge_decode r s).1,(edge_decode r s).2] using
      (ht.bank_error (edgeIndex r s)).le) i h
  have := gamma_pos
  linarith

end
end MindFormal.OverlapSource
