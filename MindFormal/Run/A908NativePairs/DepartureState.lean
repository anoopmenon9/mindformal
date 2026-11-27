import MindFormal.Run.A908NativePairs.DepartureDrift
set_option linter.style.header false

/-! 04.12 (7)–(8) on full states: the equilibrium z*, the real
eigenvector e of (4) with unit activity component and sup norm one,
the derivative J of (3) as a linear map on all five coordinates, and the
Lipschitz (L=5) and second-order (K₂=16) bounds of the complete assembled
drift on the sup box of radius 1/200. -/

namespace MindFormal.A908NativePairs
noncomputable section
open MindFormal.CompanionNoisePilot

abbrev DepIndex := CoordinateIndex (Fin 1) 2 Unit Unit
abbrev DepVecState := MindState (Fin 1) 2 Unit Unit

theorem dep_coord_cases (P : DepIndex → Prop) (hW : P (.inl (0, 0))) (hx : P (.inr (.inl 0)))
    (hv : ∀ b : Fin 2, P (.inr (.inr (.inl (0, b, ()))))) (hr : P (.inr (.inr (.inr (0, ())))))
    (c : DepIndex) : P c := by
  rcases c with ⟨i, j⟩ | i | ⟨i, b, u⟩ | ⟨i, l⟩
  · fin_cases i; fin_cases j; exact hW
  · fin_cases i; exact hx
  · fin_cases i; cases u; exact hv b
  · fin_cases i; cases l; exact hr

/-- The printed equilibrium z*: x=r=1/4, W=26/125, v=0. -/
def depStar : DepVecState := fun c ↦ match c with
  | .inl _ => 26 / 125
  | .inr (.inl _) => 1 / 4
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => 1 / 4

/-- The real eigenvector of (4) with unit activity component. -/
def depVec (m μ : ℝ) : DepVecState := fun c ↦ match c with
  | .inl _ => depEW m μ
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => depEr μ

/-- The derivative J of the full drift at z*, every coordinate. -/
def depLin (m : ℝ) (h : DepVecState) : DepVecState := fun c ↦ match c with
  | .inl _ => depLW m (depW h) (depX h) (depR h)
  | .inr (.inl _) => depLx (depW h) (depX h) (depR h)
  | .inr (.inr (.inl (_, b, _))) => depLv (depV h b)
  | .inr (.inr (.inr _)) => depLr (depX h) (depR h)

/-- The full drift in scalar form, every coordinate. -/
def depFull (m : ℝ) (s : DepVecState) : DepVecState := fun c ↦ match c with
  | .inl _ => depFW m (depW s) (depX s) (depR s)
  | .inr (.inl _) => depFx (depW s) (depX s) (depR s)
  | .inr (.inr (.inl (_, b, _))) => depFv (depX s) (depR s) (depV s b)
  | .inr (.inr (.inr _)) => depFr (depX s) (depR s)

theorem dep_norm_le_iff {s : DepVecState} {r : ℝ} (hr : 0 ≤ r) :
    ‖s‖ ≤ r ↔ |depW s| ≤ r ∧ |depX s| ≤ r ∧ |depV s 0| ≤ r ∧ |depV s 1| ≤ r ∧ |depR s| ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _, h _⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    apply dep_coord_cases
    · exact h1
    · exact h2
    · intro b; fin_cases b
      · exact h3
      · exact h4
    · exact h5

theorem dep_coord_le (s : DepVecState) (c : DepIndex) : |s c| ≤ ‖s‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm s c

/-- Within sup distance 1/200 of z*, a state lies in the box. -/
theorem depState_of_near {s : DepVecState} (h : ‖s - depStar‖ ≤ 1 / 200) : DepState s := by
  have hc (c : DepIndex) : |s c - depStar c| ≤ 1 / 200 :=
    (dep_coord_le (s - depStar) c).trans h
  exact ⟨by simpa [depStar] using hc (.inl (0, 0)), by simpa [depStar] using hc (.inr (.inl 0)),
    by simpa [depStar] using hc (.inr (.inr (.inl (0, 0, ())))),
    by simpa [depStar] using hc (.inr (.inr (.inl (0, 1, ())))),
    by simpa [depStar] using hc (.inr (.inr (.inr (0, ()))))⟩

/-- On the box the complete assembled drift is the scalar drift. -/
theorem dep_assembled_eq (m : ℝ) {s : DepVecState} (B : DepState s) :
    assembledDrift (depData m) 0 (fun _ ↦ 1) s = depFull m s := by
  funext c
  revert c
  apply dep_coord_cases
  · exact dep_drift_W m s
  · exact dep_drift_x m B
  · intro b; exact dep_drift_v m s b
  · exact dep_drift_r m s

theorem depStar_mem : DepState depStar :=
  depState_of_near (by simp)

theorem depFull_star (m : ℝ) : depFull m depStar = 0 := by
  have h := dep_equilibrium m
  funext c
  revert c
  apply dep_coord_cases
  · simpa [depFull, depStar] using h.2.2.1
  · simpa [depFull, depStar] using h.1
  · intro b; simp [depFull, depStar, depFv]
  · simpa [depFull, depStar] using h.2.1

/-- (8), first half: L=5 for the complete drift on the box. -/
theorem depFull_lip {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) {s s' : DepVecState}
    (B : DepState s) (B' : DepState s') :
    ‖depFull m s - depFull m s'‖ ≤ 5 * ‖s - s'‖ := by
  have hd (c : DepIndex) : |s c - s' c| ≤ ‖s - s'‖ := dep_coord_le (s - s') c
  have dW := hd (.inl (0, 0))
  have dx := hd (.inr (.inl 0))
  have dr := hd (.inr (.inr (.inr (0, ()))))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro c
  rw [Real.norm_eq_abs]
  revert c
  apply dep_coord_cases
  · exact depFW_lip hm hm1 B B' dW dx dr
  · exact depFx_lip B B' dW dx dr
  · intro b
    have dv := hd (.inr (.inr (.inl (0, b, ()))))
    have hv' : |depV s' b| ≤ 1 / 200 := by fin_cases b; exacts [B'.v₀, B'.v₁]
    exact depFv_lip B.x B.r B'.x B'.r hv' dx dr dv
  · exact depFr_lip dx dr

/-- (8), second half: K₂=16 for the complete drift around z*. -/
theorem depFull_taylor {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) {h : DepVecState}
    (hh : ‖h‖ ≤ 1 / 200) :
    ‖depFull m (depStar + h) - depLin m h‖ ≤ 16 * ‖h‖ ^ 2 := by
  have hd (c : DepIndex) : |h c| ≤ ‖h‖ := dep_coord_le h c
  have dW := hd (.inl (0, 0))
  have dx := hd (.inr (.inl 0))
  have dr := hd (.inr (.inr (.inr (0, ()))))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro c
  rw [Real.norm_eq_abs]
  revert c
  apply dep_coord_cases
  · simpa [depFull, depLin, depStar] using depFW_taylor hm hm1 hh dW dx dr
  · simpa [depFull, depLin, depStar] using depFx_taylor hh dW dx dr
  · intro b
    have dv := hd (.inr (.inr (.inl (0, b, ()))))
    simpa [depFull, depLin, depStar] using depFv_taylor hh dv dx dr
  · have e : depFr (depX (depStar + h)) (depR (depStar + h)) - depLr (depX h) (depR h) = 0 := by
      simp only [depX_apply, depR_apply, Pi.add_apply, depFr, depLr, depStar]; ring
    simp only [Pi.sub_apply, depFull, depLin]
    rw [e, abs_zero]
    positivity

theorem depLin_smul (m a : ℝ) (h : DepVecState) : depLin m (a • h) = a • depLin m h := by
  funext c
  revert c
  apply dep_coord_cases
  · simp [depLin, depLW]; ring
  · simp [depLin, depLx]; ring
  · intro b; simp [depLin, depLv]; ring
  · simp [depLin, depLr]; ring

/-- J e = μ e at a positive root μ of (4), every coordinate. -/
theorem depLin_eigen {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hroot : depChar m μ = 0) :
    depLin m (depVec m μ) = μ • depVec m μ := by
  have h := dep_eigen hm hμ hroot
  funext c
  revert c
  apply dep_coord_cases
  · simpa [depLin, depVec] using h.2.2.1
  · simpa [depLin, depVec] using h.1
  · intro b; simp [depLin, depVec, depLv]
  · simpa [depLin, depVec] using h.2.1

theorem depVec_norm {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) : ‖depVec m μ‖ = 1 := by
  apply le_antisymm
  · rw [dep_norm_le_iff zero_le_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [depVec] using depEW_abs_le hm hμ
    · simp [depVec]
    · simp [depVec]
    · simp [depVec]
    · simpa [depVec, abs_of_pos (depEr_pos hμ)] using depEr_le hμ
  · simpa [depVec] using dep_coord_le (depVec m μ) (.inr (.inl 0))

end
end MindFormal.A908NativePairs
