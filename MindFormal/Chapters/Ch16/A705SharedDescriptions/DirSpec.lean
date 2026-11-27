import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairMind

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: the native two-bit pair with the quantities of the clause as parameters. Each mind
keeps the pair's three contents, two value kinds, one horizon, one trace rate, its own original
sources, the drive, the presence and the delivery; the parameters are the learning-rate scale
`lam` (value rates `lam·(1,2)` and `lam·(2,1)`), the value horizon `tau`, the write gain
`gF + Σ_b gW·min(|δ_b|, gC)`, the weight `cv` of value kind 1 in the action read, the awareness
bar, the action bar and the loading `lv` of the value coordinates on their sources. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set RationalMind
open scoped NNReal

/-- The varied quantities. -/
structure DirParams where
  lam : ℚ
  tau : ℚ
  gF : ℚ
  gW : ℚ
  gC : ℚ
  cv : ℚ
  bar : ℚ
  act : ℚ
  lv : ℚ

/-- Mind `k`'s loading: its own source on each coordinate, value coordinates weighted `lv`. -/
def dirLoading (lv : ℚ) (k : Bool) (c : CoordinateIndex (Fin 3) 2 Unit Unit) (j : Fin 36) : ℚ :=
  (match c with
    | .inr (.inr (.inl _)) => lv
    | _ => 1) * pairLoading k c j

/-- Mind `k` of the pair at parameters `P`. -/
def dirData (P : DirParams) (k : Bool) : RationalMind 3 2 Unit Unit (Fin 36) :=
  { pairData k with
    η := fun b ↦ P.lam * (if k then (if b = 0 then 2 else 1) else (if b = 0 then 1 else 2))
    τ := fun _ ↦ P.tau
    gainFloor := P.gF
    gainWeight := fun _ _ ↦ P.gW
    gainCap := P.gC
    outputValue := fun b _ ↦ if b = 1 then P.cv else 0
    awarenessBar := P.bar
    actionBar := P.act
    loading := dirLoading P.lv k }

/-- Mind `k` of the base pair with awareness bar `α`: the 19.29.21 mind except for its bar. -/
def baseData (α : ℚ) (k : Bool) : RationalMind 3 2 Unit Unit (Fin 36) :=
  { pairData k with awarenessBar := α }

theorem baseData_drift (α : ℚ) (k : Bool) (h : (baseData α k).Admissible) :
    (baseData α k).drift h = pairDrift k := rfl

variable (P : DirParams) (k : Bool) (h : (dirData P k).Admissible)

theorem dir_nu : ((dirData P k).drift h).activity.ν = 4 := by
  change ((4 : ℚ) : ℝ) = 4; norm_num

theorem dir_sigma : ((dirData P k).drift h).activity.σ = 1 := by
  change ((1 : ℚ) : ℝ) = 1; norm_num

theorem dir_g : ((dirData P k).drift h).activity.g = 13 / 100000 := by
  change ((13 / 100000 : ℚ) : ℝ) = 13 / 100000; norm_num

theorem dir_beta : ((dirData P k).drift h).β = 1 / 2 := by
  change ((1 / 2 : ℚ) : ℝ) = 1 / 2; norm_num

theorem dir_rate (l : Unit) : ((dirData P k).drift h).rate l = 8 := by
  change ((8 : ℚ) : ℝ) = 8; norm_num

theorem dir_tau (t : Unit) : ((dirData P k).drift h).τ t = P.tau := rfl

theorem dir_eta (b : Fin 2) : ((dirData P k).drift h).η b =
    P.lam * (if k then (if b = 0 then 2 else 1) else (if b = 0 then 1 else 2)) := by
  change ((P.lam * (if k then (if b = 0 then 2 else 1) else (if b = 0 then 1 else 2)) : ℚ) : ℝ) = _
  split_ifs <;> push_cast <;> ring

theorem dir_drive (u q : ℝ) (v : Fin 2 → Unit → ℝ) :
    ((dirData P k).drift h).drive u q v = u + q / 10 ^ 8 := by
  change ((1 : ℚ) : ℝ) * u + ((1 / 10 ^ 8 : ℚ) : ℝ) * q = _
  push_cast; ring

theorem dir_residue (r : Unit → ℝ) : ((dirData P k).drift h).residue r = 0 := by
  change ∑ l : Unit, ((0 : ℚ) : ℝ) * r l = 0
  simp

theorem dir_presence (r : Unit → ℝ) : ((dirData P k).drift h).presence r = r () := by
  change ∑ l : Unit, ((1 : ℚ) : ℝ) * r l = r ()
  simp

theorem dir_psi (z : ℝ) : ((dirData P k).drift h).transform.ψ z = max z 0 := rfl

theorem dir_gain (z : Unit → Fin 2 → ℝ) :
    ((dirData P k).drift h).gain z = P.gF + P.gW * (min (z () 0) P.gC + min (z () 1) P.gC) := by
  change (P.gF : ℝ) + ∑ t : Unit, ∑ b : Fin 2, (P.gW : ℝ) * min (z t b) P.gC = _
  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two, PUnit.default_eq_unit]
  ring

theorem dir_presenceDerivative (r : Unit → ℝ) (hr : 0 ≤ r) (l : Unit) :
    ((dirData P k).drift h).presenceDerivative r l = 1 := by
  rw [presenceDerivative_eq _ h r hr l]
  change ((1 : ℚ) : ℝ) = 1; norm_num

theorem dir_presenceRate (s : MindState (Fin 3) 2 Unit Unit) (hs : ∀ i l, 0 ≤ mindTrace s i l)
    (j : Fin 3) :
    assembledPresenceRate ((dirData P k).drift h) s j = 8 * (mindActivity s j - mindTrace s j ()) := by
  unfold assembledPresenceRate
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rw [dir_presenceDerivative P k h _ (fun l ↦ hs j l), dir_rate]
  ring

theorem dir_reward (u : Fin 3 → ℝ) (b : Fin 2) :
    ((dirData P k).drift h).reward u b = u ⟨b.val, by omega⟩ / 10 := by
  change ∑ i : {i : Fin 3 // i ∈ ({0, 1} : Finset (Fin 3))},
    ((if b.val = i.val.val then (1 / 10 : ℚ) else 0 : ℚ) : ℝ) * u i.val = _
  have hb : b.val < 2 := b.isLt
  have hmem : (⟨b.val, by omega⟩ : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by
    fin_cases b <;> simp
  rw [Finset.sum_eq_single ⟨⟨b.val, by omega⟩, hmem⟩]
  · simp; ring
  · intro i _ hi
    have : i.val.val ≠ b.val := fun h ↦ hi (Subtype.ext (Fin.ext h))
    simp [Ne.symm this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dir_response (z : Fin 2 → ℝ) (b : Fin 2) : ((dirData P k).drift h).response z b = z b := by
  change ∑ b' : Fin 2, ((if b = b' then (1 : ℚ) else 0 : ℚ) : ℝ) * z b' = z b
  fin_cases b <;> simp [Fin.sum_univ_two]

/-- III's surprise of kind `b` on a state with nonnegative traces, written out. -/
theorem dir_residual (u : Fin 3 → ℝ) (s : MindState (Fin 3) 2 Unit Unit)
    (hs : ∀ i l, 0 ≤ mindTrace s i l) (b : Fin 2) :
    assembledResidual ((dirData P k).drift h) u s () b = u ⟨b.val, by omega⟩ / 10 +
      ∑ j, (8 * (mindActivity s j - mindTrace s j ()) - mindTrace s j () / P.tau) * mindValue s j b () := by
  unfold assembledResidual
  rw [dir_reward]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dir_presenceRate P k h s hs, dir_presence, dir_tau]

/-- III's value drift of content `i`, kind `b`. -/
theorem dir_value_drift (u q : Fin 3 → ℝ) (s : MindState (Fin 3) 2 Unit Unit)
    (i : Fin 3) (b : Fin 2) :
    assembledDrift ((dirData P k).drift h) u q s (.inr (.inr (.inl (i, b, ())))) =
      mindTrace s i () * ((dirData P k).drift h).η b *
        assembledResidual ((dirData P k).drift h) u s () b := by
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
  rw [dir_presence, dir_response]

/-- The gain lies between the floor and the floor plus both capped weights. -/
theorem dir_gain_range (hW : 0 ≤ P.gW) (hC : 0 ≤ P.gC) (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    (P.gF : ℝ) ≤ ((dirData P k).drift h).gain z ∧
      ((dirData P k).drift h).gain z ≤ P.gF + 2 * P.gW * P.gC := by
  rw [dir_gain]
  have hW' : (0 : ℝ) ≤ P.gW := by exact_mod_cast hW
  have hC' : (0 : ℝ) ≤ P.gC := by exact_mod_cast hC
  have h0 := hz () 0
  have h1 := hz () 1
  simp only [Pi.zero_apply] at h0 h1
  have a0 : 0 ≤ min (z () 0) (P.gC : ℝ) := le_min h0 hC'
  have a1 : 0 ≤ min (z () 1) (P.gC : ℝ) := le_min h1 hC'
  have b0 : min (z () 0) (P.gC : ℝ) ≤ P.gC := min_le_right _ _
  have b1 : min (z () 1) (P.gC : ℝ) ≤ P.gC := min_le_right _ _
  constructor <;> nlinarith

end
end MindFormal.A705SharedDescriptions
