import MindFormal.Tools.A705SharedDescriptions.Carvings

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.openClassical false

/-! MT1.6: the exact release of an actually acquired common cut. With old
private carvings `P, Q` and a common cut `D`, the new private carvings are
exactly `P ∨ D` and `Q ∨ D` (Mathlib's `⊓`). The new common carving's block
count exceeds the cut's own subdivision `B` of the old meet by
`∑_K (|K| - 1 - rank L_K)`, with `L_K` the Laplacian of the induced private
graph on `K ∈ B` (external edges and their degrees deleted), and
`0 ≤ E ≤ N - |B| ≤ N - |D|`. The odd/even cut on the alternating pair
carvings of `N ≥ 3` labels releases exactly `N - 2` extra dimensions. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Classical SimpleGraph

variable {X : Type*} [Fintype X]

/-- The private graph: distinct labels sharing a private `P` or `Q` block. -/
def cutGraph (P Q : Setoid X) : SimpleGraph X := SimpleGraph.fromRel fun z z' ↦ P z z' ∨ Q z z'

omit [Fintype X] in
theorem cutGraph_adj (P Q : Setoid X) (z z' : X) :
    (cutGraph P Q).Adj z z' ↔ z ≠ z' ∧ (P z z' ∨ Q z z') := by
  rw [cutGraph, fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, h.elim (fun h ↦ Or.inl (P.symm h)) (fun h ↦ Or.inr (Q.symm h))⟩
  · rintro ⟨hne, h⟩; exact ⟨hne, Or.inl h⟩

/-- The labels of one block. -/
def classSet (B : Setoid X) (c : Quotient B) : Set X := {z | Quotient.mk B z = c}

/-- The induced private graph on one block of `B`. -/
abbrev blockGraph (P Q B : Setoid X) (c : Quotient B) : SimpleGraph (classSet B c) :=
  (cutGraph P Q).induce (classSet B c)

omit [Fintype X] in
/-- The common carving's blocks are the private graph's components. -/
theorem common_iff_reachable (R S : Setoid X) (z z' : X) :
    (R ⊔ S) z z' ↔ (cutGraph R S).Reachable z z' := by
  constructor
  · intro h
    rw [Setoid.sup_eq_eqvGen] at h
    induction h with
    | rel a b hab =>
      by_cases hne : a = b
      · subst hne; exact Reachable.refl _
      · exact Adj.reachable ((cutGraph_adj R S a b).mpr ⟨hne, hab⟩)
    | refl => exact Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact (R ⊔ S).refl _
    | @tail b c _ hab ih =>
      exact (R ⊔ S).trans ih (((cutGraph_adj R S b c).mp hab).2.elim
        (fun h ↦ (le_sup_left : R ≤ R ⊔ S) h) (fun h ↦ (le_sup_right : S ≤ R ⊔ S) h))

omit [Fintype X] in
/-- Within one block of a carving `B` with `P ∨ D, Q ∨ D ≤ B ≤ D`, the new
common carving relates two labels exactly when the induced private graph
connects them. -/
theorem new_common_iff (P Q D B : Setoid X) (hPB : P ⊓ D ≤ B) (hQB : Q ⊓ D ≤ B) (hBD : B ≤ D)
    (c : Quotient B) (z z' : classSet B c) :
    ((P ⊓ D) ⊔ (Q ⊓ D)) z.1 z'.1 ↔ (blockGraph P Q B c).Reachable z z' := by
  constructor
  · intro h
    have h' := (common_iff_reachable _ _ _ _).mp h
    rw [reachable_iff_reflTransGen] at h'
    obtain ⟨z, hz⟩ := z
    obtain ⟨z', hz'⟩ := z'
    simp only at h'
    clear h
    revert hz'
    induction h' with
    | refl => intro _; exact Reachable.refl _
    | @tail y y' _ hab ih =>
      intro hz'
      have hab' := (cutGraph_adj _ _ y y').mp hab
      have hBy : B y y' := hab'.2.elim (fun h ↦ hPB h) (fun h ↦ hQB h)
      have hy : y ∈ classSet B c := by
        change Quotient.mk B y = c
        rw [← hz']; exact Quotient.sound hBy
      refine (ih hy).trans (Adj.reachable ?_)
      change (cutGraph P Q).Adj y y'
      exact (cutGraph_adj P Q y y').mpr
        ⟨hab'.1, hab'.2.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Setoid.refl' _ _
    | @tail u v _ hab ih =>
      have huv : B u.1 v.1 := by
        have h1 : Quotient.mk B u.1 = Quotient.mk B v.1 := u.2.trans v.2.symm
        exact Quotient.exact h1
      have hD : D u.1 v.1 := Setoid.le_def.mp hBD huv
      have hab' : (cutGraph P Q).Adj u.1 v.1 := hab
      refine ((P ⊓ D) ⊔ (Q ⊓ D)).trans ih ?_
      exact ((cutGraph_adj P Q _ _).mp hab').2.elim
        (fun h ↦ (le_sup_left : P ⊓ D ≤ _) ⟨h, hD⟩) (fun h ↦ (le_sup_right : Q ⊓ D ≤ _) ⟨h, hD⟩)

/-- The new common blocks inside one block of `B` are its induced graph's
components. -/
theorem fiber_card (P Q D B : Setoid X) (hPB : P ⊓ D ≤ B) (hQB : Q ⊓ D ≤ B) (hBD : B ≤ D)
    (c : Quotient B) :
    Fintype.card {d : Quotient ((P ⊓ D) ⊔ (Q ⊓ D)) //
        Quotient.map' id (fun _ _ h ↦ (sup_le hPB hQB : (P ⊓ D) ⊔ (Q ⊓ D) ≤ B) h) d = c} =
      Fintype.card (blockGraph P Q B c).ConnectedComponent := by
  let f : (blockGraph P Q B c).ConnectedComponent →
      {d : Quotient ((P ⊓ D) ⊔ (Q ⊓ D)) //
        Quotient.map' id (fun _ _ h ↦ (sup_le hPB hQB : (P ⊓ D) ⊔ (Q ⊓ D) ≤ B) h) d = c} :=
    ConnectedComponent.lift (fun v ↦ ⟨Quotient.mk _ v.1, v.2⟩) (fun v w p _ ↦ by
      apply Subtype.ext
      exact Quotient.sound ((new_common_iff P Q D B hPB hQB hBD c v w).mpr ⟨p⟩))
  symm
  apply Fintype.card_of_bijective (f := f)
  constructor
  · intro a b hab
    induction a using ConnectedComponent.ind with
    | h v =>
      induction b using ConnectedComponent.ind with
      | h w =>
        apply ConnectedComponent.sound
        have : (Quotient.mk _ v.1 : Quotient ((P ⊓ D) ⊔ (Q ⊓ D))) = Quotient.mk _ w.1 :=
          congrArg Subtype.val hab
        exact (new_common_iff P Q D B hPB hQB hBD c v w).mp (Quotient.exact this)
  · rintro ⟨d, hd⟩
    induction d using Quotient.inductionOn with
    | h z =>
      have hz : z ∈ classSet B c := hd
      exact ⟨(blockGraph P Q B c).connectedComponentMk ⟨z, hz⟩, rfl⟩

/-- Each component count is the block size less the Laplacian's rank. -/
theorem components_rank {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Fintype.card G.ConnectedComponent : ℤ) = Fintype.card V - (lapMatrix ℝ G).rank := by
  rw [card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix, Matrix.rank, ← Matrix.toLin'_apply']
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (lapMatrix ℝ G))
  rw [Module.finrank_fintype_fun_eq_card] at this
  omega

/-- The new common carving's block count is the sum over the blocks of `B`
of their induced graphs' component counts. -/
theorem common_count (P Q D B : Setoid X) (hPB : P ⊓ D ≤ B) (hQB : Q ⊓ D ≤ B) (hBD : B ≤ D) :
    Fintype.card (Quotient ((P ⊓ D) ⊔ (Q ⊓ D))) =
      ∑ c : Quotient B, Fintype.card (blockGraph P Q B c).ConnectedComponent := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.map' id
    (fun _ _ h ↦ (sup_le hPB hQB : (P ⊓ D) ⊔ (Q ⊓ D) ≤ B) h))), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun c _ ↦ fiber_card P Q D B hPB hQB hBD c

/-- MT1.6 for an actually acquired common cut `D`: the new private carvings
are exactly `P ∨ D` and `Q ∨ D` (`P' = P ⊓ D`, `Q' = Q ⊓ D`), `B` is the
cut's own subdivision of the old meet. -/
theorem shared_cut_excess (P Q D P' Q' B : Setoid X) (hP' : P' = P ⊓ D) (hQ' : Q' = Q ⊓ D)
    (hB : B = commonCarving P Q ⊓ D) :
    commonCarving P' Q' ≤ B ∧
      ((Fintype.card (Quotient (commonCarving P' Q')) : ℤ) - Fintype.card (Quotient B) =
        ∑ c : Quotient B, ((Fintype.card (classSet B c) : ℤ) - 1 -
          (lapMatrix ℝ (blockGraph P Q B c)).rank)) ∧
      0 ≤ (Fintype.card (Quotient (commonCarving P' Q')) : ℤ) - Fintype.card (Quotient B) ∧
      (Fintype.card (Quotient (commonCarving P' Q')) : ℤ) - Fintype.card (Quotient B) ≤
        Fintype.card X - Fintype.card (Quotient B) ∧
      (Fintype.card X : ℤ) - Fintype.card (Quotient B) ≤ Fintype.card X - Fintype.card (Quotient D) ∧
      Fintype.card (Quotient (commonCarving P' Q')) ≤
        min (Fintype.card (Quotient P')) (Fintype.card (Quotient Q')) := by
  have hPB : P ⊓ D ≤ B := by rw [hB]; exact inf_le_inf_right D le_sup_left
  have hQB : Q ⊓ D ≤ B := by rw [hB]; exact inf_le_inf_right D le_sup_right
  have hBD : B ≤ D := by rw [hB]; exact inf_le_right
  have hle : commonCarving P' Q' ≤ B := by rw [hP', hQ']; exact sup_le hPB hQB
  have hcount := common_count P Q D B hPB hQB hBD
  rw [← hP', ← hQ'] at hcount
  have hterm : ∀ c : Quotient B, (Fintype.card (blockGraph P Q B c).ConnectedComponent : ℤ) =
      Fintype.card (classSet B c) - (lapMatrix ℝ (blockGraph P Q B c)).rank := fun c ↦
    components_rank _
  have hpos : ∀ c : Quotient B, 1 ≤ Fintype.card (blockGraph P Q B c).ConnectedComponent := by
    intro c
    exact Fintype.card_pos_iff.mpr
      ⟨(blockGraph P Q B c).connectedComponentMk ⟨c.out, Quotient.out_eq c⟩⟩
  have hBc : Fintype.card (Quotient B) ≤ Fintype.card (Quotient (commonCarving P' Q')) := by
    change _ ≤ Fintype.card (Quotient (P' ⊔ Q'))
    rw [hcount]
    calc Fintype.card (Quotient B) = ∑ _c : Quotient B, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun c _ ↦ hpos c
  have hN : Fintype.card (Quotient (commonCarving P' Q')) ≤ Fintype.card X :=
    Fintype.card_quotient_le _
  have hD : Fintype.card (Quotient D) ≤ Fintype.card (Quotient B) := card_quotient_le_of_le hBD
  refine ⟨hle, ?_, by omega, by omega, by omega, (common_card _ _).1⟩
  change ((Fintype.card (Quotient (P' ⊔ Q')) : ℕ) : ℤ) - _ = _
  rw [hcount, Nat.cast_sum]
  have : (Fintype.card (Quotient B) : ℤ) = ∑ _c : Quotient B, (1 : ℤ) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hterm c]; ring

/-! The sharp case: labels `0,…,N-1`; `P` pairs `{0,1},{2,3},…`, `Q` pairs
`{1,2},{3,4},…`, unpaired endpoints singletons; the cut is odd/even. -/

/-- `P`: the pairs `{2k, 2k+1}`. -/
def pairsP (N : ℕ) : Setoid (Fin N) := Setoid.ker fun z : Fin N ↦ z.val / 2
/-- `Q`: the pairs `{2k+1, 2k+2}`. -/
def pairsQ (N : ℕ) : Setoid (Fin N) := Setoid.ker fun z : Fin N ↦ (z.val + 1) / 2
/-- The odd/even cut. -/
def parityCut (N : ℕ) : Setoid (Fin N) := Setoid.ker fun z : Fin N ↦ z.val % 2

theorem path_common (N : ℕ) (h0 : 0 < N) : ∀ z : Fin N, (pairsP N ⊔ pairsQ N) ⟨0, h0⟩ z := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Setoid.refl' _ _
  | succ k ih =>
    refine (pairsP N ⊔ pairsQ N).trans (ih (by omega)) ?_
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact (le_sup_left : pairsP N ≤ _) (by change k / 2 = (k + 1) / 2; omega)
    · exact (le_sup_right : pairsQ N ≤ _) (by change (k + 1) / 2 = (k + 1 + 1) / 2; omega)

theorem pairs_cut_discrete (N : ℕ) :
    pairsP N ⊓ parityCut N = ⊥ ∧ pairsQ N ⊓ parityCut N = ⊥ := by
  refine ⟨eq_bot_iff.mpr ?_, eq_bot_iff.mpr ?_⟩ <;> rw [Setoid.le_def] <;>
    intro a b h <;> obtain ⟨h1, h2⟩ := h <;> rw [Setoid.bot_def] <;> apply Fin.ext
  · change a.val / 2 = b.val / 2 at h1
    change a.val % 2 = b.val % 2 at h2
    omega
  · change (a.val + 1) / 2 = (b.val + 1) / 2 at h1
    change a.val % 2 = b.val % 2 at h2
    omega

/-- MT1.6 is sharp: one binary cut on `N ≥ 3` labels takes the old common
dimension `1` and the cut's baseline `2` to the new common dimension `N`,
total increase `N - 1` and extra release exactly `N - 2`. -/
theorem sharp_excess (N : ℕ) (hN : 3 ≤ N) :
    Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N))) = 1 ∧
      Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N) ⊓ parityCut N)) = 2 ∧
      Fintype.card (Quotient (commonCarving (pairsP N ⊓ parityCut N) (pairsQ N ⊓ parityCut N))) = N ∧
      ((Fintype.card (Quotient (commonCarving (pairsP N ⊓ parityCut N) (pairsQ N ⊓ parityCut N))) : ℤ) -
          Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N) ⊓ parityCut N)) = N - 2) ∧
      ((Fintype.card (Quotient (commonCarving (pairsP N ⊓ parityCut N) (pairsQ N ⊓ parityCut N))) : ℤ) -
          Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N))) = N - 1) := by
  have h0 : 0 < N := by omega
  have htop : commonCarving (pairsP N) (pairsQ N) = ⊤ := by
    apply eq_top_iff.mpr
    rw [Setoid.le_def]
    intro a b _
    exact (pairsP N ⊔ pairsQ N).trans ((pairsP N ⊔ pairsQ N).symm (path_common N h0 a))
      (path_common N h0 b)
  have h1 : Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N))) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨Quotient.mk _ ⟨0, h0⟩, fun c ↦ ?_⟩
    induction c using Quotient.inductionOn with
    | h z =>
      apply Quotient.sound
      change commonCarving (pairsP N) (pairsQ N) z ⟨0, h0⟩
      rw [htop]; trivial
  have h2 : Fintype.card (Quotient (commonCarving (pairsP N) (pairsQ N) ⊓ parityCut N)) = 2 := by
    rw [htop, top_inf_eq]
    let e : Quotient (parityCut N) ≃ Fin 2 :=
      { toFun := Quotient.lift (fun z : Fin N ↦ (⟨z.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2))
          (fun a b h ↦ Fin.ext h)
        invFun := fun i ↦ Quotient.mk _ ⟨i.val, by omega⟩
        left_inv := fun c ↦ by
          induction c using Quotient.inductionOn with
          | h z =>
            apply Quotient.sound
            change _ % 2 = _ % 2
            exact Nat.mod_mod _ _
        right_inv := fun i ↦ by
          apply Fin.ext
          change i.val % 2 = i.val
          exact Nat.mod_eq_of_lt i.isLt }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have h3 : Fintype.card (Quotient (commonCarving (pairsP N ⊓ parityCut N)
      (pairsQ N ⊓ parityCut N))) = N := by
    obtain ⟨hp, hq⟩ := pairs_cut_discrete N
    rw [hp, hq, commonCarving, sup_idem]
    have hbij : Function.Bijective (Quotient.mk (⊥ : Setoid (Fin N))) := by
      refine ⟨fun a b h ↦ ?_, fun c ↦ Quotient.exists_rep c |>.imp fun _ h ↦ h⟩
      have : (⊥ : Setoid (Fin N)) a b := Quotient.exact h
      rwa [Setoid.bot_def] at this
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [h3, h2]; push_cast; ring
  · rw [h3, h1]; push_cast; ring

end
end MindFormal.A705SharedDescriptions
