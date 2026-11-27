import MindFormal.Example.PageReductions.RoleWorld
set_option linter.style.header false

/-! TR3's literal role-exposing demonstrations: five ordered words and a
three-content demonstration. Old pairs, fresh atoms and role ports are
disjoint represented contents; the address map treats both roles equally. -/
namespace MindFormal.PageReductions.Role
noncomputable section
open Set MeasureTheory Page
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N n : ℕ}

abbrev Labels (n : ℕ) := Fin 7 ⊕ (Fin n × Fin 2)

def sentence (ports : Labels n ↪ Fin N) (pair : Fin 2 → Fin N) (r : Fin 5) : Fin N :=
  if r = 0 then ports (.inl 0) else if r = 1 then pair 0 else
    if r = 2 then ports (.inl 1) else if r = 3 then pair 1 else pair 0

def oldPair (ports : Labels n ↪ Fin N) (k : Fin n) (r : Fin 2) : Fin N := ports (.inr (k,r))
def freshPair (ports : Labels n ↪ Fin N) (r : Fin 2) : Fin N := ports (.inl (if r = 0 then 5 else
    6))
def rolePort (ports : Labels n ↪ Fin N) (right : Bool) : Fin N := ports (.inl (if right then 4
    else 3))
def demo (ports : Labels n ↪ Fin N) (k : Fin n) (right : Bool) : Finset (Fin N) :=
  {ports (.inl 2),oldPair ports k (if right then 1 else 0),rolePort ports right}

def mask (U : ℝ) (S : Finset (Fin N)) (i : Fin N) : ℝ := if i ∈ S then U else 0

def display (ports : Labels n ↪ Fin N) (teacher : Fin n → Bool) (U : ℝ)
    (k : Fin (n * 6)) : Fin N → ℝ :=
  let p := finProdFinEquiv.symm k
  if h : p.2.val < 5 then Fading.membershipInput U (sentence ports (oldPair ports p.1) ⟨p.2.val,h⟩)
  else mask U (demo ports p.1 (teacher p.1))

def episodeLength (d de b : ℝ) := 5*d+de+b

def displayStart (d de b : ℝ) (k : Fin (n * 6)) : ℝ :=
  (finProdFinEquiv.symm k).1.val*episodeLength d de b+(finProdFinEquiv.symm k).2.val*d

def displayEnd (d de b : ℝ) (k : Fin (n * 6)) : ℝ :=
  displayStart d de b k+(if (finProdFinEquiv.symm k).2.val < 5 then d else de)

def address (ports : Labels n ↪ Fin N) (i : Fin N) : Fin N :=
  if i = rolePort ports true then freshPair ports 1 else freshPair ports 0

theorem role_ports_distinct (ports : Labels n ↪ Fin N) : rolePort ports false ≠ rolePort ports
    true := by
  simp [rolePort,ports.injective.eq_iff]

theorem address_roles (ports : Labels n ↪ Fin N) (b : Bool) :
    address ports (rolePort ports b) = freshPair ports (if b then 1 else 0) := by
  cases b <;> simp [address,role_ports_distinct]

theorem demo_card (ports : Labels n ↪ Fin N) (k : Fin n) (b : Bool) : (demo ports k b).card = 3
    := by
  cases b <;> simp [demo,oldPair,rolePort,ports.injective.eq_iff]

theorem mask_bounds {U : ℝ} (hU : 0 ≤ U) (S : Finset (Fin N)) (i : Fin N) :
    0 ≤ mask U S i ∧ mask U S i ≤ U := by unfold mask; split_ifs <;> exact ⟨by linarith,by linarith⟩

theorem display_bounds (ports : Labels n ↪ Fin N) (teacher : Fin n → Bool) {U : ℝ}
    (hU : 0 ≤ U) (k : Fin (n * 6)) (i : Fin N) : 0 ≤ display ports teacher U k i ∧ display ports
      teacher U k i ≤ U := by
  unfold display
  split_ifs
  · unfold Fading.membershipInput
    split_ifs <;> exact ⟨by linarith,by linarith⟩
  · exact mask_bounds hU _ _

/-- The printed three-content a_e comes from the complete original pool. -/
theorem demo_target (P : Flat.Parameters N) (ports : Labels n ↪ Fin N) (k : Fin n) (b : Bool)
    {U : ℝ} (ha : 0 < U / (P.activity.σ + 3 * U) - P.activity.g) (i : Fin N) :
    normalizedTarget P.activity.σ P.activity.g (mask U (demo ports k b)) i =
      if i ∈ demo ports k b then U/(P.activity.σ+3*U)-P.activity.g else 0 := by
  have he : (∑ j, mask U (demo ports k b) j) = 3*U := by
    simp [mask,demo_card,Finset.sum_ite_mem]
  unfold normalizedTarget pool
  rw [he]
  by_cases hi : i ∈ demo ports k b
  · simp [mask,hi,max_eq_left ha.le]
  · simp [mask,hi,max_eq_right (neg_nonpos.mpr P.activity.g_pos.le)]

theorem displayStart_nonneg {d de b : ℝ} (hd : 0 ≤ d) (he : 0 ≤ de) (hb : 0 ≤ b)
    (k : Fin (n * 6)) : 0 ≤ displayStart d de b k := by
  unfold displayStart episodeLength
  positivity

theorem display_order {d de b : ℝ} (hd : 0 ≤ d) (he : 0 ≤ de) (k : Fin (n * 6)) :
    displayStart d de b k ≤ displayEnd d de b k := by
  unfold displayEnd
  split_ifs <;> linarith

theorem display_end_episode {d de b : ℝ} (hd : 0 ≤ d) (he : 0 ≤ de) (hb : 0 ≤ b)
    (k : Fin (n * 6)) :
    displayEnd d de b k ≤ ((finProdFinEquiv.symm k).1.val+1)*episodeLength d de b := by
  let p := finProdFinEquiv.symm k
  have hp : (p.2.val:ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ p.2.isLt
  change p.1.val*episodeLength d de b+p.2.val*d+(if p.2.val < 5 then d else de) ≤ _
  split_ifs with h
  · have hj : (p.2.val:ℝ)+1 ≤ 5 := by exact_mod_cast h
    unfold episodeLength
    nlinarith
  · unfold episodeLength
    nlinarith

theorem display_complete {d de b : ℝ} (hd : 0 ≤ d) (he : 0 ≤ de) (hb : 0 ≤ b)
    (k : Fin (n * 6)) : displayEnd d de b k ≤ n*episodeLength d de b := by
  have hk : ((finProdFinEquiv.symm k).1.val:ℝ)+1 ≤ n := by
    exact_mod_cast (finProdFinEquiv.symm k).1.isLt
  exact (display_end_episode hd he hb k).trans
    (mul_le_mul_of_nonneg_right hk (by unfold episodeLength; positivity))

theorem display_disjoint {d de b : ℝ} (hd : 0 < d) (he : 0 < de) (hb : 0 ≤ b) :
    Pairwise fun j k : Fin (n*6) ↦ Disjoint (Ioc (displayStart d de b j) (displayEnd d de b j))
      (Ioc (displayStart d de b k) (displayEnd d de b k)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro t hj hk
  let p := finProdFinEquiv.symm j
  let q := finProdFinEquiv.symm k
  have hC : 0 ≤ episodeLength d de b := by unfold episodeLength; positivity
  have hsep (u v : Fin (n*6)) (huv : (finProdFinEquiv.symm u).1 < (finProdFinEquiv.symm v).1) :
      displayEnd d de b u ≤ displayStart d de b v := by
    have huv' : ((finProdFinEquiv.symm u).1.val:ℝ)+1 ≤ (finProdFinEquiv.symm v).1.val := by
      exact_mod_cast huv
    exact (display_end_episode hd.le he.le hb u).trans
      ((mul_le_mul_of_nonneg_right huv' hC).trans (le_add_of_nonneg_right (by positivity)))
  rcases lt_trichotomy p.1 q.1 with hpq | hpq | hpq
  · exact (not_lt_of_ge (hj.2.trans (hsep j k hpq))) hk.1
  · have hr : p.2 ≠ q.2 := fun hh ↦ hjk (finProdFinEquiv.symm.injective (Prod.ext hpq hh))
    have small (u v : Fin (n*6)) (heq : (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1)
        (hlt : (finProdFinEquiv.symm u).2 < (finProdFinEquiv.symm v).2) :
        displayEnd d de b u ≤ displayStart d de b v := by
      have hu5 : (finProdFinEquiv.symm u).2.val < 5 := by
        have hv := (finProdFinEquiv.symm v).2.isLt
        omega
      have huv : ((finProdFinEquiv.symm u).2.val:ℝ)+1 ≤ (finProdFinEquiv.symm v).2.val := by
        exact_mod_cast hlt
      simp only [displayEnd,displayStart,ite_eq_left hu5,heq]
      nlinarith
    rcases lt_or_gt_of_ne hr with hr | hr
    · exact (not_lt_of_ge (hj.2.trans (small j k hpq hr))) hk.1
    · exact (not_lt_of_ge (hk.2.trans (small k j hpq.symm hr))) hj.1
  · exact (not_lt_of_ge (hk.2.trans (hsep k j hpq))) hj.1

/-- The original neutral-value, quiet role family, with the stated two
native address ports and any positive refractory time. -/
def parameters (P : Flat.Parameters N) (ports : Labels n ↪ Fin N) (ω θ : ℝ) (hθ : 0 < θ) :
    Flat.Parameters N :=
  { P with
    residue := 0
    saturated := false
    κ := 0
    κ_nonnegative := fun _ _ _ ↦ le_rfl
    attention := 2
    action := ω
    outputs := fun i ↦ decide (i = rolePort ports false ∨ i = rolePort ports true)
    pause := fun _ ↦ θ
    pause_pos := fun _ ↦ hθ }


theorem parameters_admitted (P : Flat.Parameters N) (ports : Labels n ↪ Fin N) (ω θ : ℝ) (hθ : 0
    < θ) :
    InstanceAdmission (Flat.mind (parameters P ports ω θ hθ)) := Flat.admission _

end
end MindFormal.PageReductions.Role
