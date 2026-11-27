import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 4's finite syntactic compilation: every Boolean map of `k ≥ 1` input bits to `o`
output bits compiles, by disjunctive normal form and the NOR identities, into a straight-line NOR
program on registers, with at most `o(4k+4)2^k` gates (PAGE2's loose bound). -/
namespace MindFormal.A705SupportPrograms
noncomputable section

/-- A NOR instruction: read registers `a`, `b`; write their NOR to `d`. -/
structure Gate where
  a : ℕ
  b : ℕ
  d : ℕ

def Gate.run (R : ℕ → Bool) (g : Gate) : ℕ → Bool := Function.update R g.d (!(R g.a || R g.b))

def runGates (R : ℕ → Bool) (gs : List Gate) : ℕ → Bool := gs.foldl Gate.run R

theorem runGates_nil (R : ℕ → Bool) : runGates R [] = R := rfl

theorem runGates_cons (R : ℕ → Bool) (g : Gate) (gs : List Gate) :
    runGates R (g :: gs) = runGates (g.run R) gs := rfl

theorem runGates_append (R : ℕ → Bool) (l₁ l₂ : List Gate) :
    runGates R (l₁ ++ l₂) = runGates (runGates R l₁) l₂ := List.foldl_append

/-- A gate list writes only registers in `S`. -/
def WritesIn (gs : List Gate) (S : ℕ → Prop) : Prop := ∀ g ∈ gs, S g.d

theorem runGates_other (R : ℕ → Bool) (gs : List Gate) (S : ℕ → Prop) (h : WritesIn gs S)
    (r : ℕ) (hr : ¬ S r) : runGates R gs r = R r := by
  induction gs generalizing R with
  | nil => rfl
  | cons g gs ih =>
    rw [runGates_cons, ih _ (fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg'))]
    have : g.d ≠ r := fun he ↦ hr (he ▸ h g List.mem_cons_self)
    simp [Gate.run, Function.update_of_ne (Ne.symm this)]

/-- Registers for `k` inputs: inputs `0…k-1`, the constant zero `k`, scratch `k+1…k+4`. -/
abbrev rZero (k : ℕ) : ℕ := k
abbrev rAcc (k : ℕ) : ℕ := k + 1
abbrev rOr (k : ℕ) : ℕ := k + 2
abbrev rT (k : ℕ) : ℕ := k + 3
abbrev rM (k : ℕ) : ℕ := k + 4

/-- The mismatch literal `x_i ≠ v_i` into `dst`, using `tmp`. -/
def mismatchGates (i : ℕ) (vi : Bool) (dst tmp : ℕ) : List Gate :=
  if vi then [⟨i, i, dst⟩] else [⟨i, i, tmp⟩, ⟨tmp, tmp, dst⟩]

theorem mismatch_run (R : ℕ → Bool) (i : ℕ) (vi : Bool) (dst tmp : ℕ) :
    runGates R (mismatchGates i vi dst tmp) dst = (R i != vi) ∧
      ∀ r, r ≠ dst → r ≠ tmp → runGates R (mismatchGates i vi dst tmp) r = R r := by
  cases vi
  · refine ⟨?_, fun r h1 h2 ↦ ?_⟩
    · simp only [mismatchGates, Bool.false_eq_true, ite_false, runGates_cons, runGates_nil, Gate.run,
        Function.update_apply]
      cases R i <;> rfl
    · simp only [mismatchGates, Bool.false_eq_true, ite_false, runGates_cons, runGates_nil, Gate.run,
        Function.update_apply, h1, h2]
  · refine ⟨?_, fun r h1 _ ↦ ?_⟩
    · simp only [mismatchGates, ite_true, runGates_cons, runGates_nil, Gate.run,
        Function.update_apply]
      cases R i <;> rfl
    · simp only [mismatchGates, ite_true, runGates_cons, runGates_nil, Gate.run,
        Function.update_apply, h1, ite_false]

/-- The OR of the mismatch literals of indices `< i`, accumulated in `rOr`. -/
def orChain (k : ℕ) (v : ℕ → Bool) : ℕ → List Gate
  | 0 => mismatchGates 0 (v 0) (rOr k) (rT k)
  | i + 1 => orChain k v i ++ mismatchGates (i + 1) (v (i + 1)) (rM k) (rT k) ++
      [⟨rOr k, rM k, rT k⟩, ⟨rT k, rT k, rOr k⟩]

theorem writesIn_append {l₁ l₂ : List Gate} {S : ℕ → Prop} (h₁ : WritesIn l₁ S) (h₂ : WritesIn l₂ S) :
    WritesIn (l₁ ++ l₂) S := fun g hg ↦ (List.mem_append.mp hg).elim (h₁ g) (h₂ g)

theorem mismatch_writes (i : ℕ) (vi : Bool) (dst tmp : ℕ) {S : ℕ → Prop} (hd : S dst) (ht : S tmp) :
    WritesIn (mismatchGates i vi dst tmp) S := by
  intro g hg
  cases vi <;> simp only [mismatchGates, Bool.false_eq_true, ite_false, ite_true, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  · rcases hg with rfl | rfl
    · exact ht
    · exact hd
  · subst hg; exact hd

theorem orChain_writes (k : ℕ) (v : ℕ → Bool) (i : ℕ) :
    WritesIn (orChain k v i) (fun r ↦ r = rOr k ∨ r = rT k ∨ r = rM k) := by
  induction i with
  | zero => exact mismatch_writes _ _ _ _ (Or.inl rfl) (Or.inr (Or.inl rfl))
  | succ i ih =>
    refine writesIn_append (writesIn_append ih (mismatch_writes _ _ _ _ (Or.inr (Or.inr rfl))
      (Or.inr (Or.inl rfl)))) ?_
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

theorem or_step (R : ℕ → Bool) (o m t : ℕ) :
    runGates R [⟨o, m, t⟩, ⟨t, t, o⟩] o = (R o || R m) := by
  simp only [runGates_cons, runGates_nil, Gate.run, Function.update_apply, ↓reduceIte, Bool.or_self,
    Bool.not_not]

theorem minterm_tail (R : ℕ → Bool) (a o t m : ℕ) (hat : a ≠ t) :
    runGates R [⟨o, o, t⟩, ⟨a, t, m⟩, ⟨m, m, a⟩] a = (R a || !R o) := by
  simp only [runGates_cons, runGates_nil, Gate.run, Function.update_apply, ↓reduceIte,
    ite_eq_right hat, Bool.or_self, Bool.not_not]

theorem orChain_run (k : ℕ) (v : ℕ → Bool) (R : ℕ → Bool) (i : ℕ) (hi : i < k) :
    runGates R (orChain k v i) (rOr k) = decide (∃ j ≤ i, R j ≠ v j) := by
  induction i with
  | zero =>
    have h := (mismatch_run R 0 (v 0) (rOr k) (rT k)).1
    simp only [orChain, h]
    by_cases hv : R 0 = v 0 <;> simp [hv]
  | succ i ih =>
    have hik : i < k := by omega
    rw [orChain, runGates_append, runGates_append]
    set R1 := runGates R (orChain k v i)
    have hR1i : R1 (i + 1) = R (i + 1) :=
      runGates_other R _ _ (orChain_writes k v i) (i + 1) (by simp only [rOr, rT, rM]; omega)
    have hm := mismatch_run R1 (i + 1) (v (i + 1)) (rM k) (rT k)
    set R2 := runGates R1 (mismatchGates (i + 1) (v (i + 1)) (rM k) (rT k))
    have hR2or : R2 (rOr k) = R1 (rOr k) := hm.2 (rOr k) (by simp) (by simp)
    rw [or_step R2 (rOr k) (rM k) (rT k), hR2or, ih hik, hm.1, hR1i]
    by_cases hv : R (i + 1) = v (i + 1)
    · have : (∃ j ≤ i + 1, R j ≠ v j) ↔ ∃ j ≤ i, R j ≠ v j := by
        constructor
        · rintro ⟨j, hj, hne⟩
          rcases Nat.lt_or_eq_of_le hj with hj' | rfl
          · exact ⟨j, by omega, hne⟩
          · exact absurd hv hne
        · rintro ⟨j, hj, hne⟩; exact ⟨j, by omega, hne⟩
      simp [hv, this]
    · have : ∃ j ≤ i + 1, R j ≠ v j := ⟨i + 1, le_rfl, hv⟩
      simp [this, hv]

/-- One minterm `x = v` OR-ed into `rAcc`. -/
def mintermGates (k : ℕ) (v : ℕ → Bool) : List Gate :=
  orChain k v (k - 1) ++ [⟨rOr k, rOr k, rT k⟩, ⟨rAcc k, rT k, rM k⟩, ⟨rM k, rM k, rAcc k⟩]

theorem minterm_writes (k : ℕ) (v : ℕ → Bool) :
    WritesIn (mintermGates k v) (fun r ↦ r = rAcc k ∨ r = rOr k ∨ r = rT k ∨ r = rM k) := by
  intro g hg
  simp only [mintermGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg
  · rcases orChain_writes k v (k - 1) g hg with h | h | h <;> simp [h]
  · subst hg; simp
  · subst hg; simp
  · subst hg; simp

theorem minterm_run (k : ℕ) (hk : 1 ≤ k) (v : ℕ → Bool) (R : ℕ → Bool) :
    runGates R (mintermGates k v) (rAcc k) = (R (rAcc k) || decide (∀ j < k, R j = v j)) := by
  rw [mintermGates, runGates_append]
  have hor := orChain_run k v R (k - 1) (by omega)
  have hacc : runGates R (orChain k v (k - 1)) (rAcc k) = R (rAcc k) :=
    runGates_other R _ _ (orChain_writes k v (k - 1)) (rAcc k) (by simp)
  rw [minterm_tail _ (rAcc k) (rOr k) (rT k) (rM k) (by simp), hacc, hor]
  have heq : (∃ j ≤ k - 1, R j ≠ v j) ↔ ¬ ∀ j < k, R j = v j := by
    constructor
    · rintro ⟨j, hj, hne⟩ h; exact hne (h j (by omega))
    · intro h; push Not at h; obtain ⟨j, hj, hne⟩ := h; exact ⟨j, by omega, hne⟩
  by_cases h : ∀ j < k, R j = v j
  · have : ¬ ∃ j ≤ k - 1, R j ≠ v j := fun h' ↦ heq.mp h' h
    rw [decide_eq_false this, decide_eq_true h]; simp
  · have : ∃ j ≤ k - 1, R j ≠ v j := heq.mpr h
    rw [decide_eq_true this, decide_eq_false h]; simp

/-- Inputs as a register file prefix. -/
def inputVec (k : ℕ) (R : ℕ → Bool) : Fin k → Bool := fun i : Fin k ↦ R i

/-- The assignment read as a register predicate. -/
def asReg (k : ℕ) (v : Fin k → Bool) : ℕ → Bool := fun j ↦ if h : j < k then v ⟨j, h⟩ else false

/-- One output `f`, compiled into register `o`. -/
def outGates (k : ℕ) (f : (Fin k → Bool) → Bool) (o : ℕ) : List Gate :=
  [⟨rZero k, rZero k, rT k⟩, ⟨rT k, rT k, rAcc k⟩] ++
    ((Finset.univ.filter fun v : Fin k → Bool ↦ f v).toList.flatMap fun v ↦
      mintermGates k (asReg k v)) ++
    [⟨rAcc k, rAcc k, rT k⟩, ⟨rT k, rT k, o⟩]

theorem minterms_run (k : ℕ) (hk : 1 ≤ k) (vs : List (Fin k → Bool)) (R : ℕ → Bool) :
    runGates R (vs.flatMap fun v ↦ mintermGates k (asReg k v)) (rAcc k) =
      (R (rAcc k) || decide (∃ v ∈ vs, ∀ j < k, R j = asReg k v j)) ∧
    ∀ j < k, runGates R (vs.flatMap fun v ↦ mintermGates k (asReg k v)) j = R j := by
  induction vs generalizing R with
  | nil => simp [runGates_nil]
  | cons v vs ih =>
    rw [List.flatMap_cons, runGates_append]
    set R1 := runGates R (mintermGates k (asReg k v))
    have hin : ∀ j < k, R1 j = R j := fun j hj ↦
      runGates_other R _ _ (minterm_writes k (asReg k v)) j (by simp only [rAcc, rOr, rT, rM]; omega)
    have h1 : R1 (rAcc k) = _ := minterm_run k hk (asReg k v) R
    obtain ⟨ih1, ih2⟩ := ih R1
    refine ⟨?_, fun j hj ↦ (ih2 j hj).trans (hin j hj)⟩
    rw [ih1, h1]
    have hiff : (∃ w ∈ vs, ∀ j < k, R1 j = asReg k w j) ↔ ∃ w ∈ vs, ∀ j < k, R j = asReg k w j :=
      ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, fun j hj ↦ (hin j hj).symm.trans (h j hj)⟩,
        fun ⟨w, hw, h⟩ ↦ ⟨w, hw, fun j hj ↦ (hin j hj).trans (h j hj)⟩⟩
    simp [hiff, Bool.decide_or, Bool.or_assoc]

theorem outGates_writes (k : ℕ) (f : (Fin k → Bool) → Bool) (o : ℕ) :
    WritesIn (outGates k f o) (fun r ↦ r = rAcc k ∨ r = rOr k ∨ r = rT k ∨ r = rM k ∨ r = o) := by
  intro g hg
  simp only [outGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap] at hg
  rcases hg with ((rfl | rfl) | ⟨v, _, hv⟩) | rfl | rfl
  · simp
  · simp
  · rcases minterm_writes k _ g hv with h | h | h | h <;> simp [h]
  · simp
  · simp

theorem outGates_run (k : ℕ) (hk : 1 ≤ k) (f : (Fin k → Bool) → Bool) (o : ℕ) (ho : k + 5 ≤ o)
    (R : ℕ → Bool) (hz : R (rZero k) = false) :
    runGates R (outGates k f o) o = f (fun i : Fin k ↦ R i) ∧ ∀ j ≤ k, runGates R (outGates k f o) j = R j := by
  have hwr := outGates_writes k f o
  refine ⟨?_, fun j hj ↦ runGates_other R _ _ hwr j (by simp only [rAcc, rOr, rT, rM]; omega)⟩
  unfold outGates
  rw [runGates_append, runGates_append]
  set R0 := runGates R [⟨rZero k, rZero k, rT k⟩, ⟨rT k, rT k, rAcc k⟩]
  have hR0acc : R0 (rAcc k) = false := by
    simp only [R0, runGates_cons, runGates_nil, Gate.run, Function.update_apply, ↓reduceIte, hz]
    rfl
  have hR0in : ∀ j < k, R0 j = R j := by
    intro j hj
    simp only [R0, runGates_cons, runGates_nil, Gate.run, Function.update_apply]
    rw [ite_eq_right (by simp only [rAcc]; omega), ite_eq_right (by simp only [rT]; omega)]
  obtain ⟨hm1, hm2⟩ := minterms_run k hk (Finset.univ.filter fun v ↦ f v).toList R0
  set R1 := runGates R0 ((Finset.univ.filter fun v ↦ f v).toList.flatMap fun v ↦
    mintermGates k (asReg k v))
  have hacc : R1 (rAcc k) = f (fun i : Fin k ↦ R i) := by
    rw [hm1, hR0acc, Bool.false_or]
    have : (∃ v ∈ (Finset.univ.filter fun v ↦ f v).toList, ∀ j < k, R0 j = asReg k v j) ↔
        f (fun i : Fin k ↦ R i) = true := by
      constructor
      · rintro ⟨v, hv, h⟩
        have hv' : f v = true := by simpa using hv
        have : v = fun i : Fin k ↦ R i := by
          funext i
          have := h i.val i.isLt
          rw [hR0in i.val i.isLt] at this
          simp [asReg, i.isLt] at this
          exact this.symm
        rw [← this]; exact hv'
      · intro h
        refine ⟨fun i : Fin k ↦ R i, by simpa using h, fun j hj ↦ ?_⟩
        rw [hR0in j hj]; simp [asReg, hj]
    simp only [this]
    cases f (fun i : Fin k ↦ R i) <;> simp
  have hfin : runGates R1 [⟨rAcc k, rAcc k, rT k⟩, ⟨rT k, rT k, o⟩] o = R1 (rAcc k) := by
    simp only [runGates_cons, runGates_nil, Gate.run, Function.update_apply, ↓reduceIte]
    cases R1 (rAcc k) <;> rfl
  exact hfin.trans hacc

/-- The compiled circuit of a Boolean map `Δ` on `k ≥ 1` inputs: output `j` into register
`k + 5 + j`. -/
def compile (k m : ℕ) (Δ : (Fin k → Bool) → (Fin m → Bool)) : List Gate :=
  (List.finRange m).flatMap fun j ↦ outGates k (fun x ↦ Δ x j) (k + 5 + j)

theorem compile_run (k m : ℕ) (hk : 1 ≤ k) (Δ : (Fin k → Bool) → (Fin m → Bool))
    (R : ℕ → Bool) (hz : R (rZero k) = false) (j : Fin m) :
    runGates R (compile k m Δ) (k + 5 + j) = Δ (fun i : Fin k ↦ R i) j := by
  -- every output block keeps the inputs and the zero register, and writes its own output last
  have key : ∀ (js : List (Fin m)) (R : ℕ → Bool), R (rZero k) = false →
      (∀ i ≤ k, runGates R (js.flatMap fun j ↦ outGates k (fun x ↦ Δ x j) (k + 5 + j)) i = R i) ∧
      ∀ j ∈ js, js.Nodup → runGates R (js.flatMap fun j ↦ outGates k (fun x ↦ Δ x j) (k + 5 + j))
        (k + 5 + j) = Δ (fun i : Fin k ↦ R i) j := by
    intro js
    induction js with
    | nil => intro R _; simp [runGates_nil]
    | cons j0 js ih =>
      intro R hz
      rw [List.flatMap_cons]
      obtain ⟨h1, h2⟩ := outGates_run k hk (fun x ↦ Δ x j0) (k + 5 + j0) (by omega) R hz
      set R1 := runGates R (outGates k (fun x ↦ Δ x j0) (k + 5 + j0))
      have hz1 : R1 (rZero k) = false := (h2 k le_rfl).trans hz
      obtain ⟨ih1, ih2⟩ := ih R1 hz1
      have hin : (fun i : Fin k ↦ R1 i) = fun i : Fin k ↦ R i := funext fun i ↦ h2 i.val i.isLt.le
      refine ⟨fun i hi ↦ by rw [runGates_append]; exact (ih1 i hi).trans (h2 i hi), ?_⟩
      intro j hj hnd
      rw [runGates_append]
      rcases List.mem_cons.mp hj with rfl | hj'
      · have hnot : j ∉ js := (List.nodup_cons.mp hnd).1
        have hw : WritesIn (js.flatMap fun j ↦ outGates k (fun x ↦ Δ x j) (k + 5 + j))
            (fun r ↦ r = rAcc k ∨ r = rOr k ∨ r = rT k ∨ r = rM k ∨ ∃ j' ∈ js, r = k + 5 + j') := by
          intro g hg
          rw [List.mem_flatMap] at hg
          obtain ⟨j', hj', hg'⟩ := hg
          rcases outGates_writes k _ _ g hg' with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j', hj', h⟩)))
        rw [runGates_other R1 _ _ hw (k + 5 + j) (by
          simp only [rAcc, rOr, rT, rM, not_or, not_exists, not_and]
          refine ⟨by omega, by omega, by omega, by omega, fun j' hj' he ↦ hnot ?_⟩
          have : j = j' := Fin.ext (by omega)
          rw [this]; exact hj')]
        exact h1
      · rw [ih2 j hj' (List.nodup_cons.mp hnd).2, hin]
  exact (key (List.finRange m) R hz).2 j (List.mem_finRange j) (List.nodup_finRange m)

theorem orChain_length (k : ℕ) (v : ℕ → Bool) (i : ℕ) : (orChain k v i).length ≤ 2 + 4 * i := by
  induction i with
  | zero => simp only [orChain, mismatchGates]; split_ifs <;> simp
  | succ i ih =>
    simp only [orChain, List.length_append, List.length_cons, List.length_nil, mismatchGates]
    split_ifs <;> simp <;> omega

/-- PAGE2's loose bound: at most `m(4k+4)2^k` gates. -/
theorem compile_length (k m : ℕ) (hk : 1 ≤ k) (Δ : (Fin k → Bool) → (Fin m → Bool)) :
    (compile k m Δ).length ≤ m * ((4 * k + 4) * 2 ^ k) := by
  have hmin (v : ℕ → Bool) : (mintermGates k v).length ≤ 4 * k + 1 := by
    have := orChain_length k v (k - 1)
    simp only [mintermGates, List.length_append, List.length_cons, List.length_nil]
    omega
  have hout (f : (Fin k → Bool) → Bool) (o : ℕ) : (outGates k f o).length ≤ (4 * k + 4) * 2 ^ k := by
    simp only [outGates, List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
    have h1 : ((Finset.univ.filter fun v : Fin k → Bool ↦ f v).toList.map fun v ↦
        (mintermGates k (asReg k v)).length).sum ≤
        (Finset.univ.filter fun v : Fin k → Bool ↦ f v).toList.length * (4 * k + 1) := by
      have := List.sum_le_length_nsmul ((Finset.univ.filter fun v : Fin k → Bool ↦ f v).toList.map
        fun v ↦ (mintermGates k (asReg k v)).length) (4 * k + 1) (by
        intro x hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
        exact hmin _)
      simpa [mul_comm] using this
    have h2 : (Finset.univ.filter fun v : Fin k → Bool ↦ f v).toList.length ≤ 2 ^ k := by
      rw [Finset.length_toList]
      calc _ ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ k := by simp
    have h3 : 4 ≤ 3 * 2 ^ k := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have := Nat.mul_le_mul_right (4 * k + 1) h2
    change _ ≤ _
    nlinarith
  unfold compile
  rw [List.length_flatMap]
  have := List.sum_le_length_nsmul ((List.finRange m).map fun j ↦
    (outGates k (fun x ↦ Δ x j) (k + 5 + j)).length) ((4 * k + 4) * 2 ^ k) (by
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact hout _ _)
  simpa using this

end
end MindFormal.A705SupportPrograms
