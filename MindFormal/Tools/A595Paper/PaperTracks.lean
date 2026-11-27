import MindFormal.Tools.A595Paper.NorControl

set_option linter.style.header false

/-! A mathematical description of the fixed paper tracks. Each change
of a track below is proved equal to one literal cell update. -/
namespace MindFormal.A595Paper

def markedAt (mark : Option ℤ) (z : ℤ) : Bool := decide (mark = some z)

def paperCells (data : ℤ → Atom) (current source candidate : Option ℤ) (z : ℤ) : Cell :=
  { atom := data z
    current := markedAt current z
    source := markedAt source z
    candidate := markedAt candidate z }

@[simp] theorem paperCells_atom (data : ℤ → Atom) (i a b : Option ℤ) (z : ℤ) :
    (paperCells data i a b z).atom = data z := rfl

@[simp] theorem paperCells_source (data : ℤ → Atom) (i b : Option ℤ) (a z : ℤ) :
    (paperCells data i (some a) b z).source = true ↔ z = a := by
  simp [paperCells, markedAt, eq_comm]

@[simp] theorem paperCells_candidate (data : ℤ → Atom) (i a : Option ℤ) (b z : ℤ) :
    (paperCells data i a (some b) z).candidate = true ↔ z = b := by
  simp [paperCells, markedAt, eq_comm]

theorem paperCells_set_candidate (data : ℤ → Atom) (i a : Option ℤ) (b : ℤ) :
    Function.update (paperCells data i a none) b
      {(paperCells data i a none b) with candidate := true} = paperCells data i a (some b) := by
  funext z
  by_cases hz : z = b
  · subst z
    simp [paperCells, markedAt]
  · simp [paperCells, markedAt, hz, Ne.symm hz]

theorem paperCells_clear_candidate (data : ℤ → Atom) (i a : Option ℤ) (b : ℤ) :
    Function.update (paperCells data i a (some b)) b
      {(paperCells data i a (some b) b) with candidate := false} = paperCells data i a none := by
  funext z
  by_cases hz : z = b
  · subst z
    simp [paperCells, markedAt]
  · simp [paperCells, markedAt, hz, Ne.symm hz]

theorem paperCells_set_source (data : ℤ → Atom) (i b : Option ℤ) (a : ℤ) :
    Function.update (paperCells data i none b) a
      {(paperCells data i none b a) with source := true} = paperCells data i (some a) b := by
  funext z
  by_cases hz : z = a
  · subst z
    simp [paperCells, markedAt]
  · simp [paperCells, markedAt, hz, Ne.symm hz]

theorem paperCells_clear_source (data : ℤ → Atom) (i b : Option ℤ) (a : ℤ) :
    Function.update (paperCells data i (some a) b) a
      {(paperCells data i (some a) b a) with source := false} = paperCells data i none b := by
  funext z
  by_cases hz : z = a
  · subst z
    simp [paperCells, markedAt]
  · simp [paperCells, markedAt, hz, Ne.symm hz]

theorem paperCells_set_current (data : ℤ → Atom) (a b : Option ℤ) (i : ℤ) :
    Function.update (paperCells data none a b) i
      {(paperCells data none a b i) with current := true} = paperCells data (some i) a b := by
  funext z
  by_cases hz : z = i
  · subst z
    simp [paperCells, markedAt]
  · simp [paperCells, markedAt, hz, Ne.symm hz]

theorem paperCells_clear_current (data : ℤ → Atom) (a b : Option ℤ) (i : ℤ) :
    Function.update (paperCells data (some i) a b) i
      {(paperCells data (some i) a b i) with current := false} = paperCells data none a b := by
  funext z
  by_cases hz : z = i
  · subst z
    simp [paperCells, markedAt]
  · simp [paperCells, markedAt, hz, Ne.symm hz]

theorem paperCells_write_data (data : ℤ → Atom) (i a b : Option ℤ) (z : ℤ) (atom : Atom) :
    Function.update (paperCells data i a b) z {(paperCells data i a b z) with atom := atom} =
      paperCells (Function.update data z atom) i a b := by
  funext w
  by_cases hw : w = z
  · subst w
    simp [paperCells]
  · simp [Function.update_of_ne hw, paperCells]

structure UnaryField (data : ℤ → Atom) (start : ℤ) (length : ℕ) : Prop where
  strokes : ∀ k < length, data (start + k + 1) = .stroke
  ending : data (start + length + 1) ≠ .stroke

theorem paper_compare_fields {data : ℤ → Atom} (current : Option ℤ) {a b : ℤ} {na nb : ℕ}
    (ha : UnaryField data a na) (hb : UnaryField data b nb) (hsep : b + nb + 1 < a) :
    CompareFields (paperCells data current (some a) (some b)) a b na nb := by
  exact ⟨fun z ↦ paperCells_source _ _ _ _ _, fun z ↦ paperCells_candidate _ _ _ _ _,
    hsep, ha.strokes, hb.strokes, ha.ending, hb.ending, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end MindFormal.A595Paper
