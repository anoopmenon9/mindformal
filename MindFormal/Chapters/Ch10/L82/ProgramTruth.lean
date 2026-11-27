import MindFormal.Chapters.Ch10.L82.ProgramColumns

set_option linter.style.header false
set_option linter.style.whitespace false
set_option cbv.warning false
set_option maxRecDepth 10000

/-! Kernel checks of the fixed paper program, its unused addresses,
all four runtime bits, and the complete finite directed rule batteries.
These checks establish the ideal data. They supply no native execution,
high-mass physical event, preparation or final awareness certificate. -/
namespace MindFormal.Logic.L82.Paper

theorem program_truth_table : ∀ query : Fin 32,∀ profile : Fin 16,
    evaluate query profile=specification query profile := parallel_truth_table

theorem unused_addresses (profile : Fin 16) :
    evaluate 30 profile=false ∧ evaluate 31 profile=false := by
  constructor
  · rw [program_truth_table ⟨30,by decide⟩ profile]; rfl
  · rw [program_truth_table ⟨31,by decide⟩ profile]; rfl

theorem runtime_bits_essential :
    evaluate 3 1≠evaluate 3 0 ∧ evaluate 8 2≠evaluate 8 0 ∧
      evaluate 6 4≠evaluate 6 0 ∧ evaluate 0 8≠evaluate 0 0 := by
  have h (q : Fin 32) (p : Fin 16) := program_truth_table q p
  rw [h ⟨3,by decide⟩ ⟨1,by decide⟩,h ⟨3,by decide⟩ ⟨0,by decide⟩,
    h ⟨8,by decide⟩ ⟨2,by decide⟩,h ⟨8,by decide⟩ ⟨0,by decide⟩,
    h ⟨6,by decide⟩ ⟨4,by decide⟩,h ⟨6,by decide⟩ ⟨0,by decide⟩,
    h ⟨0,by decide⟩ ⟨8,by decide⟩,h ⟨0,by decide⟩ ⟨0,by decide⟩]
  decide +kernel

abbrev Word := List (Fin 2)
abbrev ExtensionTest := Word × Fin 2 × Fin 2
abbrev PermutationTest := Word × Word × Fin 2

def extensionTests (maxLength : ℕ) : List ExtensionTest :=
  (binaryBattery maxLength).flatMap fun w ↦
    ([0,1] : List (Fin 2)).flatMap fun j ↦
      ([0,1] : List (Fin 2)).map fun i ↦ (w,j,i)

def contractionTests : List (ExtensionTest × Bool) :=
  (extensionTests 1).flatMap fun t ↦ [(t,false),(t,true)]

def permutationTests : List PermutationTest :=
  (binaryBattery 3).flatMap fun w ↦ (binaryBattery 3).flatMap fun v ↦
    if w≠v ∧ w.count 0=v.count 0 ∧ w.count 1=v.count 1 then
      ([0,1] : List (Fin 2)).map fun i ↦ (w,v,i) else []

def violatesWeakening (R : Word → Fin 2 → Bool) (t : ExtensionTest) : Bool :=
  R t.1 t.2.2 && !(R (t.1 ++ [t.2.1]) t.2.2)

def violatesContraction (R : Word → Fin 2 → Bool) (t : ExtensionTest × Bool) : Bool :=
  let a := R (t.1.1 ++ [t.1.2.1]) t.1.2.2
  let b := R (t.1.1 ++ [t.1.2.1,t.1.2.1]) t.1.2.2
  if t.2 then a && !b else b && !a

def violatesPermutation (R : Word → Fin 2 → Bool) (t : PermutationTest) : Bool :=
  R t.1 t.2.2 && !(R t.2.1 t.2.2)

def violatesCut (R : Word → Fin 2 → Bool) (t : ExtensionTest) : Bool :=
  R t.1 t.2.1 && R (t.1 ++ [t.2.1]) t.2.2 && !(R t.1 t.2.2)

def violationCounts (mask : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((extensionTests 2).countP (violatesWeakening (maskRelation mask)),
    contractionTests.countP (violatesContraction (maskRelation mask)),
    permutationTests.countP (violatesPermutation (maskRelation mask)),
    (extensionTests 2).countP (violatesCut (maskRelation mask)))

set_option maxRecDepth 10000 in
theorem test_counts :
    (extensionTests 2).length=28 ∧ contractionTests.length=24 ∧
      permutationTests.length=28 := by decide_cbv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Compute every directed rule test for each of the sixteen masks.
theorem exact_violation_counts : runtimeMasks.map violationCounts=
    [(8,4,1,2),(6,3,1,0),(6,3,0,1),(4,2,0,0),
     (5,0,3,2),(3,0,3,0),(4,0,0,1),(2,0,0,0),
     (0,1,5,1),(0,1,2,0),(0,1,0,2),(0,2,0,0),
     (0,0,10,1),(0,0,5,0),(0,0,0,3),(0,0,0,0)] := by decide_cbv

/-- Every profile is obtained with the same mask instrument already
checked in Rules. The new content here is the fixed circuit execution,
not a second assumption that the profiles are physically available. -/
theorem ideal_profiles :
    runtimeMasks.map (fun mask ↦ binaryProfile (maskRelation mask))=List.range 16 :=
  runtime_profiles

theorem query_cardinality : Fintype.card (Fin 32 × Fin 16)=512 := by decide_cbv

theorem meaningful_cardinality : Fintype.card (Fin 30 × Fin 16)=480 := by decide_cbv

theorem word_battery_length : (binaryBattery 3).length=15 := by decide_cbv

theorem word_address_bound : ∀ w ∈ binaryBattery 3,wordAddress w<15 := by decide_cbv

theorem word_query_bound (w : Word) (hw : w ∈ binaryBattery 3) (i : Fin 2) :
    2*wordAddress w+i.val<30 := by
  have ha := word_address_bound w hw
  have hi := i.isLt
  omega

theorem word_program_matches (w : Word) (hw : w ∈ binaryBattery 3)
    (i : Fin 2) (profile : Fin 16) :
    evaluate (2*wordAddress w+i.val) profile=
      maskRelation (runtimeMasks.getD profile 0) w i := by
  have hq := word_query_bound w hw i
  have he := program_truth_table ⟨2*wordAddress w+i.val,by omega⟩ profile
  simpa only [specification,hq,↓reduceIte,maskRelation] using he

end MindFormal.Logic.L82.Paper
