import MindFormal.Chapters.Ch10.L82.ProgramData

set_option linter.style.header false
set_option linter.style.whitespace false
set_option cbv.warning false
set_option maxRecDepth 10000

/-! A proof-producing parallel check of the exact supplied circuit.
Bit positions encode query/profile pairs. Projection commutes with every
NOR gate and register append, so one wide execution checks all 512 rows.
The literals below are not trusted: their projections are checked against
the declared input convention and the source masks. -/
namespace MindFormal.Logic.L82.Paper

abbrev Column := BitVec 512

def wideNor (a b : Column) : Column := ~~~(a ||| b)

def wideGate (r : List Column) (g : Gate) : List Column :=
  r ++ [wideNor (r.getD g.1 0) (r.getD g.2 0)]

def wideExecute : List Gate → List Column → List Column
  | [],r => r
  | g::gs,r => wideExecute gs (wideGate r g)

def project (k : ℕ) (r : List Column) : List Bool :=
  r.map fun c ↦ c.getLsbD k

theorem project_get (k j : ℕ) (r : List Column) :
    (r.getD j 0).getLsbD k=(project k r).getD j false := by
  simpa [project] using
    (List.getD_map (l:=r) (d:=(0:Column)) (n:=j) (fun c ↦ c.getLsbD k)).symm

theorem project_gate (k : ℕ) (hk : k<512) (r : List Column) (g : Gate) :
    project k (wideGate r g)=executeGate (project k r) g := by
  simp only [wideGate,project,List.map_append,List.map_singleton,wideNor,
    BitVec.getLsbD_not,hk,decide_true,Bool.true_and,BitVec.getLsbD_or,
    project_get,executeGate,nor]

theorem project_execution (k : ℕ) (hk : k<512) (gs : List Gate) (r : List Column) :
    project k (wideExecute gs r)=execute gs (project k r) := by
  induction gs generalizing r with
  | nil => rfl
  | cons g gs ih => rw [wideExecute,ih,project_gate k hk,execute]

-- BEGIN GENERATED PROGRAM LITERAL: checked input/output columns; excluded from support count.
set_option linter.style.longLine false in
def wideInitial : List Column := [0,BitVec.allOnes 512,
  0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
  0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
  0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00]
set_option linter.style.longLine false in
def wideExpected : Column := 0x85004500c500c500c500c500c500cd00d500f430d500fc00d500cf005550cf0085004500c500c500d500f4335550cf0f850045005555c000050040ff
-- END GENERATED PROGRAM LITERAL.

set_option maxHeartbeats 2000000 in
-- Check all bit positions against the stated nine runtime input bits.
theorem initial_columns : ∀ q : Fin 32,∀ p : Fin 16,
    project (16*q.val+p.val) wideInitial=initialRegisters q p := by decide +kernel

set_option maxHeartbeats 2000000 in
-- Check the output literal directly against all source mask bits.
theorem expected_columns : ∀ q : Fin 32,∀ p : Fin 16,
    wideExpected.getLsbD (16*q.val+p.val)=specification q p := by decide +kernel

set_option cbv.maxSteps 1000000 in
set_option maxHeartbeats 8000000 in
-- Normalize one 512-bit execution; the projection proof covers every row.
theorem wide_program_correct :
    (wideExecute program wideInitial).getD 207 0=wideExpected := by decide_cbv

theorem parallel_truth_table (q : Fin 32) (p : Fin 16) :
    evaluate q p=specification q p := by
  have hk : 16*q.val+p.val<512 := by omega
  have h := project_execution (16*q.val+p.val) hk program wideInitial
  rw [initial_columns q p] at h
  have ho := project_get (16*q.val+p.val) 207 (wideExecute program wideInitial)
  rw [wide_program_correct,h,expected_columns q p] at ho
  exact ho.symm

end MindFormal.Logic.L82.Paper
