import MindFormal.Chapters.Ch10.Rules

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The supplied 197-gate program as finite data. Only the gate pairs
and output register are retained. Its external calendar, old intensity,
and old native certificates are deliberately absent from the evaluator.
This is an ideal finite computation, not its physical implementation. -/
namespace MindFormal.Logic.L82.Paper
open Set

abbrev Gate := ℕ × ℕ

def nor (a b : Bool) : Bool := !(a || b)

def mux (s l h : Bool) : Bool := nor (nor l s) (nor h (nor s s))

theorem mux_identity (s l h : Bool) : mux s l h=if s then h else l := by
  cases s <;> cases l <;> cases h <;> rfl

def executeGate (r : List Bool) (g : Gate) : List Bool :=
  r ++ [nor (r.getD g.1 false) (r.getD g.2 false)]

def execute : List Gate → List Bool → List Bool
  | [],r => r
  | g::gs,r => execute gs (executeGate r g)

def topological : List Gate → ℕ → Bool
  | [],_ => true
  | g::gs,k => (g.1<k && g.2<k) && topological gs (k+1)

-- BEGIN GENERATED PROGRAM LITERAL: copied gate pairs only; excluded from support-line count.
def program : List Gate := [
  (2,2), (3,11), (3,3), (2,13),
  (12,14), (0,3), (11,13), (16,17),
  (4,15), (4,4), (18,20), (19,21),
  (0,13), (12,23), (4,24), (0,20),
  (25,26), (5,22), (5,5), (27,29),
  (28,30), (6,31), (6,6), (0,33),
  (32,34), (21,25), (5,36), (30,37),
  (6,38), (34,39), (7,35), (7,7),
  (40,42), (41,43), (0,29), (28,45),
  (6,46), (34,47), (37,45), (6,49),
  (34,50), (7,48), (42,51), (52,53),
  (8,44), (8,8), (54,56), (55,57),
  (14,16), (20,59), (19,60), (25,60),
  (5,61), (29,62), (63,64), (0,4),
  (20,24), (66,67), (5,68), (45,69),
  (6,65), (33,70), (71,72), (6,27),
  (72,74), (7,73), (42,75), (76,77),
  (60,66), (29,79), (63,80), (6,81),
  (34,82), (5,27), (45,84), (6,85),
  (34,86), (7,83), (42,87), (88,89),
  (8,78), (56,90), (91,92), (9,58),
  (9,9), (93,95), (94,96), (2,4),
  (0,98), (2,3), (0,100), (4,101),
  (0,102), (5,99), (29,103), (104,105),
  (0,14), (4,107), (20,101), (108,109),
  (13,20), (0,111), (5,110), (29,112),
  (113,114), (6,106), (33,115), (116,117),
  (21,66), (6,119), (33,85), (120,121),
  (7,118), (42,122), (123,124), (0,104),
  (0,114), (6,126), (33,127), (128,129),
  (4,11), (21,131), (5,132), (45,133),
  (33,134), (120,135), (7,130), (42,136),
  (137,138), (8,125), (56,139), (140,141),
  (4,13), (60,143), (5,59), (29,144),
  (145,146), (102,111), (5,148), (45,149),
  (6,147), (33,150), (151,152), (0,5),
  (30,154), (4,18), (67,156), (5,157),
  (45,158), (6,155), (33,159), (160,161),
  (7,153), (42,162), (163,164), (0,12),
  (20,166), (0,167), (5,166), (29,168),
  (169,170), (0,67), (29,172), (0,173),
  (6,171), (33,174), (175,176), (17,100),
  (20,178), (156,179), (0,179), (5,180),
  (29,181), (182,183), (23,100), (20,185),
  (0,186), (29,187), (0,188), (6,184),
  (33,189), (190,191), (7,177), (42,192),
  (193,194), (8,165), (56,195), (196,197),
  (9,142), (95,198), (199,200), (10,97),
  (10,10), (201,203), (202,204), (205,205),
  (206,206)]
-- END GENERATED PROGRAM LITERAL.

def initialRegisters (query profile : ℕ) : List Bool :=
  [false,true] ++ (List.range 5).map query.testBit ++ (List.range 4).map profile.testBit

def evaluate (query profile : ℕ) : Bool :=
  (execute program (initialRegisters query profile)).getD 207 false

def specification (query profile : ℕ) : Bool :=
  if query<30 then (runtimeMasks.getD profile 0).testBit query else false

theorem initial_register_count (query profile : ℕ) :
    (initialRegisters query profile).length=11 := by simp [initialRegisters]

theorem executeGate_length (r : List Bool) (g : Gate) :
    (executeGate r g).length=r.length+1 := by simp [executeGate]

theorem execute_length (gs : List Gate) (r : List Bool) :
    (execute gs r).length=r.length+gs.length := by
  induction gs generalizing r with
  | nil => simp [execute]
  | cons g gs ih => rw [execute,ih,executeGate_length]; simp; omega

theorem gate_count : program.length=197 := by decide +kernel

theorem program_topological : topological program 11=true := by decide +kernel

theorem final_register_count (query profile : ℕ) :
    (execute program (initialRegisters query profile)).length=208 := by
  rw [execute_length,initial_register_count,gate_count]

/-- Appending one gate preserves every already occupied register. This
is a data invariant, with no conclusion about a native paper write. -/
theorem gate_preserves_register (r : List Bool) (g : Gate) (k : ℕ) (hk : k<r.length) :
    (executeGate r g).getD k false=r.getD k false := by
  simp only [executeGate,List.getD_append,hk]

theorem execute_preserves_register (gs : List Gate) (r : List Bool)
    (k : ℕ) (hk : k<r.length) : (execute gs r).getD k false=r.getD k false := by
  induction gs generalizing r with
  | nil => rfl
  | cons g gs ih =>
    rw [execute,ih _ (by rw [executeGate_length]; omega),gate_preserves_register r g k hk]

end MindFormal.Logic.L82.Paper
