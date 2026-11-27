import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.16's one fixed passive-store program: 197 NOR gates on registers. Registers 0 and 1 hold
the constants false and true, 2–6 the query address bits `q₀…q₄`, 7–10 the profile bits
`T, E, C, W`; gate `k` reads its two registers and writes register `11 + k`; the answer is register
207. The gate list is the source's `runtime_program.json`, unchanged. -/
namespace MindFormal.A705SupportPrograms
noncomputable section

/-- The program: gate `k` reads registers `(runtimeGates[k]).1` and `.2`. -/
def runtimeGates : List (ℕ × ℕ) :=
  [(2, 2), (3, 11), (3, 3), (2, 13), (12, 14), (0, 3), (11, 13), (16, 17), (4, 15), (4, 4),
   (18, 20), (19, 21), (0, 13), (12, 23), (4, 24), (0, 20), (25, 26), (5, 22), (5, 5), (27, 29),
   (28, 30), (6, 31), (6, 6), (0, 33), (32, 34), (21, 25), (5, 36), (30, 37), (6, 38), (34, 39),
   (7, 35), (7, 7), (40, 42), (41, 43), (0, 29), (28, 45), (6, 46), (34, 47), (37, 45), (6, 49),
   (34, 50), (7, 48), (42, 51), (52, 53), (8, 44), (8, 8), (54, 56), (55, 57), (14, 16),
   (20, 59), (19, 60), (25, 60), (5, 61), (29, 62), (63, 64), (0, 4), (20, 24), (66, 67),
   (5, 68), (45, 69), (6, 65), (33, 70), (71, 72), (6, 27), (72, 74), (7, 73), (42, 75),
   (76, 77), (60, 66), (29, 79), (63, 80), (6, 81), (34, 82), (5, 27), (45, 84), (6, 85),
   (34, 86), (7, 83), (42, 87), (88, 89), (8, 78), (56, 90), (91, 92), (9, 58), (9, 9), (93, 95),
   (94, 96), (2, 4), (0, 98), (2, 3), (0, 100), (4, 101), (0, 102), (5, 99), (29, 103),
   (104, 105), (0, 14), (4, 107), (20, 101), (108, 109), (13, 20), (0, 111), (5, 110), (29, 112),
   (113, 114), (6, 106), (33, 115), (116, 117), (21, 66), (6, 119), (33, 85), (120, 121),
   (7, 118), (42, 122), (123, 124), (0, 104), (0, 114), (6, 126), (33, 127), (128, 129), (4, 11),
   (21, 131), (5, 132), (45, 133), (33, 134), (120, 135), (7, 130), (42, 136), (137, 138),
   (8, 125), (56, 139), (140, 141), (4, 13), (60, 143), (5, 59), (29, 144), (145, 146),
   (102, 111), (5, 148), (45, 149), (6, 147), (33, 150), (151, 152), (0, 5), (30, 154), (4, 18),
   (67, 156), (5, 157), (45, 158), (6, 155), (33, 159), (160, 161), (7, 153), (42, 162),
   (163, 164), (0, 12), (20, 166), (0, 167), (5, 166), (29, 168), (169, 170), (0, 67), (29, 172),
   (0, 173), (6, 171), (33, 174), (175, 176), (17, 100), (20, 178), (156, 179), (0, 179),
   (5, 180), (29, 181), (182, 183), (23, 100), (20, 185), (0, 186), (29, 187), (0, 188),
   (6, 184), (33, 189), (190, 191), (7, 177), (42, 192), (193, 194), (8, 165), (56, 195),
   (196, 197), (9, 142), (95, 198), (199, 200), (10, 97), (10, 10), (201, 203), (202, 204),
   (205, 205), (206, 206)]

set_option maxRecDepth 100000 in
theorem runtimeGates_length : runtimeGates.length = 197 := by decide +kernel

/-- One gate on a register file held as bits of a number, with the next free register. -/
def gateStep (rk : ℕ × ℕ) (g : ℕ × ℕ) : ℕ × ℕ :=
  (rk.1 ||| ((!(rk.1.testBit g.1 || rk.1.testBit g.2)).toNat <<< rk.2), rk.2 + 1)

/-- The register file after the whole program on runtime inputs `x` (bits 0–8 of `x` in registers
2–10, register 1 true). -/
def runtimeRegisters (x : ℕ) : ℕ := (runtimeGates.foldl gateStep (2 ||| (x <<< 2), 11)).1

/-- The program's answer on runtime inputs `x`. -/
def runtimeAnswer (x : ℕ) : Bool := (runtimeRegisters x).testBit 207

set_option maxRecDepth 100000 in
/-- Every gate reads only constants, inputs or earlier gates' registers. -/
theorem runtimeGates_causal : ∀ k < 197, (runtimeGates.getD k (0, 0)).1 < 11 + k ∧
    (runtimeGates.getD k (0, 0)).2 < 11 + k := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every input register `2–10` is read by some gate. -/
theorem runtimeGates_inputs : ∀ r < 9, ∃ k < 197, (runtimeGates.getD k (0, 0)).1 = r + 2 ∨
    (runtimeGates.getD k (0, 0)).2 = r + 2 := by decide +kernel

end
end MindFormal.A705SupportPrograms
