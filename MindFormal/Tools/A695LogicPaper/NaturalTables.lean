import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural
open scoped BigOperators

abbrev Port := Fin 4
abbrev Relation := List Port → Port → Bool

def letters : List Port := [0,1,2,3]

def words : ℕ → List (List Port)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w ↦ letters.map fun j ↦ w++[j]

def battery (m : ℕ) : List (List Port) := (List.range (m+1)).flatMap words

def signature (R : Relation) : ℕ :=
  let W := (battery 2).all fun w ↦ letters.all fun j ↦ letters.all fun i ↦
    !R w i || R (w++[j]) i
  let C := (battery 1).all fun w ↦ letters.all fun j ↦ letters.all fun i ↦
    R (w++[j]) i == R (w++[j,j]) i
  let E := (battery 3).all fun w ↦ (battery 3).all fun v ↦
    !(letters.all fun j ↦ w.count j == v.count j) ||
      letters.all fun i ↦ R w i == R v i
  let T := (battery 2).all fun w ↦ letters.all fun j ↦ letters.all fun i ↦
    !(R w j && R (w++[j]) i) || R w i
  8*W.toNat+4*C.toNat+2*E.toNat+T.toNat

def cautious (R : Relation) : Bool :=
  (battery 2).all fun w ↦ letters.all fun j ↦ letters.all fun i ↦
    !(R w j && R w i) || R (w++[j]) i

def reflexive (R : Relation) : Bool :=
  (battery 3).all fun w ↦ w.all fun i ↦ R w i

def classical (w : List Port) (i : Port) : Bool :=
  w.any fun j ↦ i.val%2 == j.val%2

def crowded (w : List Port) (i : Port) : Bool :=
  if w.toFinset.card=1 then classical w i else w.contains i

def star (w : List Port) (i : Port) : Bool :=
  w.contains i || (decide (2 ≤ i.val) && decide (w.toFinset={0}))

def copy (w : List Port) (i : Port) : Bool :=
  w.contains i || (decide (2 ≤ i.val) &&
    decide ((1:ℚ)/12 ≤ (w.count 0:ℚ)/(1+w.length:ℚ)^2))

def fadedDose (w : List Port) (i : Port) : ℚ :=
  w.foldl (fun d j ↦ d/2+if i=j then 1 else 0) 0

def fading (w : List Port) (i : Port) : Bool :=
  w.contains i || (decide (2 ≤ i.val) &&
    decide ((7:ℚ)/100 ≤ fadedDose w 0/(1+∑ j:Port,fadedDose w j)^2))

def countTwo (w : List Port) (i : Port) : Bool := decide (2 ≤ w.count i)

def cycle (w : List Port) (i : Port) : Bool :=
  w.contains i || w.any fun j ↦ i.val == (j.val+1)%4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
-- Complete kernel checks of all 85 words, including all permutation pairs.
theorem seven_tables :
    [classical,crowded,star,copy,fading,countTwo,cycle].map
      (fun R ↦ (signature R,cautious R,reflexive R)) =
    [(15,true,true),(7,true,true),(7,false,true),(3,false,true),
      (1,false,true),(11,true,false),(14,true,true)] := by decide +kernel

theorem battery_count : (battery 3).length=85 := by decide +kernel

/-- These are different conclusions at the same retained-card interface;
the equal four-bit signatures do not determine cautious monotonicity. -/
theorem crowded_star_witness :
    crowded [0] 2=true ∧ crowded [0,1] 2=false ∧
    crowded [0,2] 2=true ∧ star [0] 3=true ∧ star [0,2] 3=false := by decide +kernel

theorem copy_fade_quantitative :
    (1:ℚ)/(1+2)^2=1/9 ∧ (1:ℚ)/(1+3)^2=1/16 ∧
    fadedDose [0,1] 0/(1+∑ j:Port,fadedDose [0,1] j)^2=2/25 ∧
    fadedDose [0,1,1] 0/(1+∑ j:Port,fadedDose [0,1,1] j)^2=4/121 ∧
    fadedDose [1,1,0] 0/(1+∑ j:Port,fadedDose [1,1,0] j)^2=16/121 := by
  decide +kernel

end MindFormal.A695LogicPaper.Natural
