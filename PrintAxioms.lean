import MindFormal

/-!
Prints the axioms of every theorem the book's sections of `INDEX.md` list, one line each, and fails unless every one of
them rests on `propext`, `Classical.choice` and `Quot.sound` alone (`papers/PrintAxioms.lean` does the same for the
papers' sections). After `lake build`, from the package root:

    lake env lean PrintAxioms.lean
-/

open Lean Elab Command

run_cmd do
  let text := ((← IO.FS.readFile "INDEX.md").splitOn "\n## The papers\n").head!
  let mut names : Array String := #[]
  let mut seen : Std.HashSet String := {}
  for s in text.splitOn "`" do
    if s.startsWith "MindFormal." && !seen.contains s then
      names := names.push s
      seen := seen.insert s
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut other := 0
  for s in names do
    let n := s.toName
    unless (← getEnv).contains n do throwError "{n} is not a declaration"
    let axioms ← collectAxioms n
    IO.println s!"{n}: {", ".intercalate (axioms.toList.map toString)}"
    if axioms.any (!standard.contains ·) then other := other + 1
  IO.println s!"{names.size} theorems; {other} rest on an axiom other than propext, Classical.choice and Quot.sound"
  unless other == 0 do throwError "an indexed theorem rests on another axiom"
