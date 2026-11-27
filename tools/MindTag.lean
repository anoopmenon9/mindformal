import Lean
open Lean Meta Elab Command

/-! The clause tag: which clauses of which book entry a theorem states, and the supplied steps it takes. The record is
generated from these tags and the two book files (`book/claims.json`, `book/confirmations.json`); nothing else says
what a theorem states. `#mind_record` prints one JSON line per tagged theorem; `check.py` reads them. -/

/-- What one tag stores: the book entry, the clause numbers the theorem states, and the supplied steps it takes (a
hypothesis, or a field of a hypothesis); no steps means it states them outright. -/
structure ClauseTag where
  entry : String
  clauses : Array Nat
  steps : Array Name
  deriving Inhabited, Repr

syntax (name := clause) "clause " str (ppSpace num)* (" if" (ppSpace ident)+)? : attr

/-- A step names a hypothesis of the theorem, or a field of a hypothesis whose type is a structure. -/
def checkStep (type : Expr) (step : Name) : MetaM Unit :=
  forallTelescope type fun xs _ => do
    let cs := step.components
    let some x ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == cs[0]!)
      | throwError "clause tag: `{step}` names no hypothesis of this theorem"
    if h : cs.length = 2 then
      let some s := (← whnf (← inferType x)).getAppFn.constName?
        | throwError "clause tag: `{cs[0]!}` is not a structure"
      unless (getStructureFieldsFlattened (← getEnv) s).contains cs[1] do
        throwError "clause tag: `{s}` has no field `{cs[1]}`"
    else unless cs.length = 1 do throwError "clause tag: `{step}` is nested too deeply"

initialize clauseAttr : ParametricAttribute ClauseTag ←
  registerParametricAttribute {
    name := `clause
    descr := "the book entry and clauses this theorem states; `if` lists the supplied steps it takes"
    getParam := fun decl stx => do
      let `(attr| clause $e:str $ns:num* $[if $ss:ident*]?) := stx
        | throwError "clause tag: expected `clause \"<entry>\" <clause>* (if <step>+)?`"
      let ci ← getConstInfo decl
      unless ci.isTheorem do throwError "clause tag: `{decl}` is not a theorem"
      let clauses := ns.map (·.getNat)
      if clauses.contains 0 || clauses.toList.eraseDups.length != clauses.size then
        throwError "clause tag: clause numbers must be positive and distinct"
      let steps := (ss.getD #[]).map (·.getId)
      for s in steps do (checkStep ci.type s).run'
      return { entry := e.getString, clauses, steps } }

namespace MindTag

/-- The project module a constant was declared in, if it was declared in one. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  let m := env.header.modules[(← env.getModuleIdxFor? n).toNat]!.module
  if m.getRoot == `MindFormal then some m else none

/-- A statement as the record and the baseline print it. -/
def printStatement (type : Expr) : CommandElabM String := do
  let options := fun (o : Options) =>
    (o.setBool `pp.deepTerms true).set `pp.maxSteps (1000000000 : Nat) |>.setBool `pp.unicode.fun true
  return toString (← liftTermElabM <| withOptions options <| ppExpr type)

/-- What a statement is stated with: the hash of its type, and of every project definition, structure or instance its
type reaches through types and definition values (proofs are not followed). `check.py` hashes the sorted list. -/
def statementInputs (env : Environment) (type : Expr) : Array String := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  let mut stack := type.getUsedConstants
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if (moduleOf env c).isNone then continue
    let some ci := env.find? c | continue
    match ci with
    | .thmInfo _ => continue
    | .defnInfo v =>
      out := out.push s!"{c} {v.type.hash} {v.value.hash}"
      stack := stack ++ v.type.getUsedConstants ++ v.value.getUsedConstants
    | .opaqueInfo v =>
      out := out.push s!"{c} {v.type.hash} {v.value.hash}"
      stack := stack ++ v.type.getUsedConstants ++ v.value.getUsedConstants
    | .inductInfo v =>
      out := out.push s!"{c} {v.type.hash}"
      stack := stack ++ v.type.getUsedConstants ++ v.ctors.toArray
    | .ctorInfo v =>
      out := out.push s!"{c} {v.type.hash}"
      stack := (stack ++ v.type.getUsedConstants).push v.induct
    | _ =>
      out := out.push s!"{c} {ci.type.hash}"
      stack := stack ++ ci.type.getUsedConstants
  return out.qsort (· < ·)

/-- The hypotheses a theorem does not use: neither its checked proof nor the type of a later hypothesis or the
conclusion mentions them. Underscore names get the same check as other names. -/
def unusedHypotheses (ci : ConstantInfo) : MetaM (Array String) := do
  let some value := ci.value? (allowOpaque := true) | throwError "no checked value for {ci.name}"
  forallTelescope ci.type fun xs target => do
    let body := (mkAppN value xs).headBeta
    let mut unused := #[]
    for i in [:xs.size] do
      let x := xs[i]!
      let mut used := (body.find? (· == x)).isSome || (target.find? (· == x)).isSome
      for y in xs[i+1:] do
        used := used || ((← inferType y).find? (· == x)).isSome
      unless used do unused := unused.push (← x.fvarId!.getUserName).toString
    return unused

/-- Made by the compiler for another declaration: a projection, constructor, recursor, matcher, equation lemma or
auxiliary proof. -/
def generated (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n || isMatcherCore env n || u.isInternalDetail ||
  (match env.find? n with | some (.ctorInfo _) | some (.recInfo _) => true | _ => false) ||
  (match u with | .str _ s => ["eq_def", "eq_unfold", "inj", "injEq", "sizeOf_spec"].contains s | _ => false)

/-- Every project declaration that has its own declaration range, read once from each project module's entries. -/
def ranges (env : Environment) : Std.HashMap Name DeclarationRanges := Id.run do
  let mut out := {}
  for i in [:env.header.modules.size] do
    if env.header.modules[i]!.module.getRoot == `MindFormal then
      for (n, r) in declRangeExt.toPersistentEnvExtension.getModuleEntries env i do
        out := out.insert n r
  return out

/-- The source declaration of a project constant: itself if it has its own declaration range and was not generated,
otherwise the nearest enclosing project name, or its public form, that is one; a compiler specialization `f._at_.g`
belongs to `g`; a constant with none is its own. -/
def sourceOf (env : Environment) (ranged : Std.HashMap Name DeclarationRanges) (n : Name) : Name := Id.run do
  let cs := n.components
  let mut p := match cs.reverse.findIdx? (· == `_at_) with
    | some i => (cs.drop (cs.length - i)).foldl (· ++ ·) Name.anonymous
    | none => n
  while !p.isAnonymous do
    for q in [p, privateToUserName p] do
      if ranged.contains q && (moduleOf env q).isSome && !generated env q then return q
    p := p.getPrefix
  return n

/-- Every source declaration the roots use, through types and values; a used source declaration brings everything
generated for it. -/
def walk (roots : Array Name) (src : Std.HashMap Name Name) (children : Std.HashMap Name (Array Name)) :
    CommandElabM NameSet := do
  let env ← getEnv
  let mut used : NameSet := {}
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some s := src[c]? | continue
    unless used.contains s do
      used := used.insert s
      stack := stack ++ children.getD s #[]
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        if src.contains d && !seen.contains d then stack := stack.push d
  return used

end MindTag

/-- One JSON line per tagged theorem, in name order: its module, entry, clauses and steps, its statement as Lean prints
it, the inputs of its statement digest, its axioms, its unused hypotheses and its reading. When the environment
variable `MIND_NAMES` names a file of names, one more line lists those that are not declarations. -/
elab "#mind_record" : command => do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.const2ModIdx do
    if (clauseAttr.getParam? env n).isSome then names := names.push n
  for (n, _) in env.constants.map₂ do
    if (clauseAttr.getParam? env n).isSome then names := names.push n
  for n in names.qsort (·.toString < ·.toString) do
    let some tag := clauseAttr.getParam? env n | continue
    let ci ← getConstInfo n
    let axioms := ((← collectAxioms n).map toString).qsort (· < ·)
    let unused ← liftTermElabM <| MindTag.unusedHypotheses ci
    IO.println <| (Json.mkObj [("name", toJson n), ("module", toJson ((MindTag.moduleOf env n).getD .anonymous)),
      ("entry", toJson tag.entry), ("clauses", toJson tag.clauses), ("steps", toJson (tag.steps.map toString)),
      ("statement", toJson (← MindTag.printStatement ci.type)),
      ("statement_inputs", toJson (s!"{n} {ci.type.hash}" :: (MindTag.statementInputs env ci.type).toList)),
      ("axioms", toJson axioms), ("unused", toJson unused),
      ("reading", toJson ((← findDocString? env n).getD ""))]).compress
  if let some path ← IO.getEnv "MIND_NAMES" then
    let cited ← IO.FS.lines path
    let undeclared := cited.filter fun t => !(env.contains (`MindFormal ++ t.toName) || env.contains t.toName)
    IO.println <| (Json.mkObj [("undeclared", toJson undeclared)]).compress

/-- The dependency walk, when the environment variable `MIND_MODULES` names a file of modules: from the roots (every
tagged theorem, every name in the `MIND_NAMES` file, every declaration of the listed modules) to every source declaration
of the project they use. One JSON line: each module's declarations and how many are used, and every unused declaration
with its module, its full name, its first and last lines and whether it is a theorem. -/
elab "#mind_walk" : command => do
  let some modulesPath ← IO.getEnv "MIND_MODULES" | return
  let env ← getEnv
  let ranged := MindTag.ranges env
  let mut src : Std.HashMap Name Name := {}
  let mut children : Std.HashMap Name (Array Name) := {}
  let mut byModule : Std.HashMap Name (Array Name) := {}
  for (n, _) in env.const2ModIdx do
    if (MindTag.moduleOf env n).isNone then continue
    let s := MindTag.sourceOf env ranged n
    src := src.insert n s
    if s != n then children := children.insert s ((children.getD s #[]).push n)
  for (n, s) in src do
    if n == s then
      let m := (MindTag.moduleOf env s).get!
      byModule := byModule.insert m ((byModule.getD m #[]).push s)
  let mut roots : Array Name := #[]
  for (n, _) in src do
    if (clauseAttr.getParam? env n).isSome then roots := roots.push n
  if let some path ← IO.getEnv "MIND_NAMES" then
    for t in ← IO.FS.lines path do
      for n in [`MindFormal ++ t.toName, t.toName] do
        if src.contains n then
          roots := roots.push n
          break
  for m in ← IO.FS.lines modulesPath do
    let some ds := byModule[m.toName]? | throwError "#mind_walk: no project module {m}"
    roots := roots ++ ds
  let used ← MindTag.walk roots src children
  let mut modules : Array Json := #[]
  let mut unused : Array Json := #[]
  for (m, ds) in byModule.toArray.qsort (·.1.toString < ·.1.toString) do
    modules := modules.push (Json.arr #[toJson m, toJson ds.size, toJson (ds.filter used.contains).size])
    for d in ds.qsort (·.toString < ·.toString) do
      if used.contains d then continue
      let (first, last) := match ranged[d]? with
        | some r => (r.range.pos.line, r.range.endPos.line)
        | none => (0, 0)
      unused := unused.push (Json.mkObj [("module", toJson m), ("name", toJson d), ("first", toJson first),
        ("last", toJson last), ("theorem", toJson ((env.find? d).any (·.isTheorem)))])
  IO.println <| (Json.mkObj [("walk", Json.mkObj [("modules", Json.arr modules), ("unused", Json.arr unused)])]).compress
