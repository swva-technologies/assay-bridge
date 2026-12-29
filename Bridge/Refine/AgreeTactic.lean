module

public import Bridge.Refine.Agree
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Cases
public meta import Lean.Meta.Tactic.Generalize
public meta import Lean.Meta.Match.MatcherApp.Basic

/-!
# Proving that two builds agree

`scripts/translate.sh` translates each crate twice: with overflow checks, in the namespace of the
crate, and without them, in `<crate>.unchecked`. `agree` proves `Agrees x y` for the two versions
of a piece of code by walking through both at once, with the rules of `Bridge.Refine.Agree`. When it
meets a call of a function that differs between the versions, it uses the theorem about that
function: one marked `@[agrees]`, or else one that it proves on the spot, from the two definitions,
and adds under the name `<function>.agrees`. `derive_agrees f g` proves these theorems for `f` and
`g`, and with them those for all functions that `f` and `g` call; `derive_agrees_all` proves them
for a whole crate.

A function that takes a trait dictionary is compared on two dictionaries whose methods agree. The
relation between dictionaries is a structure marked `@[agrees_relation]`, one per trait, with a
proof `refl` that a dictionary is related to itself.

None of this is trusted: every step produces a proof that Lean's kernel checks.
-/

public meta section

open Lean Meta Elab

namespace Bridge.Refine

/-! ## What is known about functions and traits -/

/-- The theorems marked `@[agrees]`, by the function that they are about, with the function on
the other side. -/
initialize agreesExt :
    SimplePersistentEnvExtension (Name × Name × Name) (NameMap (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (f, r) => m.insert f r
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m (f, r) => m.insert f r) m) {}
  }

/-- The relations marked `@[agrees_relation]`, by the trait that they are about. -/
initialize agreesRelationExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (s, rel) => m.insert s rel
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m (s, r) => m.insert s r) m) {}
  }

/-- The two sides of a statement `Agrees x y`, or of a relation between two dictionaries. -/
def agreesSides? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const c _ := e.getAppFn | return none
  let rels := agreesRelationExt.getState (← getEnv)
  unless c == ``Agrees || rels.any (fun _ r => r == c) do return none
  let args := e.getAppArgs
  if args.size < 2 then return none
  return some (args[args.size - 2]!, args[args.size - 1]!)

initialize registerBuiltinAttribute {
  «name» := `agrees
  descr := "a theorem for the tactic `agree`: a function agrees with its unchecked version"
  applicationTime := .afterTypeChecking
  add := fun decl _ kind => do
    unless kind == .global do throwError "`agrees` cannot be local"
    let (f, f') ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun _ concl => do
        let some (x, y) ← agreesSides? concl
          | throwError "the conclusion is not `Agrees` or a relation marked `agrees_relation`"
        let .const f _ := x.getAppFn | throwError "the left side does not start with a constant"
        let .const f' _ := y.getAppFn | throwError "the right side does not start with a constant"
        return (f, f')
    modifyEnv fun env => agreesExt.addEntry env (f, decl, f') }

initialize registerBuiltinAttribute {
  «name» := `agrees_relation
  descr := "a relation between two dictionaries of a trait, for the tactic `agree`"
  applicationTime := .afterTypeChecking
  add := fun decl _ kind => do
    unless kind == .global do throwError "`agrees_relation` cannot be local"
    let s ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun xs _ => do
        let some x := xs.back? | throwError "not a relation"
        let .const s _ := (← inferType x).getAppFn | throwError "not a relation between structures"
        return s
    modifyEnv fun env => agreesRelationExt.addEntry env (s, decl) }

/-! ## Comparing the two versions as written -/

/-- Pairs of constants already compared. -/
abbrev Compared := Std.HashMap (Name × Name) Bool

/-- Unfold an abbreviation at the head of a term. -/
def unfoldAbbrev? (e : Expr) : CoreM (Option Expr) := do
  let .const c us := e.getAppFn | return none
  unless ← isReducible c do return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  return some ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs)

mutual

/-- Are the two terms the same, up to the names of constants with the same definition? Proofs
always count as the same. A positive answer is confirmed by the kernel, so this need not be
trusted. -/
partial def sameTerm (a b : Expr) : StateT Compared CoreM Bool := do
  if a == b then return true
  match a, b with
  | .mdata _ a, b => sameTerm a b
  | a, .mdata _ b => sameTerm a b
  | .lam _ t a _, .lam _ t' a' _ => sameTerm t t' <&&> sameTerm a a'
  | .forallE _ t a _, .forallE _ t' a' _ => sameTerm t t' <&&> sameTerm a a'
  | .letE _ t v a _, .letE _ t' v' a' _ => sameTerm t t' <&&> sameTerm v v' <&&> sameTerm a a'
  | .proj s i a, .proj s' i' a' => pure (s == s' && i == i') <&&> sameTerm a a'
  | a, b =>
    let env ← getEnv
    -- An imported theorem is recorded in the environment as an axiom, but as what it was here.
    let isProof (e : Expr) : Bool := match e.getAppFn with
      | .const c _ => wasOriginallyTheorem env c
      | _ => false
    if isProof a && isProof b then return true
    if a.isApp && b.isApp && a.getAppNumArgs == b.getAppNumArgs then
      if ← sameTerm a.getAppFn b.getAppFn then
        for x in a.getAppArgs, y in b.getAppArgs do
          unless ← sameTerm x y do return false
        return true
    match a, b with
    | .const c us, .const c' us' => if us == us' then if ← sameConst c c' then return true
    | _, _ => pure ()
    -- The two may write a type such as `Usize` with a different abbreviation.
    if let some a ← unfoldAbbrev? a then return ← sameTerm a b
    if let some b ← unfoldAbbrev? b then return ← sameTerm a b
    return false

/-- Do the two constants have the same definition? -/
partial def sameConst (c c' : Name) : StateT Compared CoreM Bool := do
  if c == c' then return true
  if let some r := (← get)[(c, c')]? then return r
  -- A constant that occurs in its own definition is compared as different.
  modify (·.insert (c, c') false)
  let r ← match (← getConstInfo c), (← getConstInfo c') with
    | .defnInfo d, .defnInfo d' =>
      if d.levelParams.length != d'.levelParams.length then pure false else
      sameTerm d.value (d'.value.instantiateLevelParams d'.levelParams
        (d.levelParams.map Level.param))
    | _, _ => pure false
  modify (·.insert (c, c') r)
  return r

end

/-- The version of `c` in the build without checks: the constant of the same name in the namespace
`<crate>.unchecked`. -/
def uncheckedName? (env : Environment) (c : Name) : Option Name :=
  match c.components with
  | crate :: rest =>
    let c' := rest.foldl (· ++ ·) (crate ++ `unchecked)
    if env.contains c' then some c' else none
  | [] => none

/-! ## The tactic -/

/-- Has the application `e` one of the given constants as its head? -/
def headIn (e : Expr) (cs : List Name) : Bool :=
  match e.getAppFn with
  | .const c _ => cs.contains c
  | _ => false

/-- The value of a step that always returns: `ok a` or `lift a`. -/
def returned? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Aeneas.Std.Result.ok 2 || e.isAppOfArity ``Aeneas.Std.lift 2 then
    some e.appArg! else none

/-- The rules for the checked operations, by operation. -/
def checkedRules : List (Name × List Name) :=
  [(``HAdd.hAdd, [``Agrees.usize_add, ``Agrees.u32_add, ``Agrees.u64_add, ``Agrees.i16_add,
      ``Agrees.i32_add, ``Agrees.i64_add, ``Agrees.u8_add, ``Agrees.u16_add]),
   (``HSub.hSub, [``Agrees.usize_sub, ``Agrees.u32_sub, ``Agrees.u64_sub, ``Agrees.i16_sub,
      ``Agrees.i32_sub, ``Agrees.i64_sub, ``Agrees.u8_sub, ``Agrees.u16_sub]),
   (``HMul.hMul, [``Agrees.usize_mul, ``Agrees.u32_mul, ``Agrees.u64_mul, ``Agrees.i16_mul,
      ``Agrees.i32_mul, ``Agrees.i64_mul, ``Agrees.u8_mul, ``Agrees.u16_mul]),
   (``HShiftLeft.hShiftLeft, [``Agrees.u32_shl, ``Agrees.u64_shl, ``Agrees.u8_shl_i,
      ``Agrees.u16_shl_i, ``Agrees.u32_shl_i, ``Agrees.u64_shl_i, ``Agrees.usize_shl_i,
      ``Agrees.i16_shl_i, ``Agrees.i32_shl_i, ``Agrees.i64_shl_i,
      ``Agrees.u8_shl_u, ``Agrees.u16_shl_u, ``Agrees.u32_shl_u,
      ``Agrees.u64_shl_u, ``Agrees.usize_shl_u, ``Agrees.i16_shl_u, ``Agrees.i32_shl_u, ``Agrees.i64_shl_u]),
   (``HShiftRight.hShiftRight, [``Agrees.u32_shr, ``Agrees.u64_shr, ``Agrees.u8_shr_i,
      ``Agrees.u16_shr_i, ``Agrees.u32_shr_i, ``Agrees.u64_shr_i, ``Agrees.usize_shr_i,
      ``Agrees.i16_shr_i, ``Agrees.i32_shr_i, ``Agrees.i64_shr_i,
      ``Agrees.u8_shr_u, ``Agrees.u16_shr_u, ``Agrees.u32_shr_u,
      ``Agrees.u64_shr_u, ``Agrees.usize_shr_u, ``Agrees.i16_shr_u, ``Agrees.i32_shr_u, ``Agrees.i64_shr_u])]

/-- Whether a type is `Result` of a machine integer. -/
def isScalarResult (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  unless t.isAppOfArity ``Aeneas.Std.Result 1 do return false
  let r ← whnfR t.appArg!
  return r.isAppOfArity ``Aeneas.Std.UScalar 1 || r.isAppOfArity ``Aeneas.Std.IScalar 1

/-- Steps that only the checked version may have. -/
def droppable : List Name := [``Aeneas.Std.massert, ``HMod.hMod, ``HAdd.hAdd]

/-- Reduce a side to its first step: unfold `let`s, apply functions, select the branch of a `match`
on a constructor and the field of a dictionary that is written out. -/
partial def headStep (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  if e.isAppOf ``Aeneas.Std.uncurry && e.getAppNumArgs ≥ 5 then
    if let some e ← unfoldDefinition? e then return ← headStep e
  if let .const c _ := e.getAppFn then
    if let some info ← getProjectionFnInfo? c then
      if e.getAppNumArgs > info.numParams then
        let s ← whnfR (e.getArg! info.numParams)
        if let some ctor ← isConstructorApp? s then
          let field := s.getArg! (ctor.numParams + info.i)
          return ← headStep (mkAppN field (e.getAppArgs.extract (info.numParams + 1)
            e.getAppNumArgs)).headBeta
  return e

/-- The theorem about the constant `c`, if there is one. -/
def findAgrees? (c : Name) : CoreM (Option Name) :=
  return (agreesExt.getState (← getEnv)).find? c |>.map (·.1)

/-- Compare two terms in the context of the goal. -/
def same (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  (sameTerm a b).run' {}

/-- Do the two sides call the same function, or are they both a `match`, an `if` or the like? -/
partial def sameHead (a b : Expr) : MetaM Bool := do
  match a.getAppFn, b.getAppFn with
  | .const c _, .const c' _ =>
    if c == c' || uncheckedName? (← getEnv) c == some c' then return true
    if ((agreesExt.getState (← getEnv)).find? c).any (·.2 == c') then return true
    if (← isMatcher c) && (← isMatcher c') then return true
    match ← unfoldAbbrev? b with
    | some b => sameHead a b
    | none => return false
  | _, _ => return true

/-- What a `match` that is stuck waits for: a variable, or a term that is not a constructor. -/
partial def stuckOn (e : Expr) : MetaM (Option Expr) := do
  let e ← whnfCore e
  if let some ctor ← isConstructorApp? e then
    for a in e.getAppArgs.extract ctor.numParams e.getAppNumArgs do
      let t ← whnfR (← inferType a)
      if t.isAppOf ``Prod then
        if let some r ← stuckOn a then return some r
    return none
  return some e

/-- Match the arguments of the two sides of a theorem's conclusion with those of the goal, and
return the hypotheses that remain to be proved. -/
def useTheorem (g : MVarId) (thm : Expr) (x y : Expr) : MetaM (Option (List MVarId)) := do
  let (ms, _, concl) ← forallMetaTelescope (← inferType thm)
  let some (l, r) ← agreesSides? concl | return none
  let align (l x : Expr) (strict : Bool) : MetaM Bool := do
    let las := l.getAppArgs
    let xas := x.getAppArgs
    unless las.size == xas.size do return false
    unless ← isDefEq (← inferType l) (← inferType x) do return false
    unless ← same (← instantiateMVars l.getAppFn) x.getAppFn <||> isDefEq l.getAppFn x.getAppFn do
      return false
    for la in las, xa in xas do
      let la ← instantiateMVars la
      if la.isMVar then
        unless ← isDefEq la xa do return false
      else if strict then
        unless ← isDefEq la xa <||> same la xa do return false
      else
        unless ← same la xa <||> isDefEq la xa do return false
    return true
  unless ← align l x true do return none
  unless ← align r y false do return none
  g.assign (mkAppN thm ms)
  let mut rest := []
  for m in ms do
    if ← pure m.isMVar <&&> notM m.mvarId!.isAssigned then rest := m.mvarId! :: rest
  return some rest.reverse

mutual

/-- Prove a goal `Agrees x y`, a relation between dictionaries, or either under quantifiers. Goals
that no rule applies to are returned. -/
partial def agreeCore (g : MVarId) : MetaM (List MVarId) := g.withContext do
  checkSystem "agree"
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isForall then
    let (_, g) ← g.intro1
    return ← agreeCore g
  let some (x, y) ← agreesSides? t | return [g]
  if t.isAppOf ``Agrees then
    agreeSteps g (← headStep x) (← headStep y)
  else
    let x ← headStep x
    let y ← headStep y
    -- A relation without `refl` (one that ties methods to other dictionaries) needs a theorem.
    if ← pure (t.getAppFn.isConst && (← getEnv).contains (t.getAppFn.constName! ++ `refl)) <&&>
        same x y then
      let .const rel us := t.getAppFn | return [g]
      g.assign (mkAppN (.const (rel ++ `refl) us) t.getAppArgs.pop)
      return []
    if let some gs ← useLocal g x y then return gs
    if let some gs ← useGlobal g x y then return gs
    return [g]

/-- Use a hypothesis. -/
partial def useLocal (g : MVarId) (x y : Expr) : MetaM (Option (List MVarId)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let s ← saveState
    if let some gs ← useTheorem g d.toExpr x y then return some (← agreeAll gs)
    s.restore
  return none

/-- Use the theorem about the function at the head of `x`, which is proved first if need be. -/
partial def useGlobal (g : MVarId) (x y : Expr) : MetaM (Option (List MVarId)) := do
  let .const c _ := x.getAppFn | return none
  let .const c' _ := y.getAppFn | return none
  unless c == c' || uncheckedName? (← getEnv) c == some c' do
    if let some y ← unfoldAbbrev? y then return ← useGlobal g x y
  let thm? ← match ← findAgrees? c with
    | some thm => pure (some thm)
    | none => if uncheckedName? (← getEnv) c == some c' then some <$> deriveAgrees c else pure none
  let some thm := thm? | return none
  let s ← saveState
  if let some gs ← useTheorem g (← mkConstWithFreshMVarLevels thm) x y then
    return some (← agreeAll gs)
  s.restore
  return none

/-- Prove several goals. -/
partial def agreeAll (gs : List MVarId) : MetaM (List MVarId) := do
  return (← gs.mapM agreeCore).flatten

/-- Compare two programs, given up to their first steps. -/
partial def agreeSteps (g : MVarId) (x y : Expr) : MetaM (List MVarId) := do
  let α := (← whnfR (← instantiateMVars (← g.getType))).getAppArgs[0]!
  let u := (← whnfR (← instantiateMVars (← g.getType))).getAppFn.constLevels!
  let goal (x y : Expr) : MetaM Expr :=
    mkFreshExprSyntheticOpaqueMVar (mkApp3 (.const ``Agrees u) α x y)
  let eq ← same x y <||>
    if let (some v, some w) := (returned? x, returned? y) then withReducible (isDefEq v w)
    else pure false
  if eq then
    g.assign (mkApp2 (.const ``Agrees.refl u) α x)
    return []
  let isBind (e : Expr) : Bool := e.isAppOfArity ``Aeneas.Std.bind 4
  -- A checked operation as the last step on the left: make it a sequence ending in `ok`.
  if !isBind x && checkedRules.any (fun (op, _) => x.isAppOf op) then
    let x' ← mkAppM ``Aeneas.Std.bind #[x, ← mkAppOptM ``Aeneas.Std.Result.ok #[α]]
    let g' ← goal x' y
    g.assign (← mkAppOptM ``Agrees.of_bind_left #[none, x, y, g'])
    return ← agreeSteps g'.mvarId! x' y
  -- Steps that always return.
  if isBind x then
    let a ← headStep x.appFn!.appArg!
    let f := x.appArg!
    if let some v := returned? a then
      let g' ← goal (f.beta #[v]) y
      g.assign (← mkAppOptM ``Agrees.pure_left #[none, none, v, f, y, g'])
      return ← agreeCore g'.mvarId!
    for (op, rules) in checkedRules do
      if a.isAppOf op then
        for rule in rules do
          let s ← saveState
          let (ms, _, concl) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels rule))
          let some (l, r) ← agreesSides? concl | continue
          let las := l.getAppArgs
          if ← isDefEq las[0]! x.getAppArgs[0]! <&&> isDefEq las[2]! a <&&> isDefEq las[3]! f <&&>
              isDefEq r y then
            let ms ← ms.mapM instantiateMVars
            let some h := ms.back? | continue
            let some (x', _) ← agreesSides? (← instantiateMVars (← inferType h)) | continue
            let g' ← goal x'.headBeta y
            g.assign (← mkAppOptM rule ((ms.pop.map some).push g'))
            return ← agreeCore g'.mvarId!
          s.restore
  if isBind y then
    let a ← headStep y.appFn!.appArg!
    let f := y.appArg!
    if let some v := returned? a then
      let g' ← goal x (f.beta #[v])
      g.assign (← mkAppOptM ``Agrees.pure_right #[none, none, v, f, x, g'])
      return ← agreeCore g'.mvarId!
  -- Steps that only the checked version has.
  if isBind x then
    let a ← headStep x.appFn!.appArg!
    let f := x.appArg!
    if isBind a then
      unless ← pure (isBind y) <&&> return isBind (← headStep y.appFn!.appArg!) do
        let steps := a.getAppArgs
        let x' ← mkAppM ``Aeneas.Std.bind #[steps[2]!, ← withLocalDeclD `a steps[0]! fun v => do
          mkLambdaFVars #[v] (← mkAppM ``Aeneas.Std.bind #[steps[3]!.beta #[v], f])]
        let g' ← goal x' y
        g.assign (← mkAppOptM ``Agrees.assoc #[none, none, none, steps[2]!, steps[3]!, f, y, g'])
        return ← agreeCore g'.mvarId!
    let paired ← do
      if isBind y then
        let b ← headStep y.appFn!.appArg!
        -- A scalar step cannot be compared with a step whose result has another type; a loop of
        -- the checked version may return more than the release one, which a hand proof handles.
        if headIn a droppable then same a b
        else sameHead a b <&&> do
          let ta ← inferType a
          let tb ← inferType b
          if (← isScalarResult ta) || (← isScalarResult tb) then isDefEq ta tb else pure true
      else pure !(headIn a droppable)
    unless paired do
      let h ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `a x.getAppArgs[0]! fun v =>
        do mkForallFVars #[v] (mkApp3 (.const ``Agrees u) α (f.beta #[v]) y))
      g.assign (← mkAppOptM ``Agrees.drop #[none, none, a, f, y, h])
      return ← agreeCore h.mvarId!
  -- Two sequences.
  if ← pure (isBind x && isBind y) <&&> isDefEq x.getAppArgs[0]! y.getAppArgs[0]! then
    let xs := x.getAppArgs
    let ys := y.getAppArgs
    let β := xs[0]!
    let .const _ [v, _] := x.getAppFn | return [g]
    let a := xs[2]!
    let b := ys[2]!
    let ga ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (.const ``Agrees [v]) β a b)
    let gf ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `a β fun z => do
      mkForallFVars #[z] (mkApp3 (.const ``Agrees u) α (xs[3]!.beta #[z]) (ys[3]!.beta #[z])))
    g.assign (← mkAppOptM ``Agrees.bind #[none, none, a, b, xs[3]!, ys[3]!, ga, gf])
    return (← agreeCore ga.mvarId!) ++ (← agreeCore gf.mvarId!)
  -- Branches.
  if x.isAppOfArity ``ite 5 && y.isAppOfArity ``ite 5 then
    let xs := x.getAppArgs
    let ys := y.getAppArgs
    if ← same xs[1]! ys[1]! then
      let g₁ ← goal xs[3]! ys[3]!
      let g₂ ← goal xs[4]! ys[4]!
      -- The two conditions may name constants that differ only by namespace, which are
      -- definitionally equal once unfolded (the translator marks constants irreducible).
      g.assign (← withTransparency .all <| mkAppOptM ``Agrees.ite
        #[none, xs[1]!, xs[2]!, ys[2]!, xs[3]!, xs[4]!, ys[3]!, ys[4]!, g₁, g₂])
      return (← agreeCore g₁.mvarId!) ++ (← agreeCore g₂.mvarId!)
  if let some xm ← matchMatcherApp? x then
    if let some ym ← matchMatcherApp? y then
      return ← agreeMatch g x y xm ym
  -- Calls.
  if let some gs ← useLocal g x y then return gs
  if let some gs ← useGlobal g x y then return gs
  -- A last step on one side only.
  if isBind x then
    let y' ← mkAppM ``Aeneas.Std.bind #[y, ← mkAppOptM ``Aeneas.Std.Result.ok #[α]]
    let g' ← goal x y'
    unless isBind y do
      if (returned? y).isNone then
        g.assign (← mkAppM ``Agrees.of_bind_right #[g'])
        return ← agreeCore g'.mvarId!
  else if isBind y then
    if (returned? x).isNone then
      let x' ← mkAppM ``Aeneas.Std.bind #[x, ← mkAppOptM ``Aeneas.Std.Result.ok #[α]]
      let g' ← goal x' y
      g.assign (← mkAppM ``Agrees.of_bind_left #[g'])
      return ← agreeCore g'.mvarId!
  return [← g.replaceTargetDefEq (mkApp3 (.const ``Agrees u) α x y)]

/-- Two `match`es on the same term: split into its cases. -/
partial def agreeMatch (g : MVarId) (x y : Expr) (xm ym : MatcherApp) : MetaM (List MVarId) := do
  unless xm.discrs.size == ym.discrs.size do return [g]
  for i in [0:xm.discrs.size] do
    let some d ← stuckOn xm.discrs[i]! | continue
    let some d' ← stuckOn ym.discrs[i]! | continue
    unless ← same d d' do return [g]
    if d.isFVar then
      let g ← g.replaceTargetDefEq (← mkAppM ``Agrees #[xm.toExpr, ym.toExpr])
      return ← agreeAll ((← g.cases d.fvarId!).map (·.mvarId)).toList
    let abstracted ← withLocalDeclD `r (← inferType d) fun z => do
      let put (m : MatcherApp) (d : Expr) : MetaM Expr := do
        let di ← kabstract m.discrs[i]! d
        return { m with discrs := m.discrs.set! i (di.instantiate1 z) }.toExpr
      mkForallFVars #[z] (← mkAppM ``Agrees #[← put xm d, ← put ym d'])
    let h ← mkFreshExprSyntheticOpaqueMVar abstracted
    g.assign (mkApp h d)
    let (z, g) ← h.mvarId!.intro1
    return ← agreeAll ((← g.cases z).map (·.mvarId)).toList
  return [← g.replaceTargetDefEq (← mkAppM ``Agrees #[x, y])]

/-- State and prove the theorem about the function or the dictionary `c`, and return its name. -/
partial def deriveAgrees (c : Name) : MetaM Name := do
  if let some thm ← findAgrees? c then return thm
  let env ← getEnv
  let some c' := uncheckedName? env c | throwError "`{c}` has no unchecked version"
  let .defnInfo d ← getConstInfo c | throwError "`{c}` is not a definition"
  let .defnInfo d' ← getConstInfo c' | throwError "`{c'}` is not a definition"
  let us := d.levelParams.map Level.param
  let rels := agreesRelationExt.getState env
  let (type, value) ← withLCtx {} {} do
    forallTelescopeReducing d.type fun ps res => do
      -- Duplicate the dictionaries.
      let rec go (i : Nat) (ps' hs : Array Expr) (binders : Array Expr) :
          MetaM (Expr × Expr) := do
        if h : i < ps.size then
          let p := ps[i]
          let pt ← inferType p
          if let .const s ls := pt.getAppFn then
            if let some rel := rels.find? s then
              return ← withLocalDecl ((← p.fvarId!.getUserName).appendAfter "'") .implicit pt
                fun p' => do
                  let r := mkApp2 (mkAppN (.const rel ls) pt.getAppArgs) p p'
                  withLocalDeclD `h r fun hp =>
                    go (i + 1) (ps'.push p') (hs.push hp) (binders ++ #[p, p', hp])
          go (i + 1) (ps'.push p) hs (binders.push p)
        else
          let l := mkAppN (.const c us) ps
          let r := mkAppN (.const c' us) ps'
          let bl := (d.value.beta ps)
          if (d.value.find? (·.isConstOf ``Lean.Order.fix)).isSome then
            throwError "`{c}` is recursive: prove that the two builds agree by `fixpoint_induct`"
          let br := ((d'.value.instantiateLevelParams d'.levelParams us).beta ps')
          let res ← whnfR res
          let differs {α : Type} : MetaM α :=
            throwError "`{c}` differs between the two builds, and has the type{indentExpr res}"
          let (stmt, body) ← do
            match res.getAppFn with
            | .const s ls =>
              if s == ``Aeneas.Std.Result then
                let mk (a b : Expr) := mkApp3 (.const ``Agrees ls) res.appArg! a b
                pure (mk l r, ← mkFreshExprSyntheticOpaqueMVar (mk bl br))
              else if let some rel := rels.find? s then
                let mk (a b : Expr) := mkApp2 (mkAppN (.const rel ls) res.getAppArgs) a b
                let g ← mkFreshExprSyntheticOpaqueMVar (mk bl br)
                pure (mk l r, g)
              else differs
            | _ => differs
          let gs ← if ← pure (stmt.isAppOf ``Agrees) <||> same bl br then agreeCore body.mvarId!
            else agreeAll (← body.mvarId!.constructor)
          unless gs.isEmpty do
            throwError "`{c}`: cannot prove that the two builds agree\n{goalsToMessageData gs}"
          let pr ← instantiateMVars body
          return (← mkForallFVars binders stmt, ← mkLambdaFVars binders pr)
      go 0 #[] #[] #[]
  let thm := c ++ `agrees
  let type ← instantiateMVars type
  addDecl (.thmDecl { «name» := thm, levelParams := d.levelParams, type, value })
  modifyEnv fun env => agreesExt.addEntry env (c, thm, c')
  return thm

end

/-- `agree` proves `Agrees x y`, where `y` is the code `x` as built without overflow checks. It
leaves the goals that it finds no rule for. -/
syntax (name := agreeTac) "agree" : tactic

@[tactic agreeTac, inherit_doc agreeTac] def evalAgree : Tactic.Tactic := fun _ =>
  Tactic.liftMetaTactic agreeCore

/-- `derive_agrees f g` proves that `f` and `g`, and all functions that they call, agree with their
versions in the build without overflow checks. The theorem about `f` is `f.agrees`. -/
syntax (name := deriveAgreesCmd) "derive_agrees " ident+ : command

@[command_elab deriveAgreesCmd, inherit_doc deriveAgreesCmd]
def elabDeriveAgrees : Command.CommandElab := fun stx => do
  for f in stx[1].getArgs do
    Command.liftTermElabM do
      let c ← realizeGlobalConstNoOverloadWithInfo f
      withRef f <| discard <| deriveAgrees c

/-- `derive_agrees_all crate except f g` does this for every function of the crate and for every
dictionary of a trait marked `@[agrees_relation]`, other than `f` and `g`. -/
syntax (name := deriveAgreesAllCmd) "derive_agrees_all " ident (" except " ident+)? : command

@[command_elab deriveAgreesAllCmd, inherit_doc deriveAgreesAllCmd]
def elabDeriveAgreesAll : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let crate := stx[1].getId
    let exceptions ← stx[2][1].getArgs.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
    let env ← getEnv
    let rels := agreesRelationExt.getState env
    -- Every module of the crate is imported, so its constants are in the first stage of the map.
    let cs := env.constants.map₁.fold (init := #[]) fun cs c _ =>
      if crate.isPrefixOf c && !c.isInternalDetail && !exceptions.contains c &&
        c.getString! != "mutual" && (uncheckedName? env c).isSome then cs.push c else cs
    for c in cs.qsort Name.lt do
      let .defnInfo d ← getConstInfo c | continue
      let covered ← forallTelescopeReducing d.type fun _ res => do
        let .const s _ := (← whnfR res).getAppFn | return false
        return s == ``Aeneas.Std.Result || rels.contains s
      if covered then discard <| deriveAgrees c

end Bridge.Refine
