/-
KernelDump — raw kernel-level export of a compiled Lean 4.36.0 module set.

Instrument K of the lean-corpus-morphology study.  It reads compiled `.olean` files and writes,
for every constant declared in the selected modules, its kind, its type and (for definitions)
its value as name-table-indexed S-expressions with de Bruijn indices.  Binder names never leave
this program: the export is name-free below the level of global constants, and global constants
are emitted as integer ids resolved through a separate table, so the downstream analysis can
strip or keep them at will.

Usage:
  lean --run KernelDump.lean OUT.jsonl MODE OLEAN_ROOT MODULE...
    MODE = unit     dump every constant of the listed modules (types, def values, proof deps, axioms)
    MODE = control  import the listed modules and dump the type of every theorem declared in a
                    module whose name starts with `Init`
    OLEAN_ROOT      directory holding the compiled .olean tree, or `-` for the toolchain only
-/
import Lean
open Lean

structure DumpState where
  names  : Std.HashMap Name Nat := {}
  order  : Array Name := #[]
  strs   : Std.HashMap String Nat := {}
  sorder : Array String := #[]
  buf    : String := ""
  nodes  : Nat := 0

abbrev DumpM := StateT DumpState IO

def nameId (n : Name) : DumpM Nat := do
  let s ← get
  match s.names[n]? with
  | some i => pure i
  | none =>
    let i := s.order.size
    set { s with names := s.names.insert n i, order := s.order.push n }
    pure i

def strId (v : String) : DumpM Nat := do
  let s ← get
  match s.strs[v]? with
  | some i => pure i
  | none =>
    let i := s.sorder.size
    set { s with strs := s.strs.insert v i, sorder := s.sorder.push v }
    pure i

@[inline] def emit (t : String) : DumpM Unit :=
  modify fun s => { s with buf := s.buf ++ t }

def paramIdx (ps : List Name) (n : Name) : Nat := Id.run do
  let mut i := 0
  for p in ps do
    if p == n then return i
    i := i + 1
  return i

partial def serLevel (ps : List Name) : Level → String
  | .zero => "0"
  | .succ l => "(s " ++ serLevel ps l ++ ")"
  | .max a b => "(m " ++ serLevel ps a ++ " " ++ serLevel ps b ++ ")"
  | .imax a b => "(i " ++ serLevel ps a ++ " " ++ serLevel ps b ++ ")"
  | .param n => "(p " ++ toString (paramIdx ps n) ++ ")"
  | .mvar _ => "?"

def biCode : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

/-- Node budget per expression; an expression above it is reported as too big instead of exported. -/
def nodeBudget : Nat := 3000000

partial def ser (ps : List Name) (e : Expr) : DumpM Unit := do
  modify fun s => { s with nodes := s.nodes + 1 }
  if (← get).nodes > nodeBudget then return
  match e with
  | .bvar i => emit s!"#{i}"
  | .sort l => emit s!"(S {serLevel ps l})"
  | .const n ls =>
    let i ← nameId n
    emit s!"(C {i}"
    for l in ls do emit (" " ++ serLevel ps l)
    emit ")"
  | .app .. =>
    emit "(A "
    ser ps e.getAppFn
    for a in e.getAppArgs do
      emit " "
      ser ps a
    emit ")"
  | .lam _ t b bi =>
    emit s!"(L {biCode bi} "; ser ps t; emit " "; ser ps b; emit ")"
  | .forallE _ t b bi =>
    emit s!"(P {biCode bi} "; ser ps t; emit " "; ser ps b; emit ")"
  | .letE _ t v b _ =>
    emit "(Z "; ser ps t; emit " "; ser ps v; emit " "; ser ps b; emit ")"
  | .lit (.natVal n) => emit s!"(N {n})"
  | .lit (.strVal v) => emit s!"(T {← strId v})"
  | .mdata _ b => ser ps b
  | .proj sn i b =>
    emit s!"(J {← nameId sn} {i} "; ser ps b; emit ")"
  | .fvar _ => emit "(F)"
  | .mvar _ => emit "(M)"

/-- Serialise one expression; `none` when it exceeds the node budget. -/
def serExpr (ps : List Name) (e : Expr) : DumpM (Option String) := do
  modify fun s => { s with buf := "", nodes := 0 }
  ser ps e
  let s ← get
  let r := if s.nodes > nodeBudget then none else some s.buf
  modify fun s => { s with buf := "" }
  pure r

def binderSig (e : Expr) : String := Id.run do
  let mut t := e
  let mut out := ""
  repeat
    match t with
    | .forallE _ _ b bi => out := out ++ biCode bi; t := b
    | .mdata _ b => t := b
    | _ => break
  return out

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def optStr (o : Option String) : Json := match o with
  | some s => Json.str s
  | none => Json.null

def depIds (e : Expr) : DumpM (Array Nat) := do
  let mut out := #[]
  for n in e.getUsedConstants do
    out := out.push (← nameId n)
  pure out

def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let act : CoreM (Array Name) := collectAxioms n
  let (r, _) ← act.toIO { fileName := "<dump>", fileMap := default } { env := env }
  pure r

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `_unknown

def dumpConst (env : Environment) (h : IO.FS.Handle) (full : Bool) (n : Name) (ci : ConstantInfo) :
    DumpM Unit := do
  let ps := ci.levelParams
  let ty ← serExpr ps ci.type
  let mut fields : List (String × Json) := [
    ("r", "const"), ("id", toJson (← nameId n)), ("k", kindOf ci),
    ("mod", toJson (← nameId (moduleOf env n))), ("nlp", toJson ps.length), ("t", optStr ty)]
  if full then
    match ci with
    | .defnInfo v =>
      fields := fields ++ [("v", optStr (← serExpr ps v.value)), ("vd", toJson (← depIds v.value))]
    | .opaqueInfo v =>
      fields := fields ++ [("v", optStr (← serExpr ps v.value)), ("vd", toJson (← depIds v.value))]
    | .thmInfo v =>
      let ax ← axiomsOf env n
      let mut axIds := #[]
      for a in ax do axIds := axIds.push (← nameId a)
      fields := fields ++ [("vd", toJson (← depIds v.value)), ("ax", toJson axIds)]
    | .inductInfo v =>
      let mut allIds := #[]
      for a in v.all do allIds := allIds.push (← nameId a)
      let mut ctorIds := #[]
      for a in v.ctors do ctorIds := ctorIds.push (← nameId a)
      fields := fields ++ [("all", toJson allIds), ("ctors", toJson ctorIds),
        ("np", toJson v.numParams), ("ni", toJson v.numIndices)]
    | .ctorInfo v =>
      fields := fields ++ [("ind", toJson (← nameId v.induct)), ("ci", toJson v.cidx),
        ("np", toJson v.numParams), ("nf", toJson v.numFields)]
    | .recInfo v =>
      let mut allIds := #[]
      for a in v.all do allIds := allIds.push (← nameId a)
      fields := fields ++ [("all", toJson allIds)]
    | _ => pure ()
  h.putStrLn (Json.mkObj fields).compress

def main (args : List String) : IO UInt32 := do
  match args with
  | out :: mode :: root :: mods =>
    let sysroot ← findSysroot
    initSearchPath sysroot (if root == "-" then [] else [System.FilePath.mk root])
    let imports := mods.toArray.map fun m => ({ module := m.toName } : Import)
    let env ← importModules imports {} 0
    let wanted : Std.HashSet Name := Std.HashSet.ofList (mods.map String.toName)
    let h ← IO.FS.Handle.mk out .write
    let full := mode == "unit"
    let pick (n : Name) (ci : ConstantInfo) : Bool :=
      let m := moduleOf env n
      if full then wanted.contains m
      else (m.getRoot == `Init) && (match ci with | .thmInfo _ => true | _ => false)
    let consts := env.constants.fold (init := (#[] : Array (Name × ConstantInfo))) fun acc n ci =>
      if pick n ci then acc.push (n, ci) else acc
    let consts := consts.qsort fun a b => a.1.toString < b.1.toString
    let act : DumpM Unit := do
      for (n, ci) in consts do
        dumpConst env h full n ci
      -- signature + provenance of every constant mentioned anywhere
      let mut i := 0
      while i < (← get).order.size do
        let n := (← get).order[i]!
        let rec_ := match env.find? n with
          | some ci => Json.mkObj [("r", "name"), ("id", toJson i), ("n", n.toString),
              ("k", kindOf ci), ("sig", binderSig ci.type),
              ("mod", (moduleOf env n).toString), ("internal", toJson n.isInternal)]
          | none => Json.mkObj [("r", "name"), ("id", toJson i), ("n", n.toString), ("k", "module")]
        h.putStrLn rec_.compress
        i := i + 1
      let ss := (← get).sorder
      for j in [0:ss.size] do
        h.putStrLn (Json.mkObj [("r", "str"), ("id", toJson j), ("s", ss[j]!)]).compress
    let _ ← act.run {}
    h.putStrLn (Json.mkObj [("r", "end"), ("count", toJson consts.size)]).compress
    return 0
  | _ =>
    IO.eprintln "usage: KernelDump OUT MODE OLEAN_ROOT MODULE..."
    return 2
