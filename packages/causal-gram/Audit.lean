import Lean
import CausalGram

/- External check only. A declaration range distinguishes authored theorems
   from compiler auxiliaries. Occurrence checks are syntactic, not claims
   that a weaker theorem would be false. -/
open Lean Meta

run_meta do
  let header := (← getEnv).header
  let mut total : Nat := 0
  let mut privateCount : Nat := 0
  let mut hypotheses : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    unless (`CausalGram).isPrefixOf mod do continue
    for info in data.constants do
      if let .axiomInfo a := info then
        throwError "unexpected axiom {a.name}"
      let .thmInfo thm := info | continue
      if (← findDeclarationRangesCore? thm.name).isNone then continue
      let deps ← collectAxioms thm.name
      unless deps.isEmpty do throwError "{thm.name} depends on {deps}"
      total := total + 1
      if isPrivateName thm.name then privateCount := privateCount + 1
      let count ← forallTelescope thm.type fun xs _ => do
        -- Apply the whole telescope, including eta-contracted arguments.
        let body := thm.value.betaRev xs.reverse (useZeta := true)
        let mut n : Nat := 0
        for x in xs do
          if ← isProp (← inferType x) then
            unless body.containsFVar x.fvarId! do
              throwError "{thm.name} has unused hypothesis {x}"
            n := n + 1
        return n
      hypotheses := hypotheses + count
  unless privateCount < total do throwError "no public theorems found"
  logInfo m!"{total - privateCount} public + {privateCount} private theorems, axioms [], {hypotheses} Prop hypotheses, 0 unused"
