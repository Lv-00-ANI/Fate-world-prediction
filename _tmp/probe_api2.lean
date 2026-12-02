import Lean
open Lean Elab Command
#check @resolveGlobalConstNoOverload
#check @realizeGlobalConstNoOverload
#check @realizeGlobalConstNoOverloadWithInfo
#check @String.split
#check @String.toName
#check @List.filterMap
#check @Lean.collectAxioms