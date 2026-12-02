import Lean
open Lean
-- 探针：确认 ConstantInfo 的构造子与 isProp
#check @ConstantInfo.thm
#check @ConstantInfo.defn
#check @Meta.isProp
#check @Lean.Elab.Command.liftTermElabM
#check @isTheorem