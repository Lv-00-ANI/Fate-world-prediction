import FateWorld.FateV2.Loop.WriteBack
open FateV2.Loop
#check @FateV2.Loop.residual
#check @FateV2.Loop.writeBack
example (η obs : ℝ) (n : ℕ) (pred : ℝ) :
    FateV2.Loop.residual obs ((FateV2.Loop.writeBack η obs)^[n] pred)
      = (1 - η) ^ n * FateV2.Loop.residual obs pred := by
  induction n generalizing pred with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, FateV2.Loop.writeBack_residual]
    ring