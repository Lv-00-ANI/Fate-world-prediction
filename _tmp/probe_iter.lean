import Mathlib.Tactic
open FateV2.Loop
example (η obs : ℝ) (n : ℕ) (pred : ℝ) :
    residual obs ((writeBack η obs)^[n] pred) = (1 - η) ^ n * residual obs pred := by
  induction n generalizing pred with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, writeBack_residual]
    ring