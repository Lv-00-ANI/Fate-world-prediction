import Mathlib.Tactic
#check @Function.iterate_succ_apply'
#check @Function.iterate_succ
#check @Function.iterate_zero
#check @Nat.iterate
example (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : f^[n+1] x = f (f^[n] x) := by
  rw [Function.iterate_succ_apply']