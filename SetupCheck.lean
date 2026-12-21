module
import Mathlib

-- Installation check only; this is unrelated to the paper's theorem.
example (a b : ℚ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring
