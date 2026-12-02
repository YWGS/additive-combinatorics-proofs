import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Dist

namespace SidonNumerics
open scoped BigOperators

def weight {m : ℕ} (i : Fin m) : ℕ := (i.val+1)*(m-i.val)

def StrictBound (k n m : ℕ) : Prop :=
  k * (∑ i : Fin m, ∑ j : Fin m, weight i * weight j * (if i=j then n else k)) <
    ∑ i : Fin m, ∑ j : Fin m, weight i * weight j * (n - Nat.dist i.val j.val)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem bound13 : StrictBound 13 228 103 := by unfold StrictBound; decide
theorem bound14 : StrictBound 14 262 111 := by unfold StrictBound; decide
theorem bound15 : StrictBound 15 298 123 := by unfold StrictBound; decide
theorem bound17 : StrictBound 17 376 157 := by unfold StrictBound; decide
theorem bound20 : StrictBound 20 510 209 := by unfold StrictBound; decide

end SidonNumerics
