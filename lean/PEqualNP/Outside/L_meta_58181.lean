import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_58181_aux

def c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.and, [0, 1]⟩,
  ⟨.not, [7]⟩,
  ⟨.and, [6, 8]⟩,
  ⟨.not, [5]⟩,
  ⟨.and, [3, 10]⟩,
  ⟨.or, [9, 11]⟩,
  ⟨.not, [2]⟩,
  ⟨.and, [12, 13]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.and, [2, 15]⟩,
  ⟨.or, [14, 16]⟩], 17⟩

theorem fan_in : PEqualNP.MetaComplexity.FanInTwo c := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c]

theorem size_bound : c.size ≤ 13 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem evaluates : ∀ i j : Fin 6, c.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491833 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end PEqualNP.Outside.L_meta_58181_aux

theorem PEqualNP.Outside.L_meta_58181 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491833 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_58181_aux.c, PEqualNP.Outside.L_meta_58181_aux.fan_in, PEqualNP.Outside.L_meta_58181_aux.size_bound, PEqualNP.Outside.L_meta_58181_aux.evaluates⟩
