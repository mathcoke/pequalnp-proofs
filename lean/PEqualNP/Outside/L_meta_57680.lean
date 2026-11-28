import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_57680_aux

def c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 4]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.and, [6, 7]⟩,
  ⟨.or, [2, 4]⟩,
  ⟨.and, [1, 9]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.or, [2, 12]⟩,
  ⟨.not, [13]⟩,
  ⟨.and, [5, 14]⟩,
  ⟨.or, [11, 15]⟩,
  ⟨.not, [16]⟩], 17⟩

theorem fan_in : PEqualNP.MetaComplexity.FanInTwo c := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c]

theorem size_bound : c.size ≤ 12 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem evaluates : ∀ i j : Fin 6, c.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715571 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end PEqualNP.Outside.L_meta_57680_aux

theorem PEqualNP.Outside.L_meta_57680 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715571 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_57680_aux.c, PEqualNP.Outside.L_meta_57680_aux.fan_in, PEqualNP.Outside.L_meta_57680_aux.size_bound, PEqualNP.Outside.L_meta_57680_aux.evaluates⟩
