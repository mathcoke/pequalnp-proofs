import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72042_aux

def c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [1, 2]⟩,
  ⟨.or, [6, 9]⟩,
  ⟨.and, [10, 11]⟩,
  ⟨.or, [7, 9]⟩,
  ⟨.and, [0, 13]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.and, [3, 15]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.or, [8, 17]⟩,
  ⟨.and, [4, 18]⟩,
  ⟨.or, [12, 14]⟩,
  ⟨.or, [16, 19]⟩,
  ⟨.or, [20, 21]⟩,
  ⟨.not, [22]⟩], 23⟩

theorem fanin : PEqualNP.MetaComplexity.FanInTwo c := by
  simp [PEqualNP.MetaComplexity.FanInTwo, c]

end PEqualNP.Outside.L_meta_72042_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_72042 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607851 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72042_aux.c, PEqualNP.Outside.L_meta_72042_aux.fanin, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
