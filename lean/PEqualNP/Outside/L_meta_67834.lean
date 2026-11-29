import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67834_aux

def c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [1, 2]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [13, 9]⟩,
  ⟨.and, [12, 14]⟩,
  ⟨.or, [9, 10]⟩,
  ⟨.and, [0, 16]⟩,
  ⟨.or, [6, 11]⟩,
  ⟨.or, [14, 18]⟩,
  ⟨.and, [3, 19]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.and, [4, 21]⟩,
  ⟨.and, [5, 7]⟩,
  ⟨.or, [15, 17]⟩,
  ⟨.or, [20, 22]⟩,
  ⟨.or, [24, 25]⟩,
  ⟨.or, [26, 23]⟩], 27⟩

theorem monotone : PEqualNP.MetaComplexity.Monotone2 c := by
  simp [PEqualNP.MetaComplexity.Monotone2, c]

end PEqualNP.Outside.L_meta_67834_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_67834 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2763842456 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67834_aux.c, PEqualNP.Outside.L_meta_67834_aux.monotone, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
