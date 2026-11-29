import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71726 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494797 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [14, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide
