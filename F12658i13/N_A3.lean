module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem gram_entry_eq_correlation {G R : Type*} [AddCommGroup G] [Fintype G]
    [CommSemiring R] (f : G → R) (a b : G) :
    (kernelMatrix f * (kernelMatrix f).transpose) a b = correlation f (b - a) := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kernelMatrix, Matrix.of_apply, correlation]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ ?_
  intro x
  congr 1
  congr 1
  simp only [Equiv.subRight_apply]
  abel

end F12658i13
