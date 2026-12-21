module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem kernel_transpose {G : Type*} [AddCommGroup G] (f : G → ℝ) :
    (kernelMatrix f).transpose = kernelMatrix (fun t => f (-t)) := by
  ext a b
  simp [kernelMatrix, neg_sub]

theorem kernel_commute {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℝ) :
    Commute (kernelMatrix f) (kernelMatrix g) := by
  classical
  change kernelMatrix f * kernelMatrix g = kernelMatrix g * kernelMatrix f
  ext a b
  simp only [Matrix.mul_apply, kernelMatrix, Matrix.of_apply]
  let e : G ≃ G := { toFun := fun x => a + b - x
                     invFun := fun x => a + b - x
                     left_inv := by intro x; simp
                     right_inv := by intro x; simp }
  apply Fintype.sum_equiv e
  intro x
  dsimp [e]
  rw [mul_comm]
  congr 1 <;> congr 1 <;> simp only [sub_eq_add_neg, neg_add_rev, neg_neg] <;> abel

end F12658i13
