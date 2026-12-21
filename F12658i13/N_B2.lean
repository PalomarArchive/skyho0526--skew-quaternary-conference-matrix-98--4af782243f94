module

public import F12658i13.Defs
public import F12658i13.N_B1

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem kernel_mul_reversal_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℝ) (a b : G) :
    (kernelMatrix f * reversal G) a b = kernelMatrix f a (-b) := by
  simp [Matrix.mul_apply, reversal]

theorem reversal_involutive (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (reversal G).transpose = reversal G ∧ reversal G * reversal G = 1 := by
  constructor
  · ext a b
    by_cases h : a = -b
    · subst a
      simp [reversal]
    · have hb : b ≠ -a := by
        intro hb
        apply h
        have ht := congrArg Neg.neg hb
        simpa using ht.symm
      simp [reversal, h, hb]
  · ext a b
    simp [Matrix.mul_apply, reversal, Matrix.one_apply]

theorem reversal_kernel {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → ℝ) :
    reversal G * kernelMatrix f * reversal G = (kernelMatrix f).transpose ∧
    (kernelMatrix f * reversal G).transpose = kernelMatrix f * reversal G ∧
    reversal G * kernelMatrix f = (kernelMatrix f).transpose * reversal G := by
  have h : (kernelMatrix f * reversal G).transpose = kernelMatrix f * reversal G := by
    ext a b
    change (kernelMatrix f * reversal G) b a = (kernelMatrix f * reversal G) a b
    rw [kernel_mul_reversal_apply, kernel_mul_reversal_apply]
    simp [kernelMatrix, sub_eq_add_neg, add_comm]
  have hr := (reversal_involutive G).1
  have hi := (reversal_involutive G).2
  have hleft : reversal G * (kernelMatrix f).transpose = kernelMatrix f * reversal G := by
    simpa [Matrix.transpose_mul, hr] using h
  have hconj : reversal G * kernelMatrix f * reversal G = (kernelMatrix f).transpose := by
    have ht := congrArg (fun X => reversal G * X) hleft
    simpa [← Matrix.mul_assoc, hi] using ht.symm
  refine ⟨hconj, h, ?_⟩
  calc
    reversal G * kernelMatrix f = (reversal G * kernelMatrix f * reversal G) * reversal G := by
      rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    _ = (kernelMatrix f).transpose * reversal G := by rw [hconj]

end F12658i13
