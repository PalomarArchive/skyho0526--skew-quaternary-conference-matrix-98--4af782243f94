module

public import F12658i13.Defs
public import F12658i13.N_B1
public import F12658i13.N_B2

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

lemma aux_B5_rev_trans {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (g : G → ℝ) :
    reversal G * (kernelMatrix g).transpose = kernelMatrix g * reversal G := by
  have h := (reversal_kernel (fun t => g (-t))).2.2
  simpa only [← kernel_transpose, Matrix.transpose_transpose] using h

theorem construction_gram_upper {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : Fin 4 → G → ℝ) {i j : Fin 4} (hij : i < j) :
    blockAt (constructionH f * (constructionH f).transpose) i j = 0 := by
  let M : Matrix (Fin 4) (Fin 4) (Matrix G G ℝ) :=
    !![kernelMatrix (f 0), kernelMatrix (f 1) * reversal G, kernelMatrix (f 2) * reversal G, kernelMatrix (f 3) * reversal G;
       -(kernelMatrix (f 1) * reversal G), kernelMatrix (f 0), -((kernelMatrix (f 3)).transpose * reversal G), (kernelMatrix (f 2)).transpose * reversal G;
       -(kernelMatrix (f 2) * reversal G), (kernelMatrix (f 3)).transpose * reversal G, kernelMatrix (f 0), -((kernelMatrix (f 1)).transpose * reversal G);
       -(kernelMatrix (f 3) * reversal G), -((kernelMatrix (f 2)).transpose * reversal G), (kernelMatrix (f 1)).transpose * reversal G, kernelMatrix (f 0)]
  have h : constructionH f = Matrix.comp (Fin 4) (Fin 4) G G ℝ M := rfl
  rw [h, Matrix.transpose_comp]
  change blockAt ((Matrix.compRingEquiv (Fin 4) G ℝ) M * (Matrix.compRingEquiv (Fin 4) G ℝ) (M.transpose.map (fun x => x.transpose))) i j = 0
  rw [← map_mul]
  change (M * M.transpose.map (fun x => x.transpose)) i j = 0
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply, Matrix.transpose_apply, M, Matrix.of_apply, Fin.isValue, Fin.cons_zero, Fin.cons_succ]
  all_goals norm_num [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
  all_goals simp only [(reversal_involutive G).1, Matrix.mul_assoc, ← Matrix.mul_assoc (reversal G) (reversal G), (reversal_involutive G).2, Matrix.one_mul]
  all_goals try simp only [aux_B5_rev_trans]
  all_goals try simp only [(reversal_kernel _).2.2]
  all_goals try simp only [← Matrix.mul_assoc, (reversal_involutive G).2, Matrix.mul_one]
  all_goals simp only [← Matrix.mul_assoc, kernel_transpose, (kernel_commute _ _).eq]
  all_goals abel 
end F12658i13
