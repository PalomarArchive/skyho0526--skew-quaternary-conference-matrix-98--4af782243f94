module

public import F12658i13.Defs
public import F12658i13.N_B2
public import F12658i13.N_B3

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem constructionJ_skew (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (constructionJ G).transpose = -constructionJ G := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;>
    simp [constructionJ, Matrix.comp_apply, Matrix.transpose_apply, reversal,
      Matrix.neg_apply, eq_neg_iff_add_eq_zero, add_comm]

theorem construction_anticommute {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : Fin 4 → G → ℝ) (hf : InputSkew f) :
    constructionS f * constructionJ G + constructionJ G * constructionS f = (-2 : ℝ) • 1 := by
  let A := kernelMatrix (f 0)
  let B := kernelMatrix (f 1)
  let C := kernelMatrix (f 2)
  let D := kernelMatrix (f 3)
  let R := reversal G
  have hr : R * R = 1 := (reversal_involutive G).2
  have ha : R * A = A.transpose * R := (reversal_kernel (f 0)).2.2
  have hb : R * B = B.transpose * R := (reversal_kernel (f 1)).2.2
  have hc : R * C = C.transpose * R := (reversal_kernel (f 2)).2.2
  have hd : R * D = D.transpose * R := (reversal_kernel (f 3)).2.2
  have hA : A + A.transpose = (2 : ℝ) • 1 := hf.1
  have hB : B + B.transpose = (2 : ℝ) • 1 := hf.2
  have hc' : R * C * R = C.transpose := (reversal_kernel (f 2)).1
  have hd' : R * D * R = D.transpose := (reversal_kernel (f 3)).1
  have hb' : R * B * R = B.transpose := (reversal_kernel (f 1)).1
  have hct : R * C.transpose * R = C := by
    have := (reversal_kernel (f 2)).1
    calc
      R * C.transpose * R = R * (R * C * R) * R := by rw [this]
      _ = C := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc R R, hr]
  have hdt : R * D.transpose * R = D := by
    have := (reversal_kernel (f 3)).1
    calc
      R * D.transpose * R = R * (R * D * R) * R := by rw [this]
      _ = D := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc R R, hr]
  have he : (A - 1) * R + R * (A - 1) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, ha]
    have h := congrArg (fun X : Matrix G G ℝ => X * R) hA
    simp only [Matrix.add_mul, smul_mul_assoc, Matrix.one_mul] at h
    simp only [two_smul] at h
    simp only [Matrix.one_mul, Matrix.mul_one] at *
    have hzero := sub_eq_zero.mpr h
    abel_nf at hzero ⊢
    exact hzero
  have hbt : R * B.transpose * R = B := by
    calc
      R * B.transpose * R = R * (R * B * R) * R := by rw [hb']
      _ = B := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc R R, hr]
  have hBn : B + B.transpose = (2 : Matrix G G ℝ) := by
    simpa only [two_smul, one_smul, one_add_one_eq_two] using hB
  have hblock :
      ( !![A, B*R, C*R, D*R; -(B*R), A, -(D.transpose*R), C.transpose*R;
        -(C*R), D.transpose*R, A, -(B.transpose*R);
        -(D*R), -(C.transpose*R), B.transpose*R, A] - 1) *
      !![0, R, 0, 0; -R, 0, 0, 0; 0, 0, 0, -R; 0, 0, R, 0] +
      !![0, R, 0, 0; -R, 0, 0, 0; 0, 0, 0, -R; 0, 0, R, 0] *
      ( !![A, B*R, C*R, D*R; -(B*R), A, -(D.transpose*R), C.transpose*R;
        -(C*R), D.transpose*R, A, -(B.transpose*R);
        -(D*R), -(C.transpose*R), B.transpose*R, A] - 1) =
      -(1 + 1 : Matrix (Fin 4) (Fin 4) (Matrix G G ℝ)) := by
    ext i j : 1
    simp only [Matrix.add_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
        Matrix.of_apply, if_true, if_false, zero_mul, mul_zero,
        add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one, neg_mul, mul_neg,
        neg_neg, ← Matrix.mul_assoc, hr, hc', hd', hb', hct, hdt] <;>
      norm_num
    all_goals try simp only [Matrix.mul_assoc, hr, Matrix.mul_one, neg_one_smul,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero, zero_add] 
    all_goals try rw [← Matrix.mul_assoc R, hct]
    all_goals try rw [← Matrix.mul_assoc R, hdt]
    all_goals try rw [← Matrix.mul_assoc R, hc']
    all_goals try rw [← Matrix.mul_assoc R, hd']
    all_goals try rw [← Matrix.mul_assoc R, hbt]
    all_goals try simp only [neg_add_rev, neg_neg, add_zero, zero_add]
    all_goals try { rw [← neg_add, he]; simp }
    all_goals try { rw [← neg_add, hB]; simp [two_smul] }
    all_goals try { rw [add_comm (-B.transpose), ← neg_add, hB]; simp [two_smul] }
    all_goals try abel
    all_goals simp only [neg_smul, one_smul, ← sub_eq_add_neg, Nat.ofNat_pos] 
    all_goals try { change (A - 1) * R + R * (A - 1) = 0; exact he }
    all_goals try rw [← Matrix.mul_assoc R, hb']
    all_goals try { rw [sub_eq_add_neg, ← neg_add, hBn] }
    all_goals try { rw [sub_eq_add_neg, add_comm, ← neg_add, hBn] }
    all_goals try { change -B + -B.transpose = -(1 + 1); rw [← neg_add, hB, two_smul] }
    all_goals try { change -B.transpose + -B = -(1 + 1); rw [add_comm, ← neg_add, hB, two_smul] }
  have h := congrArg (Matrix.compRingEquiv (Fin 4) G ℝ) hblock
  simp only [map_add, map_mul, map_sub, map_one, map_neg,
    Matrix.compRingEquiv_apply] at h
  simpa only [constructionS, constructionH, constructionJ, A, B, C, D, R,
    two_smul, neg_smul] using h

end F12658i13
