module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem complex_parts_gram {n : ℕ} (hn : 0 < n) (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.transpose = -P) (hQ : Q.transpose = -Q)
    (hSquare : P * P + Q * Q = (1 - (n : ℝ)) • 1) (hComm : Commute P Q) :
    complexFromParts P Q * (complexFromParts P Q).conjTranspose =
      (n - 1 : ℕ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext a b
  have hp (i j : Fin n) : P j i = -P i j := by
    have h := congrFun (congrFun hP i) j
    simpa using h
  have hq (i j : Fin n) : Q j i = -Q i j := by
    have h := congrFun (congrFun hQ i) j
    simpa using h
  have hs := congrFun (congrFun hSquare a) b
  have hc := congrFun (congrFun hComm.eq a) b
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hs
  simp only [Matrix.mul_apply] at hc
  apply Complex.ext
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, complexFromParts,
      Matrix.of_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.re_sum, map_nsmul, Complex.one_re,
      Matrix.one_apply, Complex.zero_re]
    simp only [hp _ b, hq _ b]
    simp only [mul_neg, neg_neg, sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, nsmul_eq_mul] 
    have hn' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ n by omega)]; norm_num
    by_cases hab : a = b
    · subst b
      simp [Matrix.natCast_apply, Matrix.one_apply, hn'] at hs ⊢
      linarith
    · simp [Matrix.natCast_apply, hab, Matrix.one_apply] at hs ⊢
      linarith
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, complexFromParts,
      Matrix.of_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_im, Complex.im_sum, map_nsmul, Complex.one_im,
      Matrix.one_apply, Complex.zero_im]
    simp only [hp _ b, hq _ b]
    simp only [mul_neg, neg_neg, ← sub_eq_add_neg, Finset.sum_sub_distrib, nsmul_eq_mul]
    by_cases hab : a = b
    · subst b
      simp [Matrix.natCast_apply] at hc ⊢
      linarith
    · simp [Matrix.natCast_apply, hab] at hc ⊢
      linarith

end F12658i13
