module

public import F12658i13.Defs
public import F12658i13.N_B2

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem constructionH_skew {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : Fin 4 → G → ℝ) (hf : InputSkew f) :
    constructionH f + (constructionH f).transpose = (2 : ℝ) • 1 := by
  have hs (k : Fin 4) := (reversal_kernel (f k)).2.1
  have ht (k : Fin 4) : (kernelMatrix (f k)).transpose = kernelMatrix (fun x => f k (-x)) := by
    ext a b
    simp [kernelMatrix, Matrix.transpose_apply, neg_sub]
  have hs2 (k : Fin 4) := (reversal_kernel (fun x => f k (-x))).2.1
  simp only [← ht] at hs2
  ext ⟨i,a⟩ ⟨j,b⟩
  have ha := congrArg (fun M : Matrix G G ℝ => M a b) hf.1
  have hs' (k : Fin 4) := congrArg (fun M : Matrix G G ℝ => M a b) (hs k)
  have hs2' (k : Fin 4) := congrArg (fun M : Matrix G G ℝ => M a b) (hs2 k)
  fin_cases i <;> fin_cases j <;>
    simp_all [constructionH, Matrix.comp_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq] <;>
    simpa [kernelMatrix, neg_sub] using ha

lemma aux_B3_neg (x : ℝ) (h : IsSign x) : IsSign (-x) := by
  rcases h with h | h <;> simp [IsSign, h]

theorem constructionS_skew_sign {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : Fin 4 → G → ℝ) (hSign : ∀ k x, IsSign (f k x)) (hf : InputSkew f) :
    SkewSign (constructionS f) := by
  have hH : ∀ a b, IsSign (constructionH f a b) := by
    intro ⟨i,a⟩ ⟨j,b⟩
    have hkr (k : Fin 4) (a b : G) : IsSign ((kernelMatrix (f k) * reversal G) a b) := by
      rw [kernel_mul_reversal_apply]
      exact hSign k _
    have htr (k : Fin 4) (a b : G) : IsSign (((kernelMatrix (f k)).transpose * reversal G) a b) := by
      have ht : (kernelMatrix (f k)).transpose = kernelMatrix (fun x => f k (-x)) := by
        ext x y
        simp [kernelMatrix, Matrix.transpose_apply, neg_sub]
      rw [ht, kernel_mul_reversal_apply]
      exact hSign k _
    fin_cases i <;> fin_cases j <;>
      simp only [constructionH, Matrix.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.neg_apply]
      <;> first | exact hSign 0 _ | exact hkr _ _ _ | exact htr _ _ _ |
        (apply aux_B3_neg; exact hkr _ _ _) |
        (apply aux_B3_neg; exact htr _ _ _)
  have hh := constructionH_skew f hf
  constructor
  · intro a
    have h := congrArg (fun M : Matrix (Fin 4 × G) (Fin 4 × G) ℝ => M a a) hh
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      if_pos rfl, smul_eq_mul, mul_one] at h
    simp only [constructionS, Matrix.sub_apply, Matrix.one_apply, if_pos rfl]
    linarith
  constructor
  · intro a b hab
    simpa [constructionS, Matrix.sub_apply, Matrix.one_apply, hab] using hH a b
  · ext a b
    have h := congrArg (fun M : Matrix (Fin 4 × G) (Fin 4 × G) ℝ => M b a) hh
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.neg_apply, constructionS, Matrix.sub_apply] at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> linarith

end F12658i13
