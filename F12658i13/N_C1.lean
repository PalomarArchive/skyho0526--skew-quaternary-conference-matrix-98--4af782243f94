module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

-- C1
theorem signed_reindex_mul {ν ι : Type*} [Fintype ν] [Fintype ι]
    (e : ν ≃ ι) (ε : ν → ℝ) (hε : ∀ a, IsSign (ε a)) (X Y : Matrix ι ι ℝ) :
    signedReindex e ε (X * Y) = signedReindex e ε X * signedReindex e ε Y := by
  classical
  have hs (a : ν) : ε a * ε a = 1 := by
    rcases hε a with h | h <;> rw [h] <;> norm_num
  ext a b
  simp only [signedReindex, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply (Fintype.sum_equiv e.symm _ _ ?_)
  intro i
  simp only [Equiv.apply_symm_apply]
  calc
    _ = ε a * X (e a) i * (ε (e.symm i) * ε (e.symm i)) * Y i (e b) * ε b := by rw [hs]; ring
    _ = _ := by ring

theorem signed_reindex_add {ν ι : Type*}
    (e : ν ≃ ι) (ε : ν → ℝ) (X Y : Matrix ι ι ℝ) :
    signedReindex e ε (X + Y) = signedReindex e ε X + signedReindex e ε Y := by
  ext a b
  simp only [signedReindex, Matrix.of_apply, Matrix.add_apply]
  ring

theorem signed_reindex_scalar_one {ν ι : Type*} [DecidableEq ν] [DecidableEq ι]
    (e : ν ≃ ι) (ε : ν → ℝ) (hε : ∀ a, IsSign (ε a)) (c : ℝ) :
    signedReindex e ε (c • (1 : Matrix ι ι ℝ)) = c • (1 : Matrix ν ν ℝ) := by
  ext a b
  by_cases h : a = b
  · subst b
    rcases hε a with h | h <;> simp [signedReindex, h]
  · have he : e a ≠ e b := fun hab => h (e.injective hab)
    simp [signedReindex, Matrix.one_apply, h, he]

theorem signed_reindex_skew_sign {ν ι : Type*}
    (e : ν ≃ ι) (ε : ν → ℝ) (hε : ∀ a, IsSign (ε a))
    (S : Matrix ι ι ℝ) (hS : SkewSign S) :
    SkewSign (signedReindex e ε S) := by
  rcases hS with ⟨hd, hs, ht⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp [signedReindex, hd]
  · intro a b hab
    have he : e a ≠ e b := fun h => hab (e.injective h)
    rcases hε a with ha | ha <;> rcases hε b with hb | hb <;>
      rcases hs (e a) (e b) he with hc | hc <;>
      simp [signedReindex, IsSign, ha, hb, hc]
  · ext a b
    have h := congrArg (fun M : Matrix ι ι ℝ => M (e a) (e b)) ht
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [Matrix.transpose_apply, Matrix.neg_apply, signedReindex, Matrix.of_apply]
    rw [h]
    ring

end F12658i13
