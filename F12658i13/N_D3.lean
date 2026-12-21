module

public import F12658i13.Defs
public import F12658i13.N_D1

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

lemma aux_D3_skew {n : ℕ} (S₀ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hS : SkewSign S₀) : (removePairing S₀).transpose = -removePairing S₀ := by
  have hk := (pairK_properties (Fin n)).1
  simp only [removePairing, Matrix.transpose_sub, hS.2.2, hk, neg_sub]
  abel

theorem decoded_parts_skew {n : ℕ} (S₀ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hS : SkewSign S₀) (hBlock : PairBlockShape (removePairing S₀)) :
    let T := removePairing S₀
    (pairPartReal T).transpose = -pairPartReal T ∧
      (pairPartImag T).transpose = -pairPartImag T := by
  have hs := aux_D3_skew S₀ hS
  constructor <;> ext a b <;>
    have h₁ := congrFun (congrFun hs (a, 0)) (b, 0) <;>
    have h₂ := congrFun (congrFun hs (a, 0)) (b, 1) <;>
    have hb := (hBlock b a).1 <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h₁ h₂ <;>
    simp only [pairPartReal, pairPartImag, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] <;>
    linarith

theorem decode_entries {n : ℕ} (S₀ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hS : SkewSign S₀) (hBlock : PairBlockShape (removePairing S₀)) :
    let U := decodeComplex (removePairing S₀)
    (∀ a, U a a = 0) ∧
    (∀ a b, a ≠ b → U a b = 1 ∨ U a b = -1 ∨ U a b = Complex.I ∨ U a b = -Complex.I) ∧
    U.transpose = -U := by
  have hp := decoded_parts_skew S₀ hS hBlock
  constructor
  · intro a
    have h₁ := congrFun (congrFun hp.1 a) a
    have h₂ := congrFun (congrFun hp.2 a) a
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h₁ h₂
    apply Complex.ext <;> simp [decodeComplex, complexFromParts] <;> linarith
  constructor
  · intro a b hab
    have h₁ := hS.2.1 (a, 0) (b, 0) (by simp [hab])
    have h₂ := hS.2.1 (a, 0) (b, 1) (by simp [hab])
    simp only [IsSign] at h₁ h₂
    simp only [decodeComplex, complexFromParts, pairPartReal, pairPartImag, Matrix.of_apply,
      removePairing, Matrix.sub_apply, pairK, Matrix.kronecker_apply, Matrix.one_apply,
      if_neg hab, zero_mul, sub_zero]
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      norm_num [h₁, h₂, Complex.ext_iff, Complex.I_re, Complex.I_im]
  · ext a b
    have h₁ := congrFun (congrFun hp.1 a) b
    have h₂ := congrFun (congrFun hp.2 a) b
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h₁ h₂
    apply Complex.ext <;> simp [decodeComplex, complexFromParts, h₁, h₂]

end F12658i13
