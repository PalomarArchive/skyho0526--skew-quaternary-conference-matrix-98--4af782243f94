module

public import F12658i13.Defs
public import F12658i13.N_D4

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem pair_square_expansion {ν : Type*} [Fintype ν]
    (T : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) (hBlock : PairBlockShape T) :
    let P := pairPartReal T
    let Q := pairPartImag T
    T * T = ((2 : ℝ) • (P * P + Q * Q)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (P * Q - Q * P) ⊗ₖ (twoBlockL * twoBlockN) := by
  classical
  dsimp only
  conv_lhs => rw [pair_kronecker_form T hBlock]
  rw [add_mul, mul_add, mul_add]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  obtain ⟨hLL, hNN, hLN, _⟩ := two_block_products
  have hNL : twoBlockN * twoBlockL = -(twoBlockL * twoBlockN) := by
    rw [hLN, neg_neg]
  rw [hLL, hNN, hNL]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
  ring

theorem parts_from_square {n : ℕ} (T : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hBlock : PairBlockShape T) (hSquare : T * T = (-2 * ((n : ℝ) - 1)) • 1) :
    let P := pairPartReal T
    let Q := pairPartImag T
    P * P + Q * Q = (1 - (n : ℝ)) • 1 ∧ Commute P Q := by
  classical
  have h := (pair_square_expansion T hBlock).symm.trans hSquare
  have h00 := fun a b => congrArg (fun M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ => M (a, 0) (b, 0)) h
  have h01 := fun a b => congrArg (fun M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ => M (a, 0) (b, 1)) h
  rw [two_block_products.2.2.2] at h00 h01
  constructor
  · ext a b
    have hh := h00 a b
    simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons] at hh ⊢
    split_ifs at hh ⊢ <;> simp_all <;> linarith
  · change pairPartReal T * pairPartImag T = pairPartImag T * pairPartReal T
    ext a b
    have hh := h01 a b
    simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons] at hh
    simp at hh
    linarith

end F12658i13
