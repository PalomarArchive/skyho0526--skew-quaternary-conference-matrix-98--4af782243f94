module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

-- D2
theorem anticommuting_pair_blocks {ν : Type*} [Fintype ν] [DecidableEq ν]
    (T : Matrix (ν × Fin 2) (ν × Fin 2) ℝ)
    (hAnti : T * pairK ν + pairK ν * T = 0) :
    PairBlockShape T := by
  intro a b
  have h00 := congrArg (fun M : Matrix (ν × Fin 2) (ν × Fin 2) ℝ => M (a, 0) (b, 0)) hAnti
  have h01 := congrArg (fun M : Matrix (ν × Fin 2) (ν × Fin 2) ℝ => M (a, 0) (b, 1)) hAnti
  simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, pairK,
    Matrix.one_apply, pairJ0, Fin.sum_univ_two] at h00 h01
  constructor <;> linarith

end F12658i13
