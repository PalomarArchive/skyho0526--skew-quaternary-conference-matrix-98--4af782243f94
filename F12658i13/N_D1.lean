module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem pairK_properties (ν : Type*) [Fintype ν] [DecidableEq ν] :
    (pairK ν).transpose = -pairK ν ∧ pairK ν * pairK ν = -(1 : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) := by
  have hj : pairJ0 * pairJ0 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pairJ0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  constructor
  · ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases i <;> fin_cases j <;> simp [pairK, pairJ0, Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
  · rw [pairK, ← Matrix.mul_kronecker_mul, mul_one, hj]
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hab : a = b <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hab, hij]

theorem remove_pairing_identities {n : ℕ} (S₀ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hSquare : S₀ * S₀ = (1 - 2 * (n : ℝ)) • 1)
    (hAnti : S₀ * pairK (Fin n) + pairK (Fin n) * S₀ = (-2 : ℝ) • 1) :
    let T := removePairing S₀
    T * pairK (Fin n) + pairK (Fin n) * T = 0 ∧
      T * T = (-2 * ((n : ℝ) - 1)) • 1 := by
  dsimp [removePairing]
  have hk := (pairK_properties (Fin n)).2
  constructor
  · calc
      (S₀ - pairK (Fin n)) * pairK (Fin n) + pairK (Fin n) * (S₀ - pairK (Fin n)) =
          (S₀ * pairK (Fin n) + pairK (Fin n) * S₀) - (pairK (Fin n) * pairK (Fin n) + pairK (Fin n) * pairK (Fin n)) := by noncomm_ring
      _ = 0 := by rw [hAnti, hk]; ext i j; simp; ring
  · calc
      (S₀ - pairK (Fin n)) * (S₀ - pairK (Fin n)) =
          S₀ * S₀ - (S₀ * pairK (Fin n) + pairK (Fin n) * S₀) + pairK (Fin n) * pairK (Fin n) := by noncomm_ring
      _ = (-2 * ((n : ℝ) - 1)) • 1 := by rw [hSquare, hAnti, hk]; ext i j; simp; ring

end F12658i13
