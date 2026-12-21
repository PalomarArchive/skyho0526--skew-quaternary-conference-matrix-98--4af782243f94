module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem pair_labels_sign {G : Type*} (a : (Fin 2 × G) × Fin 2) : IsSign (pairSign a) := by
  unfold pairSign IsSign
  split <;> simp

set_option maxHeartbeats 4000000 in

theorem paired_J {ν G : Type*} [DecidableEq ν] [DecidableEq G] [AddCommGroup G]
    (e : ν ≃ Fin 2 × G) :
    pairedMatrix e (constructionJ G) = pairK ν := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have he : (e a = e b) ↔ a = b := e.injective.eq_iff
  rcases ha : e a with ⟨p, x⟩
  rcases hb : e b with ⟨q, y⟩
  have he' : ((p, x) = (q, y)) ↔ a = b := by simpa [ha, hb] using he
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp_all [pairedMatrix, signedReindex, pairSign, pairedCoordinates,
      negateSecondCoordinate, constructionJ, reversal, pairK, pairJ0,
      Matrix.kronecker_apply, Matrix.comp_apply, finProdFinEquiv, Matrix.one_apply]

end F12658i13
