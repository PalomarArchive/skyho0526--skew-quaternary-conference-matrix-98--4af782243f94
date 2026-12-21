module

public import F12658i13.Defs
public import F12658i13.N_C1
public import F12658i13.N_C2

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem paired_S_properties {ν G : Type*} [Fintype ν] [DecidableEq ν]
    [Fintype G] [DecidableEq G] [AddCommGroup G] (e : ν ≃ Fin 2 × G)
    (S : Matrix (Fin 4 × G) (Fin 4 × G) ℝ) (c : ℝ)
    (hS : SkewSign S) (hSquare : S * S = c • 1)
    (hAnti : S * constructionJ G + constructionJ G * S = (-2 : ℝ) • 1) :
    let S₀ := pairedMatrix e S
    SkewSign S₀ ∧ S₀ * S₀ = c • 1 ∧
      S₀ * pairK ν + pairK ν * S₀ = (-2 : ℝ) • 1 := by
  let labels := Equiv.prodCongr e (Equiv.refl (Fin 2))
  let E := labels.trans (pairedCoordinates G)
  let s := fun a => pairSign (labels a)
  have hs : ∀ a, IsSign (s a) := fun a => pair_labels_sign (labels a)
  have hj : signedReindex E s (constructionJ G) = pairK ν := paired_J e
  change SkewSign (signedReindex E s S) ∧ _
  refine ⟨signed_reindex_skew_sign E s hs S hS, ?_, ?_⟩
  · change signedReindex E s S * signedReindex E s S = c • 1
    rw [← signed_reindex_mul E s hs, hSquare, signed_reindex_scalar_one E s hs]
  · change signedReindex E s S * pairK ν + pairK ν * signedReindex E s S = (-2 : ℝ) • 1
    rw [← hj, ← signed_reindex_mul E s hs, ← signed_reindex_mul E s hs,
      ← signed_reindex_add E s, hAnti, signed_reindex_scalar_one E s hs]

end F12658i13
