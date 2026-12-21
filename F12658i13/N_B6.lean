module

public import F12658i13.Defs
public import F12658i13.N_B3
public import F12658i13.N_B4
public import F12658i13.N_B5

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem constructionH_gram {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : Fin 4 → G → ℝ) (hGram : gramSum f = (4 * (Fintype.card G : ℝ)) • 1) :
    constructionH f * (constructionH f).transpose = (4 * (Fintype.card G : ℝ)) • 1 := by
  let M := constructionH f * (constructionH f).transpose
  have hs : M.transpose = M := by
    simp [M, Matrix.transpose_mul]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst j
    have hd := congrArg (fun X : Matrix G G ℝ => X a b) (construction_gram_diagonal f i)
    have hg := congrArg (fun X : Matrix G G ℝ => X a b) hGram
    simpa [M, blockAt, Matrix.one_apply] using hd.trans hg
  · have hz : M (i,a) (j,b) = 0 := by
      rcases lt_or_gt_of_ne h with hij | hji
      · have hh := congrArg (fun X : Matrix G G ℝ => X a b) (construction_gram_upper f hij)
        simpa [M, blockAt] using hh
      · have hh := congrArg (fun X : Matrix G G ℝ => X b a) (construction_gram_upper f hji)
        have ht := congrArg (fun X : Matrix (Fin 4 × G) (Fin 4 × G) ℝ => X (j,b) (i,a)) hs
        simp only [Matrix.transpose_apply] at ht
        exact ht.trans (by simpa [M, blockAt] using hh)
    simpa [Matrix.one_apply, h] using hz

theorem constructionS_square {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : Fin 4 → G → ℝ) (hf : InputSkew f)
    (hGram : gramSum f = (4 * (Fintype.card G : ℝ)) • 1) :
    constructionS f * constructionS f = (1 - 4 * (Fintype.card G : ℝ)) • 1 := by
  have hs := constructionH_skew f hf
  have hg := constructionH_gram f hGram
  have ht : (constructionH f).transpose = (2 : ℝ) • 1 - constructionH f := by
    rw [← hs]
    abel
  rw [ht] at hg
  simp only [constructionS]
  have he : (2 : ℝ) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℝ) = 1 + 1 := by
    exact two_smul ℝ (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℝ)
  rw [he] at hg
  have hc : (1 - 4 * (Fintype.card G : ℝ)) • (1 : Matrix (Fin 4 × G) (Fin 4 × G) ℝ) = 1 - (4 * (Fintype.card G : ℝ)) • 1 := by
    rw [sub_smul, one_smul]
  rw [hc]
  have hx : (constructionH f - 1) * (constructionH f - 1) = 1 - constructionH f * (1 + 1 - constructionH f) := by
    noncomm_ring
  rw [hx, hg]

end F12658i13
