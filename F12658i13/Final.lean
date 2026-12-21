module

public import F12658i13.Defs
public import F12658i13.N_A1
public import F12658i13.N_A2
public import F12658i13.N_A3
public import F12658i13.N_A4
public import F12658i13.N_A5
public import F12658i13.N_B1
public import F12658i13.N_B2
public import F12658i13.N_B3
public import F12658i13.N_B4
public import F12658i13.N_B5
public import F12658i13.N_B6
public import F12658i13.N_B7
public import F12658i13.N_C1
public import F12658i13.N_C2
public import F12658i13.N_C3
public import F12658i13.N_D1
public import F12658i13.N_D2
public import F12658i13.N_D3
public import F12658i13.N_D4
public import F12658i13.N_D5
public import F12658i13.N_D6

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

theorem aux_op_R1 : ∃ U : Matrix (Fin 98) (Fin 98) ℂ, QuaternaryConference 98 U := by
  obtain ⟨hSign, hInput, hGram⟩ := realKernel7_properties
  have hGram' : gramSum realKernel7 = (4 * (Fintype.card Plane7 : ℝ)) • 1 := by
    norm_num [Plane7, Fintype.card_prod, ZMod.card]
    exact hGram
  let S₀ := pairedMatrix pairLabels (constructionS realKernel7)
  obtain ⟨hS₀, hSquare, hAnti⟩ := paired_S_properties pairLabels (constructionS realKernel7) _
    (constructionS_skew_sign realKernel7 hSign hInput)
    (constructionS_square realKernel7 hInput hGram')
    (construction_anticommute realKernel7 hInput)
  have hSquare' : S₀ * S₀ = (1 - 2 * (98 : ℝ)) • 1 := by
    norm_num [Plane7, Fintype.card_prod, ZMod.card] at hSquare ⊢
    exact hSquare
  let T := removePairing S₀
  obtain ⟨hTAnti, hTSquare⟩ := remove_pairing_identities S₀ hSquare' hAnti
  have hBlock := anticommuting_pair_blocks T hTAnti
  obtain ⟨hDiag, hOff, hTranspose⟩ := decode_entries S₀ hS₀ hBlock
  obtain ⟨hP, hQ⟩ := decoded_parts_skew S₀ hS₀ hBlock
  obtain ⟨hPartsSquare, hComm⟩ := parts_from_square T hBlock hTSquare
  exact ⟨decodeComplex T, hDiag, hOff, hTranspose,
    complex_parts_gram (by decide) _ _ hP hQ hPartsSquare hComm⟩

end F12658i13
