module

public import F12658i13.Defs

@[expose] public section

namespace F12658i13

open scoped BigOperators Kronecker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem line_coordinates7 (x : Plane7) (hx : x ≠ 0) :
    (lineCoordinates7 x).1 ≠ 0 ∧
    (lineCoordinates7 x).1 • lineVector7 (lineCoordinates7 x).2 = x ∧
    ∃! p : ZMod 7 × Fin 8, p.1 ≠ 0 ∧ p.1 • lineVector7 p.2 = x := by
  have h : ∀ x : Plane7, x ≠ 0 →
    (lineCoordinates7 x).1 ≠ 0 ∧
    (lineCoordinates7 x).1 • lineVector7 (lineCoordinates7 x).2 = x := by
    intro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> dsimp only <;> decide +kernel
  obtain ⟨h₁, h₂⟩ := h x hx
  refine ⟨h₁, h₂, ⟨lineCoordinates7 x, ⟨h₁, h₂⟩, ?_⟩⟩
  intro ⟨a, b⟩ hp
  have hu : ∀ a : ZMod 7, ∀ b : Fin 8,
      a ≠ 0 → lineCoordinates7 (a • lineVector7 b) = (a, b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> intro ha <;> first | contradiction | (apply Prod.ext <;> decide +kernel)
  have := hu a b hp.1
  rw [hp.2] at this
  exact this.symm

theorem chi7_properties (t : ZMod 7) :
    chi7 (-t) = -chi7 t ∧ (t ≠ 0 → IsSign (chi7 t)) := by
  unfold IsSign
  constructor
  · fin_cases t <;> decide +kernel
  · intro ht
    fin_cases t <;> first | contradiction | (left; decide +kernel) | (right; decide +kernel)

end F12658i13
