import Triangles

open Triangles

-- The empty type has no first vertex.
example (G : Colouring (Fin 0)) : increasingMono G = 0 := by
  simp [increasingMono, triples]

example : increasingMono pentagon = 0 := by
  have h := five_zero
  rw [ordered_eq_six] at h
  omega

example : (∀ G : Colouring (Fin 6), 2 ≤ increasingMono G) ∧
    (∃ G : Colouring (Fin 6), increasingMono G = 2) := by
  constructor
  · intro G
    rw [← mono_eq_increasing]
    exact six_lower G
  · obtain ⟨G, h⟩ := six_sharp
    exact ⟨G, (mono_eq_increasing G).symm.trans h⟩
