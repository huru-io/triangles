import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Triangles

variable {V : Type} [Fintype V] [DecidableEq V]

structure Colouring (V : Type) where
  red : V → V → Bool
  symm : ∀ x y, red x y = red y x

variable (G : Colouring V)

def edge (c : Bool) (x y : V) : ℕ :=
  if x ≠ y ∧ G.red x y = c then 1 else 0

def degree (c : Bool) (x : V) := ∑ y, edge G c x y

def mixed (x y z : V) :=
  edge G true x y * edge G false x z + edge G false x y * edge G true x z

def single (x y z : V) : ℕ :=
  if G.red x y = G.red y z ∧ G.red y z = G.red z x then 1 else 0

def valid (x y z : V) : ℕ := if x ≠ y ∧ y ≠ z ∧ z ≠ x then 1 else 0

def triples (f : V → V → V → ℕ) := ∑ x, ∑ y, ∑ z, f x y z

/-- Each single-colour unordered triple occurs in six orders. -/
def orderedMono := triples fun x y z => valid x y z * single G x y z

omit [DecidableEq V] in
theorem rotate (f : V → V → V → ℕ) :
    (∑ x, ∑ y, ∑ z, f y z x) = triples f := by
  rw [Finset.sum_comm]
  unfold triples
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype V] in
theorem local_count (x y z : V) :
    2 * (valid x y z * single G x y z) +
      mixed G x y z + mixed G y z x + mixed G z x y = 2 * valid x y z := by
  by_cases h : x = y
  · subst y
    cases e : G.red z x <;> simp [valid, mixed, edge, e, G.symm x z]
  by_cases k : y = z
  · subst z
    cases e : G.red x y <;> simp [valid, mixed, edge, e, G.symm y x]
  by_cases l : z = x
  · subst z
    cases e : G.red x y <;> simp [valid, mixed, edge, e, G.symm y x]
  unfold mixed edge valid single
  rw [G.symm x z, G.symm y x, G.symm z y]
  cases G.red x y <;> cases G.red y z <;> cases G.red z x <;>
    simp [h, k, l, Ne.symm h, Ne.symm k, Ne.symm l]

theorem mixed_sum : triples (mixed G) =
    ∑ x, (degree G true x * degree G false x + degree G false x * degree G true x) := by
  simp only [triples, mixed, degree, Finset.sum_add_distrib, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Ordered form of Goodman's identity. Both sides count ordered triples. -/
theorem goodman :
    orderedMono G + 3 * (∑ x, degree G true x * degree G false x) =
      triples (valid (V := V)) := by
  have h := congrArg (fun f : V → V → V → ℕ => triples f)
    (show (fun x y z => 2 * (valid x y z * single G x y z) +
      mixed G x y z + mixed G y z x + mixed G z x y) =
      (fun x y z => 2 * valid x y z) from funext fun x => funext fun y =>
        funext fun z => local_count G x y z)
  have r := rotate (mixed G)
  have s := rotate (fun x y z => mixed G y z x)
  unfold triples at s
  rw [r] at s
  simp only [triples, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have m := mixed_sum G
  unfold triples at m
  rw [s, r, mixed_sum G, m] at h
  have swap (x : V) := Nat.mul_comm (degree G false x) (degree G true x)
  simp only [swap, Finset.sum_add_distrib] at h
  have finish (a b c : ℕ) (eq : 2 * a + (b + b) + (b + b) + (b + b) = 2 * c) :
      a + 3 * b = c := by omega
  exact finish (orderedMono G) (∑ x, degree G true x * degree G false x)
    (triples (valid (V := V))) h

/-- The diagonal is excluded, irrespective of its colour. -/
theorem degree_card (x : V) :
    degree G true x + degree G false x + 1 = Fintype.card V := by
  have pair (y : V) :
      edge G true x y + edge G false x y + (if x = y then 1 else 0) = 1 := by
    by_cases h : x = y
    · subst y
      simp [edge]
    · cases e : G.red x y <;> simp [edge, h, e]
  have h := Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl) (fun y _ => pair y)
  simpa [Finset.sum_add_distrib, degree] using h

/-- Choose a first vertex, a different second, then exclude both. -/
theorem total_card :
    triples (valid (V := V)) =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
  let n := Fintype.card V
  have last (x y : V) : (∑ z, valid x y z) = if x = y then 0 else n - 2 := by
    by_cases h : x = y
    · subst y
      simp [valid]
    have point (z : V) :
        valid x y z + (if x = z then 1 else 0) + (if y = z then 1 else 0) = 1 := by
      by_cases hx : x = z
      · subst z
        simp [valid, Ne.symm h]
      by_cases hy : y = z
      · subst z
        simp [valid, h]
      simp [valid, h, hx, hy, Ne.symm hx]
    have count : (∑ z, valid x y z) + 1 + 1 = n := by
      simpa [Finset.sum_add_distrib, n] using
        (Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl) (fun z _ => point z))
    rw [ite_eq_right h]
    omega
  have second (x : V) : (∑ y, ∑ z, valid x y z) = (n - 1) * (n - 2) := by
    have point (y : V) :
        (∑ z, valid x y z) + (if x = y then n - 2 else 0) = n - 2 := by
      rw [last]
      by_cases h : x = y <;> simp [h]
    have count : (∑ y, ∑ z, valid x y z) + (n - 2) = n * (n - 2) := by
      simpa [Finset.sum_add_distrib, n] using
        (Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl) (fun y _ => point y))
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  simp [triples, second, n, Nat.mul_assoc]

private theorem product_bound (a b : ℕ) : a * b ≤ (a + b)^2 / 4 := by
  have aux (x d : ℕ) : 4 * (x * (x + d)) ≤ (x + (x + d))^2 := by
    rw [show (x + (x + d))^2 = 4 * (x * (x + d)) + d^2 by ring]
    omega
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := aux a d
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.mul_comm (b + d) b, Nat.add_comm (b + d) b]
    have := aux b d
    omega

/-- A lower bound on ordered monochromatic triples, without dividing the count. -/
theorem goodman_lower :
    Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) ≤
      orderedMono G + 3 * (Fintype.card V * ((Fintype.card V - 1)^2 / 4)) := by
  have point (x : V) :
      degree G true x * degree G false x ≤ (Fintype.card V - 1)^2 / 4 := by
    have h := product_bound (degree G true x) (degree G false x)
    rw [← degree_card G x, Nat.add_sub_cancel]
    exact h
  rw [← total_card, ← goodman G]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _x : V, ((Fintype.card V - 1)^2 / 4) := Finset.sum_le_sum fun x _ => point x
    _ = _ := by simp

end Triangles

namespace Triangles

/-- Consecutive vertices on a pentagon are red, diagonals are blue. -/
def pentagon : Colouring (Fin 5) where
  red x y := decide ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)
  symm x y := by simp [or_comm]

set_option maxHeartbeats 1000000 in
theorem five_zero : orderedMono pentagon = 0 := by
  decide +kernel

theorem degree_sum_five (G : Colouring (Fin 5)) (x : Fin 5) :
    degree G true x + degree G false x = 4 := by
  have h := degree_card G x
  rw [Fintype.card_fin] at h
  omega

theorem total_five : triples (valid (V := Fin 5)) = 60 := by
  rw [total_card, Fintype.card_fin]

private theorem five_cases (a b : ℕ) (h : a + b = 4) :
    (a * b = 4 ∧ a = 2) ∨ (a * b ≤ 3 ∧ a ≠ 2) := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases this with h'|h'|h'|h'|h' <;> subst a <;> omega

/-- Count ordered triples directly, so a deficit of one mixed pair suffices. -/
theorem five_zero_iff (G : Colouring (Fin 5)) :
    orderedMono G = 0 ↔ ∀ x, degree G true x = 2 := by
  have count := goodman G
  rw [total_five] at count
  have five : (∑ _x : Fin 5, (4 : ℕ)) = 20 := by decide +kernel
  constructor
  · intro h x
    by_contra bad
    have point (y : Fin 5) :
        degree G true y * degree G false y + (if x = y then 1 else 0) ≤ 4 := by
      have cases_y := five_cases _ _ (degree_sum_five G y)
      by_cases e : x = y
      · subst y
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right e]
        omega
    have bound : (∑ y, (degree G true y * degree G false y +
        (if x = y then 1 else 0))) ≤ ∑ _y : Fin 5, (4 : ℕ) :=
      Finset.sum_le_sum fun y _ => point y
    rw [Finset.sum_add_distrib, five] at bound
    have delta : (∑ y : Fin 5, if x = y then (1 : ℕ) else 0) = 1 := by simp
    rw [delta] at bound
    omega
  · intro h
    have degrees (x : Fin 5) : degree G true x * degree G false x = 4 := by
      have := five_cases _ _ (degree_sum_five G x)
      have hx := h x
      omega
    simp only [degrees] at count
    rw [five] at count
    omega

def mono (G : Colouring (Fin 6)) := orderedMono G / 6

theorem degree_sum (G : Colouring (Fin 6)) (x : Fin 6) :
    degree G true x + degree G false x = 5 := by
  have h := degree_card G x
  rw [Fintype.card_fin] at h
  omega

theorem total_six : triples (valid (V := Fin 6)) = 120 := by
  rw [total_card, Fintype.card_fin]

private theorem degree_cases (a b : ℕ) (h : a + b = 5) :
    (a * b = 6 ∧ (a = 2 ∨ a = 3)) ∨ (a * b ≤ 4 ∧ a ≠ 2 ∧ a ≠ 3) := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases this with h'|h'|h'|h'|h'|h' <;> subst a <;> omega
/-- Every red-blue colouring of the complete graph on six vertices has at least two single-colour triangles. -/
theorem six_lower (G : Colouring (Fin 6)) : 2 ≤ mono G := by
  have h := goodman_lower G
  rw [Fintype.card_fin] at h
  change 120 ≤ orderedMono G + 108 at h
  unfold mono
  omega

/-- A single unbalanced vertex loses at least two mixed pairs.
This gap accounts for the integer division by six in mono. -/
theorem six_eq_iff (G : Colouring (Fin 6)) :
    mono G = 2 ↔ ∀ x, degree G true x = 2 ∨ degree G true x = 3 := by
  have count := goodman G
  rw [total_six] at count
  have six : (∑ _x : Fin 6, (6 : ℕ)) = 36 := by decide +kernel
  unfold mono
  constructor
  · intro h x
    by_contra bad
    have point (y : Fin 6) :
        degree G true y * degree G false y + (if x = y then 2 else 0) ≤ 6 := by
      have cases_y := degree_cases _ _ (degree_sum G y)
      by_cases e : x = y
      · subst y
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right e]
        omega
    have bound : (∑ y, (degree G true y * degree G false y +
        (if x = y then 2 else 0))) ≤ ∑ _y : Fin 6, (6 : ℕ) :=
      Finset.sum_le_sum fun y _ => point y
    rw [Finset.sum_add_distrib, six] at bound
    have delta : (∑ y : Fin 6, if x = y then (2 : ℕ) else 0) = 2 := by simp
    rw [delta] at bound
    omega
  · intro h
    have degrees (x : Fin 6) : degree G true x * degree G false x = 6 := by
      have := degree_cases _ _ (degree_sum G x)
      have hx := h x
      omega
    simp only [degrees] at count
    rw [six] at count
    omega

def split : Colouring (Fin 6) where
  red x y := decide (x.val / 3 = y.val / 3)
  symm x y := by simp [eq_comm]
/-- Some red-blue colouring of the complete graph on six vertices has exactly two single-colour triangles. -/
theorem six_sharp : ∃ G : Colouring (Fin 6), mono G = 2 := by
  refine ⟨split, ?_⟩
  apply (six_eq_iff split).2
  intro x
  fin_cases x <;> decide +kernel

end Triangles

namespace Triangles

variable {n : ℕ} (G : Colouring (Fin n))

private def inc (x y z : Fin n) : ℕ := if x < y ∧ y < z then 1 else 0

/-- Count each monochromatic vertex set once, in increasing order. -/
def increasingMono := triples fun x y z => inc x y z * single G x y z

set_option maxHeartbeats 1000000 in
private theorem one_order (x y z : Fin n) :
    valid x y z = (inc x y z + inc x z y) + (inc y z x + inc y x z) +
      (inc z x y + inc z y x) := by
  unfold valid inc
  split_ifs <;> omega

private theorem cyclic_single (x y z : Fin n) :
    single G y z x = single G x y z := by
  unfold single
  cases G.red x y <;> cases G.red y z <;> cases G.red z x <;> decide

private theorem mirror_single (x y z : Fin n) :
    single G x z y = single G x y z := by
  unfold single
  rw [G.symm x z, G.symm z y, G.symm y x]
  cases G.red x y <;> cases G.red y z <;> cases G.red z x <;> decide

/-- Sum over the three choices of first vertex and both directions. -/
private theorem six_orders (f : Fin n → Fin n → Fin n → ℕ) :
    triples (fun x y z => (f x y z + f x z y) + (f y z x + f y x z) +
      (f z x y + f z y x)) = 6 * triples f := by
  let p := fun x y z => f x y z + f x z y
  have swap : (∑ x, ∑ y, ∑ z, f x z y) = triples f := by
    unfold triples
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have twice : triples p = triples f + triples f := by
    unfold triples p
    simp only [Finset.sum_add_distrib]
    unfold triples at swap
    rw [swap]
  have r := rotate p
  have s := rotate (fun x y z => p y z x)
  unfold triples at s
  rw [r] at s
  unfold triples at r s
  change triples (fun x y z => p x y z + p y z x + p z x y) = _
  rw [show triples (fun x y z => p x y z + p y z x + p z x y) =
      triples p + triples p + triples p by
    unfold triples
    simp only [Finset.sum_add_distrib]
    rw [s, r]]
  rw [twice]
  omega

theorem ordered_eq_six :
    orderedMono G = 6 * increasingMono G := by
  unfold orderedMono increasingMono
  rw [← six_orders]
  apply congrArg triples
  funext x y z
  rw [mirror_single G x y z, mirror_single G y z x, mirror_single G z x y,
      cyclic_single G y z x, cyclic_single G x y z, one_order]
  simp only [Nat.add_mul]

theorem mono_eq_increasing (H : Colouring (Fin 6)) :
    mono H = increasingMono H := by
  unfold mono
  rw [ordered_eq_six]
  omega
/-- Goodman's lower bound here uses six times the number of single-colour triangles counted once each in increasing vertex order. -/
theorem increasing_lower :
    n * (n - 1) * (n - 2) ≤
      6 * increasingMono G + 3 * (n * ((n - 1)^2 / 4)) := by
  have h := goodman_lower G
  rw [Fintype.card_fin, ordered_eq_six] at h
  exact h

end Triangles
