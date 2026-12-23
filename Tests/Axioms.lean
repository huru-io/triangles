import Lean
import Triangles

open Lean

namespace AxiomTests

private def unexpected (dependencies : Array Name) : Array Name :=
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  dependencies.filter fun dep => !(allowed.contains dep)

-- Test-only negative control, outside the library's import graph.
axiom probe : True
theorem indirect : True := probe

run_cmd do
  let rejected := unexpected (← collectAxioms ``indirect)
  unless rejected == #[``probe] do
    throwError "expected to detect the test axiom, found {rejected}"
  let extra := unexpected (← collectAxioms ``Triangles.goodman)
  unless extra.isEmpty do
    throwError "Triangles.goodman uses unexpected axioms: {extra}"

#print axioms Triangles.goodman

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.ordered_eq_six)
  unless extra.isEmpty do
    throwError "Triangles.ordered_eq_six uses unexpected axioms: {extra}"

#print axioms Triangles.ordered_eq_six

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.mono_eq_increasing)
  unless extra.isEmpty do
    throwError "Triangles.mono_eq_increasing uses unexpected axioms: {extra}"

#print axioms Triangles.mono_eq_increasing

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.increasing_lower)
  unless extra.isEmpty do
    throwError "Triangles.increasing_lower uses unexpected axioms: {extra}"

#print axioms Triangles.increasing_lower

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.degree_card)
  unless extra.isEmpty do
    throwError "Triangles.degree_card uses unexpected axioms: {extra}"

#print axioms Triangles.degree_card

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.total_card)
  unless extra.isEmpty do
    throwError "Triangles.total_card uses unexpected axioms: {extra}"

#print axioms Triangles.total_card

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.goodman_lower)
  unless extra.isEmpty do
    throwError "Triangles.goodman_lower uses unexpected axioms: {extra}"

#print axioms Triangles.goodman_lower

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.five_zero)
  unless extra.isEmpty do
    throwError "Triangles.five_zero uses unexpected axioms: {extra}"

#print axioms Triangles.five_zero

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.five_zero_iff)
  unless extra.isEmpty do
    throwError "Triangles.five_zero_iff uses unexpected axioms: {extra}"

#print axioms Triangles.five_zero_iff

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.six_lower)
  unless extra.isEmpty do
    throwError "Triangles.six_lower uses unexpected axioms: {extra}"

#print axioms Triangles.six_lower

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.six_eq_iff)
  unless extra.isEmpty do
    throwError "Triangles.six_eq_iff uses unexpected axioms: {extra}"

#print axioms Triangles.six_eq_iff

run_cmd do
  let extra := unexpected (← collectAxioms ``Triangles.six_sharp)
  unless extra.isEmpty do
    throwError "Triangles.six_sharp uses unexpected axioms: {extra}"

#print axioms Triangles.six_sharp

end AxiomTests
