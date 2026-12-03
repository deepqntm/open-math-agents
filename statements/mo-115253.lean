import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Norm.Defs

/-!
# Prime values of shifted number-field norms

[MathOverflow question 115253](https://mathoverflow.net/questions/115253) by Timothy Foo.
Credit @deepqntm.

Question 2 asks whether, for a number-field norm form, the number of primes
$p ≤ N$ for which $p-1$ is a norm of an algebraic integer is $o(N/\log N)$.
The norm form is interpreted on the full ring of integers. Evaluating it in any
integral basis gives the same set of values. The field has degree greater than
one, as in the higher-degree extension of the quadratic example. In degree
one the norm is the identity on the integers.
-/

namespace OMA.S_mo_115253

open scoped NumberField

/-- Count each represented prime once, regardless of the number of norm witnesses. -/
noncomputable def shiftedNormPrimeCount (K : Type*) [Field K] [NumberField K]
    (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter fun p : ℕ =>
    p.Prime ∧ ∃ x : 𝓞 K, Algebra.norm ℚ (x : K) = (p : ℚ) - 1).card

/-- The primes counted by the shifted norm form have zero relative density. -/
theorem main :
    ∀ (K : Type*) [Field K] [NumberField K], 1 < Module.finrank ℚ K →
      Asymptotics.IsLittleO Filter.atTop
        (fun N : ℕ => (shiftedNormPrimeCount K N : ℝ))
        (fun N : ℕ => (N : ℝ) / Real.log N) := by
  sorry

end OMA.S_mo_115253
