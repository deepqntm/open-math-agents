import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Nth

/-!
# The greedy partition of the primes into uniquely representable blocks

[OEIS A337065](https://oeis.org/A337065) by Eric Angelini and Jean-Marc Falcoz.
Credit @deepqntm.

Starting at $2$, take the shortest block of at least two consecutive primes
whose sum has exactly one representation by a block of at least two
consecutive primes. Start the next block at the next unused prime. The
conjecture is that this procedure continues indefinitely. Uniqueness is
among blocks anywhere in the prime sequence, including blocks that use
previously used primes. The shortest eligible block has the least eligible
sum since every prime is positive.
-/

namespace OMA.S_oeis_a337065

open scoped BigOperators

/-- Sum a block of `len` primes starting at zero-based index `start`. -/
noncomputable def primeBlockSum (start len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, Nat.nth Nat.Prime (start + i)

/-- The block sum uniquely determines its starting index and length. -/
def uniquePrimeBlock (start len : ℕ) : Prop :=
  2 ≤ len ∧ ∀ start' len', 2 ≤ len' →
    primeBlockSum start' len' = primeBlockSum start len → start' = start ∧ len' = len

/-- The block boundaries exist for every greedy step. -/
theorem main :
    ∃ boundary : ℕ → ℕ, boundary 0 = 0 ∧ ∀ n : ℕ,
      boundary n + 2 ≤ boundary (n + 1) ∧
      uniquePrimeBlock (boundary n) (boundary (n + 1) - boundary n) ∧
      ∀ len : ℕ, uniquePrimeBlock (boundary n) len →
        boundary (n + 1) - boundary n ≤ len := by
  sorry

end OMA.S_oeis_a337065
