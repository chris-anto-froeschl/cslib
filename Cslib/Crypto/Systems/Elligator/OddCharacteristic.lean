/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/
module

public import Cslib.Crypto.Systems.Elligator.Context
public import Cslib.Crypto.Systems.Elligator.LegendreSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Finite fields of odd characteristic

Elligator 1 is stated for a finite field `F` with `Fintype.card F % 4 = 3`; Elligator 2 is
stated for *any* finite field of odd characteristic ([Bernstein2013a], Section 5: "We emphasize
that the characteristic is not required to be 3 modulo 4").

This file collects the two facts on the quadratic character that Elligator 2 needs beyond
`Cslib.Crypto.Systems.Elligator.LegendreSymbol`, which already covers odd `q` in general.

## Main results

* `LegendreSymbol.not_isSquare_two_of_card_five_mod_eight`: `2` is a non-square for
  `q ≡ 5 (mod 8)`.
* `LegendreSymbol.χ_neg_one_of_card_one_mod_four`: `χ (-1) = 1` for `q ≡ 1 (mod 4)`.

## References

See [Bernstein2013a], Sections 3.1 and 5.1.
-/

@[expose] public section

namespace Cslib.Crypto.Systems.Elligator

variable {F : Type*} [Field F] [Fintype F]

namespace LegendreSymbol

variable [DecidableEq F]

omit [DecidableEq F] in
/-- For `q ≡ 5 (mod 8)` the element `2` is a non-square, so Elligator 2 may take `u = 2`.

See [Bernstein2013a], Section 5.1. -/
lemma not_isSquare_two_of_card_five_mod_eight (h : Fintype.card F % 8 = 5) :
    ¬IsSquare (2 : F) := by
  rw [FiniteField.isSquare_two_iff]
  omega

/-- For `q ≡ 1 (mod 4)` the element `-1` is a square, so `χ (-1) = 1`.

This is the point where Elligator 2 differs from Elligator 1: see [Bernstein2013a], Theorem 5,
last paragraph ("`χ(±1) = 1`"). -/
lemma χ_neg_one_of_card_one_mod_four [IsCardOneModFour F] : χ (-1 : F) = 1 := by
  have hsq : IsSquare (-1 : F) := by
    refine FiniteField.isSquare_neg_one_iff.mpr ?_
    have := card_mod_four_eq_one (F := F)
    omega
  exact χ_a_eq_one (by simp) hsq

end LegendreSymbol

end Cslib.Crypto.Systems.Elligator
