/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/

module
public import Cslib.Crypto.Primitives.ECC.Curves.Curve1174Prime
public import Cslib.Crypto.Primitives.ECC.TwistedEdwardsCurve
public import Cslib.Crypto.Systems.Elligator.LegendreSymbol
public meta import Mathlib.Data.ZMod.Defs

/-!
# Curve1174

This file collects the data of the elliptic curve Curve1174 of [Bernstein2013a], Section 4: its
base field, its Edwards model, the fact that its Edwards coefficient is a non-square, and the base
point of Section 4.1.

Nothing here mentions Elligator: Curve1174 is described directly as the complete Edwards curve
$$ x ^ 2 + y ^ 2 = 1 - 1174 x ^ 2 y ^ 2 $$
over the prime field $\mathbb{F}_q$ with $q = 2 ^ {251} - 9$, using only the general Edwards curve
API of `Cslib.Crypto.Primitives.ECC.TwistedEdwardsCurve`. That the Elligator 1 construction
reproduces exactly this curve from its parameter `s` is the subject of
`Cslib.Crypto.Systems.Elligator.Elligator1.Curve1174`.
All numerical statements are checked by kernel computation. Field elements of `F1174` are `Fin`
residues, so `decide` evaluates ring operations directly; the two places where an exponent is
astronomically large (the primality certificate and the quadratic character) go through the binary
modular exponentiation of `Cslib.Crypto.Systems.Elligator.PrimalityCertificate`.

## Main definitions

* `q1174`, `F1174`: the characteristic `q = 2 ^ 251 - 9` and the base field `F_q`.
* `curve1174`: Curve1174 as the Edwards curve with coefficient `-1174`.
* `basePoint1174`: the base point `(4/V, 3/5)` of [Bernstein2013a], Section 4.1.

## Main results

* `prime_q1174`, `card_F1174`, `q1174_mod_four`: `F1174` is a field with `q = 2 ^ 251 - 9`
  elements and `q ≡ 3 (mod 4)`.
* `curve1174_equation`, `curve1174_isValid`: the defining equation and nonsingularity of the model.
* `χ_neg1174_eq_neg_one`, `neg1174_not_isSquare`: `-1174` is a non-square in `F1174`, which is
  the completeness criterion quoted in Section 4.1.
* `basePointV_montgomery`, `basePoint1174_mem_affinePoints`: the point `(U, V) = (4, V)` of
  Section 4.1 lies on the Montgomery model, and the corresponding point `(4/V, 3/5)` lies on
  Curve1174.

## References
See [Bernstein2013a], Section 4.
-/

@[expose] public section

namespace Cslib.Crypto.Primitives.ECC.Curves.Curve1174

open Cslib.Crypto.Systems.Elligator Cslib.Crypto.Systems.Elligator.LegendreSymbol
open Cslib.Crypto.Primitives.PrimalityCertificate

set_option maxRecDepth 20000

/-! ### The base field -/
/-- The characteristic of the Curve1174 base field, `q = 2 ^ 251 - 9`. -/
def q1174 : ℕ := 3618502788666131106986593281521497120414687020801267626233049500247285301239

/-- The numeral defining `q1174` is `2 ^ 251 - 9`. -/
lemma q1174_eq_two_pow : q1174 = 2 ^ 251 - 9 := by
  unfold q1174
  norm_num
lemma prime_q1174 : Nat.Prime q1174 := q1174_prime

instance : Fact (Nat.Prime q1174) := ⟨prime_q1174⟩
instance : NeZero q1174 := ⟨by trivial⟩

/-- The Curve1174 base field `F_q` with `q = 2 ^ 251 - 9`. -/
abbrev F1174 : Type := ZMod q1174

/-- `F1174` has `q1174` elements. -/
lemma card_F1174 : Fintype.card F1174 = q1174 := ZMod.card q1174

/-- `q ≡ 3 (mod 4)`; among other things this is one of the standing hypotheses of Elligator 1. -/
lemma q1174_mod_four : q1174 % 4 = 3 := by decide

/-- The cardinality of `F1174` is congruent to `3` modulo `4`. -/
lemma card_F1174_mod_four : Fintype.card F1174 % 4 = 3 := by
  rw [card_F1174]
  exact q1174_mod_four

instance : IsCardThreeModFour F1174 := ⟨card_F1174_mod_four⟩

/-- `q1174` is a prime power. -/
lemma q1174_isPrimePow : IsPrimePow q1174 := prime_q1174.prime.isPrimePow

/-! ### The curve -/
/-- Curve1174, the complete Edwards curve with coefficient `-1174` over `F1174`. -/
def curve1174 : TwistedEdwardsCurve F1174 := edwardsCurve (-1174 : F1174)

/-- The defining equation of Curve1174: `x ^ 2 + y ^ 2 = 1 - 1174 x ^ 2 y ^ 2`. -/
lemma curve1174_equation (x y : F1174) :
    curve1174.Equation x y ↔ x ^ 2 + y ^ 2 = 1 - 1174 * x ^ 2 * y ^ 2 := by
  rw [curve1174, edwardsCurve_equation_iff]
  ring_nf

/-- Curve1174 is a valid (nonsingular) Edwards model. -/
lemma curve1174_isValid : curve1174.IsValid := by
  rw [curve1174, edwardsCurve_isValid_iff]
  simp only [isUnit_iff_ne_zero]
  exact ⟨by decide, by decide, by decide⟩
/-! ### The Edwards coefficient is a non-square -/
/-- The quadratic character of the Edwards coefficient is `-1`. -/
lemma χ_neg1174_eq_neg_one : χ (-1174 : F1174) = -1 := by
  have hneg :
    ((3618502788666131106986593281521497120414687020801267626233049500247285300065 : ℕ) : F1174)
    = -1174 := by decide
  have hone :
    ((3618502788666131106986593281521497120414687020801267626233049500247285301238 : ℕ) : F1174)
    = -1 := by decide
  rw [χ_eq_pow (-1174 : F1174), card_F1174, ← hneg, ← hone]
  exact natCast_pow_eq_natCast _ _ _ 256 (by decide) (by decide)

/-- `-1174` is not a square in `F1174`; by [Bernstein2013a], Section 4.1 this is what makes
Curve1174 a complete Edwards curve. -/
lemma neg1174_not_isSquare : ¬IsSquare (-1174 : F1174) := by
  intro hsq
  have hne : (-1174 : F1174) ≠ 0 := by decide
  have h1 : χ (-1174 : F1174) = 1 := (χ_eq_one_iff_isSquare hne).2 hsq
  rw [χ_neg1174_eq_neg_one] at h1
  exact absurd h1 (by decide)

/-! ### The base point -/
/-- The `V`-coordinate of the base point of Section 4.1 on the Montgomery model
`(4/1175) V ^ 2 = U ^ 3 + (4/1175 - 2) U ^ 2 + U`, at `U = 4`. -/
def basePointV : F1174 := 19225777642111670230408712442205514783403012708409058383774613284963344096
/-- The base point `(x, y) = (4/V, 3/5)` of Curve1174 given in [Bernstein2013a], Section 4.1. -/
def basePoint1174 : F1174 × F1174 :=
  (1732556372810548511963925612826482930760269237516198826254492409990286433383,
   2171101673199678664191955968912898272248812212480760575739829700148371180744)

/-- The point `(U, V) = (4, V)` of [Bernstein2013a], Section 4.1 lies on the Montgomery model
`(4/1175) V ^ 2 = U ^ 3 + (4/1175 - 2) U ^ 2 + U` to which Curve1174 is birationally equivalent. -/
lemma basePointV_montgomery :
    (4 / 1175 : F1174) * basePointV ^ 2 = 4 ^ 3 + (4 / 1175 - 2) * 4 ^ 2 + 4 := by
  have h : (1175 : F1174) ≠ 0 := by decide
  have key : (4 / 1175 : F1174)
    = 3276669759268734891773391703437338669039342119261743620691033760223924732356 := by
      rw [div_eq_iff h]
      decide
  rw [key]
  decide

/-- The first coordinate of the base point is `4/V`. -/
lemma basePoint1174_fst : basePoint1174.1 * basePointV = 4 := by decide

/-- The second coordinate of the base point is `3/5`. -/
lemma basePoint1174_snd : basePoint1174.2 * 5 = 3 := by decide

/-- The base point of Section 4.1 lies on Curve1174. -/
lemma basePoint1174_mem_affinePoints : basePoint1174 ∈ curve1174.affinePoints := by
  rw [TwistedEdwardsCurve.affinePoints, Set.mem_ofPred_eq, curve1174_equation]
  decide

end Cslib.Crypto.Primitives.ECC.Curves.Curve1174
