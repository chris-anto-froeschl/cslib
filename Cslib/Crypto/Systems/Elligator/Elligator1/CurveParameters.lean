/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/
module

public import Cslib.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Cslib.Crypto.Systems.Elligator.FiniteFieldBasic
public import Cslib.Crypto.Systems.Elligator.Context

/-!
# Curve parameters

The parameters `c`, `r`, `d` derived from the Elligator 1 parameter `s`, together with the
nonvanishing and non-square facts about them needed throughout the rest of the development.

## Main results

* `c`, `r`, `d`: the curve parameters of [Bernstein2013a], Section 3.2, Theorem 1.
* `c_mul_sub_one_mul_add_one_ne_zero`: `c(c - 1)(c + 1) ≠ 0`.
* `r_ne_zero`, `four_add_r_ne_zero`, `r_sub_two_ne_zero`: `r`'s nonvanishing facts, used in
  the well-definedness of the auxiliary and output coordinates.
* `not_isSquare_d`, `not_isSquare_one_div_d`, `d_ne_zero_and_d_ne_one`: `d` is neither `0`, `1`, nor
  a square.
* `neg_d_eq_r_add_two_div_r_sub_two`: relates `d` back to `r`, used in Theorem 3.

## References

See [Bernstein2013a], Section 3.2, Theorem 1.
-/

@[expose] public section

namespace Cslib.Crypto.Systems.Elligator.Elligator1.CurveParameters

variable {F : Type*} [Field F]

open Cslib.Crypto.Systems.Elligator.FiniteFieldBasic

variable (D : ParamData F)

section s

/-- `s ^ 2 ≠ 2` for a regular parameter `s`. -/
lemma s_sq_ne_two [IsRegularParam D.s] :
    D.s ^ 2 ≠ 2 :=
  sub_ne_zero.mp (left_ne_zero_of_mul s_sq_ne_pm_two)

/-- `s ^ 2 ≠ -2` for a regular parameter `s`. -/
lemma s_sq_ne_neg_two [IsRegularParam D.s] :
    D.s ^ 2 ≠ -2 :=
  fun h => right_ne_zero_of_mul s_sq_ne_pm_two (add_eq_zero_iff_eq_neg.mpr h)

end s

section c

/-- The parameter `c = 2 / s ^ 2` of [Bernstein2013a], Theorem 1. -/
def c (s : F) : F := 2 / s ^ 2

/-- `c` of the bundled parameter `D.s`. -/
def _root_.Cslib.Crypto.Systems.Elligator.ParamData.c (D : ParamData F) : F := CurveParameters.c D.s

/-- `c ≠ 0` for a nonzero parameter `s`. -/
lemma c_ne_zero [Fintype F] [IsNonzeroParam D.s] [IsCardThreeModFour F] :
    D.c ≠ 0 := by
  unfold ParamData.c c
  exact div_ne_zero two_ne_zero (pow_ne_zero 2 s_ne_zero)

/-- `c ≠ 1`, since `s ^ 2 ≠ 2`. -/
lemma c_ne_one [IsRegularParam D.s] : D.c ≠ 1 := by
  unfold ParamData.c c
  exact div_ne_one_of_ne (s_sq_ne_two D).symm

/-- `c - 1 ≠ 0`, since `c ≠ 1`. -/
lemma c_sub_one_ne_zero [IsRegularParam D.s] : D.c - 1 ≠ 0 :=
  sub_ne_zero.mpr (c_ne_one D)

/-- `c ≠ -1`, since `s ^ 2 ≠ -2`. -/
lemma c_ne_neg_one [IsRegularParam D.s] : D.c ≠ -1 := by
  intro h
  have hs : D.s ^ 2 = -2 := by
    unfold ParamData.c c at h
    grind
  exact s_sq_ne_neg_two D hs

/-- `c + 1 ≠ 0`, since `c ≠ -1`. -/
lemma c_add_one_ne_zero [IsRegularParam D.s] : D.c + 1 ≠ 0 :=
  fun h => c_ne_neg_one D (add_eq_zero_iff_eq_neg.mp h)

/-- `c (c - 1) (c + 1) ≠ 0`, as required in [Bernstein2013a], Theorem 1. -/
lemma c_mul_sub_one_mul_add_one_ne_zero [Fintype F]
    [IsNonzeroParam D.s] [IsRegularParam D.s] [IsCardThreeModFour F] :
    D.c * (D.c - 1) * (D.c + 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (c_ne_zero D) (c_sub_one_ne_zero D)) (c_add_one_ne_zero D)

/-- The parameter `s` is recovered from `c` by `s ^ 2 = 2 / c`. -/
lemma s_sq_eq_two_div_c [Fintype F] [IsCardThreeModFour F] : D.s ^ 2 = 2 / D.c := by
  unfold ParamData.c c
  field_simp [two_ne_zero]

end c

variable [Fintype F]

section r

/-- The parameter `r = c + 1 / c` of [Bernstein2013a], Theorem 1. -/
def r (s : F) : F :=
  let c := c s
  c + 1 / c

/-- `r` of the bundled parameter `D.s`. -/
def _root_.Cslib.Crypto.Systems.Elligator.ParamData.r (D : ParamData F) : F := CurveParameters.r D.s

/-- `r ≠ 0`: otherwise `c ^ 2 = -1`, but `-1` is not a square. -/
lemma r_ne_zero [IsNonzeroParam D.s] [IsCardThreeModFour F] :
    D.r ≠ 0 := by
  intro h
  have hcneg : D.c = -1 / D.c := by
    change D.c + 1 / D.c = 0 at h
    rw [neg_div]
    exact eq_neg_of_add_eq_zero_left h
  have hcsq : D.c ^ 2 = -1 :=
    calc D.c ^ 2 = -1 / D.c * D.c := by rw [← hcneg, sq]
      _ = -1 := div_mul_cancel₀ _ (c_ne_zero D)
  exact not_isSquare_neg_one ⟨D.c, by rw [← hcsq, sq]⟩

/-- `4 + r ≠ 0`: otherwise `-1` would be a square. -/
lemma four_add_r_ne_zero [IsNonzeroParam D.s] [IsCardThreeModFour F] :
    4 + D.r ≠ 0 := by
  intro h_contra
  -- Step 1: clear `1/c` from `r`'s definition.
  have h_quad : D.c ^ 2 + 4 * D.c + 1 = 0 := by
    unfold ParamData.r r at h_contra
    change 4 + (D.c + 1 / D.c) = 0 at h_contra
    rw [← div_left_inj₀ (c_ne_zero D), zero_div, ← h_contra, add_div, add_div, pow_two,
      mul_div_assoc, mul_div_assoc, div_self (c_ne_zero D), mul_one, mul_one]
    ring
  -- Step 2: substitute `c = 2/s²`, clear denominators - `(s²+4)² = 12`.
  let a : F := D.s ^ 2 + 4
  have ha_sq : a ^ 2 = 12 := by
    unfold a
    rw [← mul_left_inj' (pow_ne_zero 2 (s_ne_zero (s := D.s))), zero_mul] at h_quad
    change ((2 / D.s ^ 2) ^ 2 + 4 * (2 / D.s ^ 2) + 1) * D.s ^ 2 = 0 at h_quad
    rw [add_mul, add_mul, ← mul_div_assoc, div_mul_comm, div_self (pow_ne_zero 2 s_ne_zero)]
      at h_quad
    field_simp [s_ne_zero] at h_quad
    linear_combination h_quad
  -- Step 3: halving, `u² = 3`.
  let u : F := a / 2
  have hu_sq : u ^ 2 = 3 := by
    unfold u
    rw [div_pow, ha_sq, ← mul_left_inj' four_ne_zero, div_mul]
    norm_num
    rw [div_self four_ne_zero, div_one]
  -- Step 4: `2u = a`, so `u² - 2u + 1 = 3 - a + 1 = -s²`, giving `((u-1)/s)² = -1`.
  have hu_eq_a : 2 * u = a := by
    unfold u
    rw [mul_div_left_comm, div_self two_ne_zero, mul_one]
  have h_neg_one_sq : (-1 : F) = ((u - 1) / D.s) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 s_ne_zero)]
    ring_nf
    rw [hu_sq]
    unfold u
    rw [div_mul, div_self two_ne_zero]
    ring
  exact not_isSquare_neg_one ⟨_, h_neg_one_sq.trans (sq _)⟩

/-- `r ^ 2 - 2 = c ^ 2 + 1 / c ^ 2`. -/
lemma r_sq_sub_two_eq_c_sq_add_one_div_c_sq [IsNonzeroParam D.s] [IsCardThreeModFour F] :
    D.r ^ 2 - 2 = D.c ^ 2 + 1 / D.c ^ 2 := by
  calc
    D.r ^ 2 - 2 = (D.c + 1 / D.c) ^ 2 - 2 := by rfl
    _ = D.c ^ 2 + 2 * (D.c * (1 / D.c)) + (1 / D.c) ^ 2 - 2 := by ring
    _ = D.c ^ 2 + 2 + 1 / D.c ^ 2 - 2 := by
      ring_nf
      rw [mul_inv_cancel₀ (c_ne_zero D)]
      ring
    _ = D.c ^ 2 + 1 / D.c ^ 2 := by ring

/-- `r - 2 ≠ 0`, since `r - 2 = (c - 1) ^ 2 / c`. -/
lemma r_sub_two_ne_zero [IsNonzeroParam D.s] [IsCardThreeModFour F] [IsRegularParam D.s] :
    D.r - 2 ≠ 0 := by
  have hc_ne_zero := c_ne_zero D
  change (D.c + 1 / D.c) - 2 ≠ 0
  have hceq : (D.c + 1 / D.c) - 2 = (D.c - 1) ^ 2 / D.c := by
    rw [← mul_left_inj' hc_ne_zero, sub_mul, div_mul, div_self hc_ne_zero]
    ring_nf
    rw [mul_inv_cancel₀ hc_ne_zero]
    ring
  rw [hceq]
  have hdnez : (D.c - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (c_sub_one_ne_zero D)
  exact div_ne_zero hdnez hc_ne_zero

end r

section d

/-- The Edwards curve coefficient `d = -(c + 1) ^ 2 / (c - 1) ^ 2` of [Bernstein2013a],
Theorem 1. -/
def d (s : F) : F :=
  let c := c s;
  -(c + 1) ^ 2 / (c - 1) ^ 2

/-- `d` of the bundled parameter `D.s`. -/
def _root_.Cslib.Crypto.Systems.Elligator.ParamData.d (D : ParamData F) : F := CurveParameters.d D.s

/-- `d` is not a square, as required in [Bernstein2013a], Theorem 1. -/
lemma not_isSquare_d [IsRegularParam D.s] [IsCardThreeModFour F] : ¬IsSquare D.d := by
  intro hd
  have hneg : (-1 : F) = D.d * ((D.c - 1) / (D.c + 1)) ^ 2 := by
    change (-1 : F) = -(D.c + 1) ^ 2 / (D.c - 1) ^ 2 * ((D.c - 1) / (D.c + 1)) ^ 2
    field_simp [c_sub_one_ne_zero D, c_add_one_ne_zero D]
  exact not_isSquare_neg_one (by rw [hneg]; exact hd.mul (IsSquare.sq _))

/-- `d ≠ 0`, since `0` is a square. -/
lemma d_ne_zero [IsRegularParam D.s] [IsCardThreeModFour F] : D.d ≠ 0 :=
  fun h => not_isSquare_d D (h ▸ IsSquare.zero)

/-- `1 / d` is not a square either. -/
lemma not_isSquare_one_div_d [IsRegularParam D.s] [IsCardThreeModFour F] :
    ¬IsSquare (1 / D.d) := by
  rintro ⟨a, ha⟩
  have hd_ne_zero := d_ne_zero D
  -- `1/d = a*a ≠ 0` (since `d ≠ 0`), so `a ≠ 0`.
  have ha_ne_zero : a ≠ 0 := by
    rintro rfl
    simp only [one_div, mul_zero, inv_eq_zero] at ha
    exact hd_ne_zero (by rw [ha])
  -- Reciprocal of both sides: `d = 1/(a*a) = (1/a)*(1/a)`.
  apply not_isSquare_d D
  unfold IsSquare
  use 1 / a
  field_simp
  rw [pow_two, ← ha, mul_div_left_comm, div_self hd_ne_zero, mul_one]

/-- `d ≠ 1`, since `1` is a square. -/
lemma d_ne_one [IsRegularParam D.s] [IsCardThreeModFour F] : D.d ≠ 1 :=
  fun h => not_isSquare_d D (h ▸ IsSquare.one)

/-- `d ≠ 0` and `d ≠ 1`. -/
lemma d_ne_zero_and_d_ne_one [IsRegularParam D.s] [IsCardThreeModFour F] :
    D.d ≠ 0 ∧ D.d ≠ 1 :=
  ⟨d_ne_zero D, d_ne_one D⟩

/-- `-d = (r + 2) / (r - 2)`, which relates `d` back to `r`. -/
lemma neg_d_eq_r_add_two_div_r_sub_two [IsNonzeroParam D.s] [IsCardThreeModFour F] :
    -D.d = (D.r + 2) / (D.r - 2) := by
  calc
    -D.d = (D.c + 2 + 1 / D.c) / (D.c - 2 + 1 / D.c) := by
      change -(-(D.c + 1) ^ 2 / (D.c - 1) ^ 2) = (D.c + 2 + 1 / D.c) / (D.c - 2 + 1 / D.c)
      rw [← neg_one_mul]
      nth_rw 2 [← neg_one_mul]
      rw [mul_div_assoc, ← mul_assoc, add_pow_two, sub_pow_two, mul_neg, mul_one, neg_neg,
        one_pow, one_mul, one_div, mul_one]
      nth_rw 1 [← mul_left_inj' (one_ne_zero' F)]
      rw [mul_one]
      nth_rw 3 [← div_self (c_ne_zero D)]
      rw [div_mul_div_comm, add_mul, add_mul, add_mul, sub_mul, ← pow_two,
        inv_mul_cancel₀ (c_ne_zero D)]
    _ = (D.r + 2) / (D.r - 2) := by
      rw [add_assoc, add_comm 2 (1 / D.c), ← add_assoc]
      nth_rw 3 [add_comm]
      rw [← add_sub_assoc]
      nth_rw 3 [add_comm]
      rfl

end d

end Cslib.Crypto.Systems.Elligator.Elligator1.CurveParameters
