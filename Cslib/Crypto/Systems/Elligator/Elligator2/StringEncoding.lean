/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/
module

public import Cslib.Crypto.Systems.Elligator.Elligator2.InvertedMap
public import Cslib.Crypto.Systems.Elligator.StringEncoding

/-!
# String encoding for Elligator 2

This file formalizes Theorem 8 of [Bernstein2013a]: for a prime `q ≡ 1 (mod 4)` with `A ^ 2 - 4B`
a non-square, the map `ψ` is defined on all of `F_q` by Theorem 5, and composing it with the
lower-half string interpretation `σ` of Section 3.4 gives an injective encoding `ι` of the
admissible strings `S` onto `ψ(F_q)`.

As the paper puts it, "The rest of the proof is identical to the proof of Theorem 4 with `φ`
replaced by `ψ`, `τ` replaced by `ρ`, Theorem 1 replaced by Theorem 5, and Theorem 3 replaced by
Theorem 7". Accordingly this file reuses the generic material of
`Cslib.Crypto.Systems.Elligator.StringEncoding`, the
same file that the Elligator 1 proof of Theorem 4 uses, and only supplies the two Elligator 2
inputs: `ψ(-r) = ψ(r)` and the description of the preimages from Theorem 7.

## Main results

* `mem_R_of_nonsquare_disc`: under the hypotheses of Theorem 8 every element of `F_q` is
  admissible, so `ψ` is total.
* `ι`: the encoding `ι(ρ) = ψ(σ(ρ))`.
* `S_card`: the admissible set has `(q + 1) / 2` elements.
* `ι_injective`: `ι` is injective.
* `ψOverR_eq_ιOverS`: the image of `ι` is exactly `ψ(F_q)`.
* `ιToψOverR_bijective`: `ι` is a bijection from `S` onto `ψ(F_q)`.

## References

See [Bernstein2013a], Section 5.4, Theorem 8.
-/

@[expose] public section

namespace Cslib.Crypto.Systems.Elligator.Elligator2

open Cslib.Crypto.Systems.Elligator.FiniteFieldBasic
open Cslib.Crypto.Systems.Elligator.LegendreSymbol
open Cslib.Crypto.Systems.Elligator.StringEncoding
open Cslib.Crypto.Primitives.ECC
open Cslib.Crypto.Systems.Elligator.Elligator2.CurveParameters

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable (P : ParamData F)
variable [IsCardOneModFour F] [IsRegularABParam P.A P.B] [IsNonsquareParam P.u]
  [IsSqrtFun P.sqrt] [IsNonsquareDisc P.A P.B]

omit [DecidableEq F] [IsSqrtFun P.sqrt] in
/-- Under the hypotheses of Theorem 8 the admissible set is all of `F_q`, by Theorem 5. -/
lemma mem_R_of_nonsquare_disc (r : F) : r ∈ P.R := by
  rw [R_eq_univ P]
  exact Set.mem_univ r

/-- The Elligator 2 string encoding of Theorem 8: `ι(ρ) = ψ(σ(ρ))`. -/
def ι (ρ : (@S (Fintype.card F))) : {Q : F × F // Q ∈ P.EOverF} :=
  ψPoint P (σ ρ.val) (mem_R_of_nonsquare_disc P _)

lemma ι_val (ρ : (@S (Fintype.card F))) : (ι P ρ).val = P.ψ (σ ρ.val) := rfl

omit [Field F] [DecidableEq F] [IsRegularABParam P.A P.B] [IsNonsquareParam P.u]
  [IsSqrtFun P.sqrt] [IsNonsquareDisc P.A P.B] in
/-- Part 1 of Theorem 8: the admissible string set `S` has `(q + 1) / 2` elements. -/
theorem S_card : (@S (Fintype.card F)).card = (Fintype.card F + 1) / 2 :=
  S_card_eq_q_add_one_div_two (by have := card_mod_four_eq_one (F := F); omega)

/-- Part 2 of Theorem 8: the encoding `ι` is injective.

Exactly as in Theorem 4: equality of the encoded points gives equality of the field
representatives up to sign by Theorem 7, and membership in the lower half `S` removes the sign. -/
theorem ι_injective [IsPrimeCard F] :
    Function.Injective (fun ρ : (@S (Fintype.card F)) => ι P ρ) := by
  intro ρ ρ' h
  apply Subtype.ext
  apply σ_injective (F := F)
  refine σ_eq_of_eq_or_eq_neg ρ ρ' ?_
  have h' : P.ψ (σ ρ.val) = P.ψ (σ ρ'.val) := congrArg Subtype.val h
  exact eq_or_eq_neg_of_ψ_eq P (mem_R_of_nonsquare_disc P _) (mem_R_of_nonsquare_disc P _) h'

/-- The set of curve points produced by the string encoding `ι`. -/
def ιOverS : Set (F × F) :=
  Set.range (fun ρ : (@S (Fintype.card F)) => (ι P ρ).val)

/-- Part 3 of Theorem 8: the image of the string encoding is exactly `ψ(F_q)`.

For each `t : F` one of `t` and `-t` has a lower-half representative `σ ρ` with `ρ ∈ S`, and
`ψ t = ψ (-t)`. -/
theorem ψOverR_eq_ιOverS [IsPrimeCard F] : P.ψOverR = ιOverS P := by
  ext Q
  constructor
  · rintro ⟨r, -, rfl⟩
    obtain ⟨ρ, hρ | hρ⟩ := exists_σ_preimage_or_neg (F := F) r
    · refine ⟨ρ, ?_⟩
      change P.ψ (σ ρ.val) = P.ψ r
      rw [hρ]
    · refine ⟨ρ, ?_⟩
      change P.ψ (σ ρ.val) = P.ψ r
      rw [hρ, ψ_neg P r]
  · rintro ⟨ρ, rfl⟩
    exact ⟨σ ρ.val, mem_R_of_nonsquare_disc P _, rfl⟩

/-- The encoding `ι`, with its codomain restricted to the image `ψ(F_q)`. -/
def ιToψOverR (ρ : @S (Fintype.card F)) : {Q : F × F // Q ∈ P.ψOverR} :=
  ⟨(ι P ρ).val, ⟨σ ρ.val, mem_R_of_nonsquare_disc P _, rfl⟩⟩

/-- Combining the last two parts of Theorem 8: `ι` is a bijection from `S` onto `ψ(F_q)`. -/
theorem ιToψOverR_bijective [IsPrimeCard F] : Function.Bijective (ιToψOverR P) := by
  constructor
  · intro ρ ρ' h
    apply ι_injective P
    apply Subtype.ext
    simpa [ιToψOverR] using congrArg Subtype.val h
  · intro Q
    have hQ : Q.val ∈ ιOverS P := by
      rw [← ψOverR_eq_ιOverS P]
      exact Q.prop
    obtain ⟨ρ, hρ⟩ := hQ
    exact ⟨ρ, Subtype.ext hρ⟩

end Cslib.Crypto.Systems.Elligator.Elligator2
