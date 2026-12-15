/-
Copyright (c) 2026 Chris Anto Fröschl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Anto Fröschl
-/
module

public import Cslib.Crypto.Systems.Elligator.Context
public import Cslib.Crypto.Systems.Elligator.FiniteFieldBasic

/-!
# Encoding field elements as strings

Both Elligator 1 ([Bernstein2013a], Theorem 4) and Elligator 2 ([Bernstein2013a], Theorem 8)
encode a curve point by a bit string: a string of `b = floor (log 2 q)` bits is read as the
integer `sigma(tau) = sum tau_i 2 ^ i` and the admissible strings are those whose value lies in
the lower half `{0, 1, ..., (q - 1) / 2}` of the field.

Nothing in this construction depends on the particular decoding map, so this file collects the
common material, previously developed inside the Elligator 1 namespace, for `q` an arbitrary
odd prime. Theorem 8 is then proved exactly as Theorem 4, as the paper says: "The rest of the
proof is identical to the proof of Theorem 4 with phi replaced by psi".

## Main results

* `b`, `bitsToNat`, `sigma` (written `σ`), `S`: the string length, the binary value of a bit
  string, the resulting map to the field, and the admissible strings.
* `σ_injective`: for prime `q` the map `σ` is injective.
* `exists_σ_preimage_or_neg`: every field element is `± σ(τ)` for some admissible `τ`.
* `S_card_eq_q_add_one_div_two`: for odd `q` the admissible set has `(q + 1) / 2` elements.

## References

See [Bernstein2013a], Sections 3.4 and 5.4.
-/

@[expose] public section

namespace Cslib.Crypto.Systems.Elligator.StringEncoding

open Cslib.Crypto.Systems.Elligator.FiniteFieldBasic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {q : ℕ}

section b

/-- `b q` is `⌊log₂ q⌋`, the number of bits needed.

Original:, Section "3.4 Encoding as strings": Theorem 4
-/
def b (q : ℕ) : ℕ := Nat.log 2 q

lemma two_pow_b_le_q (hq : q ≠ 0) : 2 ^ (@b q) ≤ q := Nat.pow_log_le_self 2 hq

lemma q_lt_two_pow_b_succ : q < 2 ^ ((@b q) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _

lemma two_pow_b_gt_q_div_two : 2 ^ (@b q) > q / 2 := by
  have h_lt : q < 2 ^ ((@b q) + 1) := q_lt_two_pow_b_succ
  have h_double : 2 ^ ((@b q) + 1) = 2 * 2 ^ (@b q) := pow_succ' 2 _
  omega

lemma half_q_lt_two_pow_b : (q - 1) / 2 < 2 ^ (@b q) := by
  rw [Nat.div_lt_iff_lt_mul (by norm_num), mul_comm]
  rw [← pow_succ']
  apply lt_of_le_of_lt (Nat.sub_le _ _)
  exact Nat.lt_pow_succ_log_self (by norm_num) q

end b

section σ

/-- Convert a bit vector (τ₀, τ₁, ..., τ_{b-1}) to a natural number via binary
expansion: bitsToNat(τ) = Σᵢ τᵢ · 2 ^ i.
-/
def bitsToNat {n : ℕ} (τ : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if τ i then 2 ^ (i : ℕ) else 0

/-- `σ` interprets a bit vector `(τ₀, τ₁, ..., τ_{b−1})` as the field element
`∑ᵢ τᵢ · 2ⁱ ∈ Fq`. This is the standard binary-to-integer conversion followed by casting into `F`.

Original:, Section "3.4 Encoding as strings": Theorem 4
-/
def σ {q : ℕ} (τ : Fin (@b q) → Bool) : F := (bitsToNat τ : F)

/-- S = σ⁻¹({0, 1, 2, ..., (q-1)/2}), the set of bit vectors whose binary value
falls in the lower half {0, 1, ..., (q-1)/2} of F_q.

Original:, Section "3.4 Encoding as strings": Theorem 4
-/
def S {q : ℕ} : Finset (Fin (@b q) → Bool) :=
  Finset.univ.filter (fun τ => (bitsToNat τ) ≤ (q - 1) / 2)

lemma bitsToNat_le_full_range {n : ℕ} (τ : Fin n → Bool)
    : bitsToNat τ ≤ ∑ i ∈ Finset.range n, 2 ^ i := by
  rw [Finset.sum_range]
  exact Finset.sum_le_sum fun i _ => by aesop

/-- Every bit-vector of length `n` has binary value less than `2 ^ n`. -/
lemma bitsToNat_lt_two_pow_n {n : ℕ} (τ : Fin n → Bool) : bitsToNat τ < 2 ^ n := by
  have h := bitsToNat_le_full_range τ
  have h' : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := Nat.geomSum_lt (by trivial) (by grind)
  apply lt_of_le_of_lt h h'

lemma bitsToNat_le_q_sub_one_div_two (τ : (@S q)) : bitsToNat τ.val ≤ (q - 1) / 2 :=
  (Finset.mem_filter.mp τ.prop).2

/-- Splitting off the least significant bit gives the standard binary recurrence. -/
lemma bitsToNat_succ {n : ℕ} (τ : Fin (n + 1) → Bool) :
    bitsToNat τ = 2 * bitsToNat (fun i => τ i.succ) + if τ 0 then 1 else 0 := by
  unfold bitsToNat
  -- Peel off the i = 0 term; the rest of the sum reindexes over `Fin n` via `.succ`.
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  -- `2 ^ (i.succ) = 2 * 2 ^ i`, so the two sums match up term by term after simplifying powers.
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  have hsum :
        ∑ i : Fin n, (if τ i.succ then 2 * 2 ^ (i : ℕ) else 0)
      = ∑ i : Fin n, 2 * if τ i.succ then 2 ^ (i : ℕ) else 0 :=
    Finset.sum_congr rfl fun i _ => by split <;> ring
  rw [hsum]
  ring

/-- Prefixing a zero bit doubles the value of the remaining bits. -/
@[simp]
lemma bitsToNat_cons_false {n : ℕ} (τ : Fin n → Bool) :
    bitsToNat (Fin.cons false τ) = 2 * bitsToNat τ := by
  simp [bitsToNat_succ]

/-- Prefixing a one bit doubles the value of the remaining bits and adds one. -/
@[simp]
lemma bitsToNat_cons_true {n : ℕ} (τ : Fin n → Bool) :
    bitsToNat (Fin.cons true τ) = 2 * bitsToNat τ + 1 := by
  simp [bitsToNat_succ]

/-- `bitsToNat` is injective: distinct bit-vectors give distinct natural numbers. -/
lemma bitsToNat_injective {n : ℕ} : Function.Injective (bitsToNat : (Fin n → Bool) → ℕ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro τ τ' h
    have h_tail : bitsToNat (fun i => τ i.succ) = bitsToNat (fun i => τ' i.succ) := by
      rw [bitsToNat_succ τ, bitsToNat_succ τ'] at h
      grind +ring
    have h_tail_fun := ih h_tail
    funext i
    refine Fin.induction ?_ (fun j => ?_) i
    · rw [bitsToNat_succ τ, bitsToNat_succ τ'] at h
      grind +ring
    · intro h
      exact congr_fun h_tail_fun j

/-- Every natural number less than `2 ^ n` is the binary value of some bit-vector.

This statement doesn't use Function.surjective since it is not viable to get hm into the ∀ m value.
-/
lemma bitsToNat_surj (n : ℕ) (m : ℕ) (hm : m < 2 ^ n) :
    ∃ τ : Fin n → Bool, bitsToNat τ = m := by
  induction n generalizing m with
  | zero =>
    -- `Fin 0 → Bool` has exactly one element, and `m < 2 ^ 0 = 1` forces `m = 0`.
    have hm0 : m = 0 := by simp at hm; omega
    exact ⟨Fin.elim0, by simp [bitsToNat, hm0]⟩
  | succ n ih =>
    -- Recurse on `m / 2` (needs only `n` bits since `m < 2 ^ (n+1)`), then prepend the
    -- low bit `m % 2` - the standard "peel off the last binary digit" step.
    obtain ⟨τ, hτ⟩ := ih (m / 2) (by rw [pow_succ'] at hm; omega)
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · exact ⟨Fin.cons false τ, by simp [hτ]; omega⟩
    · exact ⟨Fin.cons true τ, by simp [hτ]; omega⟩

omit [DecidableEq F] in
/-- For prime `q` the characteristic of `F` is `q` itself. -/
lemma ringChar_eq_card [IsPrimeCard F] : ringChar F = Fintype.card F := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hdvd : ringChar F ∣ Fintype.card F := by
    rw [hcard]
    exact dvd_pow_self _ n.pos.ne'
  rcases (Nat.dvd_prime (Nat.prime_iff.mpr card_prime)).mp hdvd with h | h
  · exact absurd h hp.ne_one
  · exact h

omit [DecidableEq F] in
/-- For prime `q` every element of `F` is the cast of a natural number below `q`. -/
lemma exists_natCast_eq [IsPrimeCard F] (t : F) : ∃ n < Fintype.card F, (n : F) = t := by
  have : CharP F (Fintype.card F) := ringChar_eq_card (F := F) ▸ ringChar.charP F
  have hinj : Function.Injective (fun n : Fin (Fintype.card F) => (n : F)) :=
    fun a b h => Fin.ext (CharP.natCast_injOn_Iio F _ a.isLt b.isLt h)
  obtain ⟨n, hn⟩ :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩).surjective t
  exact ⟨n, n.isLt, hn⟩

omit [DecidableEq F] in
/-- If the natural casts exhaust `F`, then `q` is prime, not merely a prime power.

This is why the string encoding of [Bernstein2013a], Section 3.4, is formalized for prime `q`
only: it represents field elements by the naturals `0, 1, ..., q - 1`. -/
lemma prime_card_of_natCast_surjective (hsurj : Function.Surjective (Nat.cast : ℕ → F)) :
    (Fintype.card F).Prime := by
  have h_char_prime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  -- the cast `Fin (ringChar F) → F` is surjective
  have h_surj : Function.Surjective (fun k : Fin (ringChar F) => ((k : ℕ) : F)) := by
    intro t
    obtain ⟨n, hn⟩ := hsurj t
    refine ⟨⟨n % ringChar F, Nat.mod_lt _ h_char_prime.pos⟩, ?_⟩
    simpa [CharP.cast_eq_mod F (ringChar F) n] using hn
  -- and injective, by the defining property of `ringChar`
  have h_inj : Function.Injective (fun k : Fin (ringChar F) => ((k : ℕ) : F)) :=
    fun a b hab => Fin.ext (CharP.natCast_injOn_Iio F (ringChar F) a.isLt b.isLt hab)
  have h_le : Fintype.card F ≤ ringChar F := by simpa using Fintype.card_le_of_surjective _ h_surj
  have h_ge : ringChar F ≤ Fintype.card F := by simpa using Fintype.card_le_of_injective _ h_inj
  rwa [show Fintype.card F = ringChar F by omega]

omit [DecidableEq F] in
lemma natCast_injective_of_prime_card [IsPrimeCard F]
    (a b : ℕ) (ha : a < Fintype.card F) (hb : b < Fintype.card F) (h : (a : F) = (b : F)) :
    a = b := by
  have hchar := ringChar_eq_card (F := F)
  have hmod : a % ringChar F = b % ringChar F := (CharP.cast_eq_iff_mod_eq F (ringChar F)).mp h
  rw [hchar, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

omit [DecidableEq F] in
lemma lower_half_neg_eq [IsPrimeCard F] {a b : ℕ}
    (ha : a ≤ (Fintype.card F - 1) / 2) (hb : b ≤ (Fintype.card F - 1) / 2)
    (heq : (a : F) = -(b : F)) :
    a = b := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a + b = k * Fintype.card F := by
    have h_div : Fintype.card F ∣ (a + b : ℕ) := by
      rw [← ringChar_eq_card (F := F), ← CharP.cast_eq_zero_iff F]
      simp_all
    exact exists_eq_mul_left_of_dvd h_div
  rcases k <;> grind

omit [DecidableEq F] in
lemma σ_injective [IsPrimeCard F] :
    Function.Injective (@σ F _ (Fintype.card F)) := by
  intro a b h_eq
  apply bitsToNat_injective
  have h1 : bitsToNat a < Fintype.card F :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow_n a) (two_pow_b_le_q Fintype.card_ne_zero)
  have h2 : bitsToNat b < Fintype.card F :=
    lt_of_lt_of_le (bitsToNat_lt_two_pow_n b) (two_pow_b_le_q Fintype.card_ne_zero)
  exact natCast_injective_of_prime_card _ _ h1 h2 h_eq

lemma exists_S_elem_of_le (n : ℕ) (hle : n ≤ (q - 1) / 2) :
    ∃ (τ : (@S q)), bitsToNat τ.val = n := by
  have hn_pow : n < 2 ^ (@b q) := by
    have h_log : q ≤ 2 ^ Nat.log 2 q * 2 := by
      rw [← pow_succ]
      exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) _)
    have h_pos : 0 < 2 ^ Nat.log 2 q := Nat.two_pow_pos _
    unfold b
    omega
  obtain ⟨τ, hτ⟩ := bitsToNat_surj (@b q) n hn_pow
  exact ⟨⟨τ, by simp [S, hle, hτ]⟩, hτ⟩

omit [DecidableEq F] in
/-- Every field element has a representative in `S` up to sign.
For an odd prime `q` and any `t : F`, there is a string `τ ∈ S` such that
`σ τ = t` or `σ τ = -t`. This is the lower-half representative argument used to prove that the
string encoding covers all of `ϕ(F)` in Theorem 4. -/
lemma exists_σ_preimage_or_neg [IsPrimeCard F] [IsOddCard F] (t : F) :
    ∃ (τ : (@S (Fintype.card F))),
      (@σ F _ (Fintype.card F) τ.val) = t ∨ (@σ F _ (Fintype.card F) τ.val) = -t := by
  have hcard := card_odd (F := F)
  obtain ⟨n, hn, rfl⟩ := exists_natCast_eq t
  by_cases h : n ≤ (Fintype.card F - 1) / 2
  · obtain ⟨τ, hτ⟩ := exists_S_elem_of_le (q := Fintype.card F) n h
    unfold σ
    aesop
  · obtain ⟨τ, hτ⟩ :=
      exists_S_elem_of_le (q := Fintype.card F) (Fintype.card F - n) (by omega)
    use τ
    simp_all +decide only [not_le, σ, Nat.cast_sub hn.le]
    aesop

/-- Binary evaluation maps the admissible strings `S` onto exactly the natural-number interval
from `0` through `(q - 1) / 2`, as required by the definition of `S` in Theorem 4. -/
lemma bitsToNat_image_S : Finset.image bitsToNat (@S q) = Finset.Icc 0 ((q - 1) / 2) := by
  unfold S bitsToNat
  ext m
  constructor
  · grind
  · intro h
    have h' : m < 2 ^ (@b q) := by grind [half_q_lt_two_pow_b]
    obtain ⟨τ, hτ⟩ := bitsToNat_surj (@b q ) m h'
    rw [Finset.mem_image]
    use τ
    aesop

lemma S_card_eq_Icc_card : (@S q).card = (Finset.Icc 0 ((q - 1) / 2)).card := by
  rw [← bitsToNat_image_S]
  rw [Finset.card_image_of_injective _ bitsToNat_injective]

/-- The lower-half string set `S` has `(q + 1) / 2` elements when `q ≡ 3 (mod 4)`.
This is the cardinality computation used in Theorem 4 of the paper. -/
lemma S_card_eq_q_add_one_div_two (hq_odd : q % 2 = 1) : (@S q).card = (q + 1) / 2 := by
    rw [S_card_eq_Icc_card, Nat.card_Icc]
    grind

end σ
omit [DecidableEq F] in
/-- Lower-half representatives resolve the sign ambiguity of the decoding maps.

If two strings in `S` represent equal or opposite field elements, then they in fact represent the
same field element: two distinct integers in `[0, (q - 1) / 2]` cannot be negatives modulo `q`. -/
lemma σ_eq_of_eq_or_eq_neg [IsPrimeCard F] (τ τ' : @S (Fintype.card F))
    (h : (@σ F _ (Fintype.card F) τ.val) = (@σ F _ (Fintype.card F) τ'.val) ∨
      (@σ F _ (Fintype.card F) τ.val) = -(@σ F _ (Fintype.card F) τ'.val)) :
    (@σ F _ (Fintype.card F) τ.val) = (@σ F _ (Fintype.card F) τ'.val) := by
  rcases h with h | h
  · exact h
  · unfold σ at h
    unfold σ
    rw [lower_half_neg_eq (bitsToNat_le_q_sub_one_div_two τ)
      (bitsToNat_le_q_sub_one_div_two τ') h]

end Cslib.Crypto.Systems.Elligator.StringEncoding
