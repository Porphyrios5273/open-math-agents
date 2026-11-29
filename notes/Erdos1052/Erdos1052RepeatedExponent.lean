import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace Erdos1052RepeatedExponent

open Finset

private theorem prime_mem_of_dvd_balance {a e q : ℕ} {T : Finset ℕ}
    (hp : ∀ p ∈ T, p.Prime)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p)
    (hq : q.Prime) (hbase : ¬ q ∣ 2 * 4196191 * 65537)
    (hdiv : q ∣ (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1)) :
    q ∈ T := by
  rw [balance] at hdiv
  have h2 : ¬ q ∣ 2 := fun h => hbase ((h.trans (dvd_mul_right 2 4196191)).trans
    (dvd_mul_right _ 65537))
  have hc : ¬ q ∣ 4196191 := fun h => hbase ((h.trans (dvd_mul_left 4196191 2)).trans
    (dvd_mul_right _ 65537))
  have hz : ¬ q ∣ 65537 := fun h => hbase (h.trans (dvd_mul_left 65537 _))
  simp only [hq.prime.dvd_finsetProd_iff, hq.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | ⟨p, hpt, hd⟩
  · exact (h2 (hq.dvd_of_dvd_pow h)).elim
  · exact (hc h).elim
  · exact (hz (hq.dvd_of_dvd_pow h)).elim
  · simpa only [(Nat.prime_dvd_prime_iff_eq hq (hp p hpt)).mp hd] using hpt

private theorem shift_mem {a e q b : ℕ} {T : Finset ℕ}
    (hp : ∀ p ∈ T, p.Prime)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p)
    (hqt : q ∈ T) (hb : b.Prime) (hbbase : ¬ b ∣ 2 * 4196191 * 65537)
    (hshift : b ∣ q + 1) : b ∈ T := by
  have hbp : b ∣ ∏ p ∈ T, (p + 1) := hshift.trans (Finset.dvd_prod_of_mem _ hqt)
  exact prime_mem_of_dvd_balance hp balance hb hbbase (hbp.trans (dvd_mul_left _ _))


private theorem dvd_shift_seed {q m : ℕ}
    (h : (65537 : ZMod q) ^ m + 1 = 0) : q ∣ 65537 ^ m + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa using h

private theorem seed_dvd {e d q : ℕ}
    (he : e % 512 = 256) (hd : Odd d)
    (hseed : q ∣ 65537 ^ (256*d) + 1)
    (hde : d ∣ e) : q ∣ 65537 ^ e + 1 := by
  obtain ⟨m, hm⟩ := hde
  have hdm : d * m % 512 = 256 := by rwa [hm] at he
  have hco : d.Coprime 256 := by
    rw [show (256 : ℕ) = 2^8 by decide]
    exact hd.coprime_two_right.pow_right _
  have hm256 : 256 ∣ m := hco.symm.dvd_of_dvd_mul_left (by omega)
  obtain ⟨t, ht⟩ := hm256
  have hot : Odd t := by
    rw [Nat.odd_iff]
    have hmul : d * (256 * t) = 256 * (d * t) := by ring
    rw [ht, hmul] at hdm
    have hdt : (d * t) % 2 = 1 := by omega
    rw [Nat.mul_mod, Nat.odd_iff.mp hd] at hdt
    simpa using hdt
  have hexp : e = (256*d)*t := by rw [hm, ht]; ring
  rw [hexp, pow_mul]
  exact hseed.trans (by simpa using hot.nat_add_dvd_pow_add_pow (65537 ^ (256*d)) 1)

private theorem seed_mem {a e d q : ℕ} {T : Finset ℕ}
    (he : e % 512 = 256) (hd : Odd d)
    (hp : ∀ p ∈ T, p.Prime)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p)
    (hq : q.Prime) (hqbase : ¬ q ∣ 2 * 4196191 * 65537)
    (hseed : q ∣ 65537 ^ (256*d) + 1) (hde : d ∣ e) : q ∈ T := by
  exact prime_mem_of_dvd_balance hp balance hq hqbase
    (((seed_dvd he hd hseed hde).mul_left _).mul_right _)

/-- In the singleton 65537 balance with v₂(e) = 8, these odd primes cannot divide e. -/
theorem repeated_exponent_sieve {a e : ℕ} {T : Finset ℕ}
    (he : e % 512 = 256) (hp : ∀ p ∈ T, p.Prime)
    (h3 : 3 ∉ T) (h5 : 5 ∉ T)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p) :
    ∀ d ∈ ({3, 5, 7, 17, 23, 29, 37, 47, 53, 59, 71, 79, 83, 89, 97, 101} : Finset ℕ), ¬ d ∣ e := by
  intro d h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro hd
  · have seed : 12289 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h5 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 7681 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    have step1 : 23 ∈ T := shift_mem hp balance seed (by norm_num) (by decide) (by decide)
    exact h3 (shift_mem hp balance step1 (by norm_num) (by decide) (by decide))
  · have seed : 3092993 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 253390849 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h5 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 11777 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 55858177 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    have step1 : 27929089 ∈ T := shift_mem hp balance seed (by norm_num) (by decide) (by decide)
    exact h5 (shift_mem hp balance step1 (by norm_num) (by decide) (by decide))
  · have seed : 11745281 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 30994433 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 81409 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h5 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 1661441 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 36353 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 80897 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 127403009 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 45569 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 1589249 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 51713 ∈ T := seed_mem he (by decide) hp balance (by norm_num) (by decide)
      (dvd_shift_seed (by norm_num only [Nat.reduceMul]; reduce_mod_char)) hd
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))

end Erdos1052RepeatedExponent

#print axioms Erdos1052RepeatedExponent.repeated_exponent_sieve
