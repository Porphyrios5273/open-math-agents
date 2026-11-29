import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace Erdos1052ExtendedSieve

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

private theorem seed_dvd {a d q : ℕ}
    (ha : a % 32 = 16) (hd : Odd d)
    (hseed : q ∣ 2 ^ (16*d) + 1)
    (hda : d ∣ a) : q ∣ 2 ^ a + 1 := by
  obtain ⟨m, hm⟩ := hda
  have hdm : d * m % 32 = 16 := by rwa [hm] at ha
  have hco : d.Coprime 16 := by
    rw [show (16 : ℕ) = 2^4 by decide]
    exact hd.coprime_two_right.pow_right _
  have hm16 : 16 ∣ m := hco.symm.dvd_of_dvd_mul_left (by omega)
  obtain ⟨t, ht⟩ := hm16
  have hot : Odd t := by
    rw [Nat.odd_iff]
    have hmul : d * (16 * t) = 16 * (d * t) := by ring
    rw [ht, hmul] at hdm
    have hdt : (d * t) % 2 = 1 := by omega
    rw [Nat.mul_mod, Nat.odd_iff.mp hd] at hdt
    simpa using hdt
  have hexp : a = (16*d)*t := by rw [hm, ht]; ring
  rw [hexp, pow_mul]
  exact hseed.trans (by simpa using hot.nat_add_dvd_pow_add_pow (2 ^ (16*d)) 1)

private theorem seed_mem {a e d q : ℕ} {T : Finset ℕ}
    (ha : a % 32 = 16) (hd : Odd d)
    (hp : ∀ p ∈ T, p.Prime)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p)
    (hq : q.Prime) (hqbase : ¬ q ∣ 2 * 4196191 * 65537) (hseed : q ∣ 2 ^ (16*d) + 1)
    (hda : d ∣ a) : q ∈ T := by
  exact prime_mem_of_dvd_balance hp balance hq hqbase
    ((((seed_dvd ha hd hseed hda).trans (dvd_mul_right _ _)).trans
      (dvd_mul_right _ _)).trans (dvd_mul_right _ _))

private theorem shift_mem {a e q b : ℕ} {T : Finset ℕ}
    (hp : ∀ p ∈ T, p.Prime)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p)
    (hqt : q ∈ T) (hb : b.Prime) (hbbase : ¬ b ∣ 2 * 4196191 * 65537)
    (hshift : b ∣ q + 1) : b ∈ T := by
  have hbp : b ∣ ∏ p ∈ T, (p + 1) := hshift.trans (Finset.dvd_prod_of_mem _ hqt)
  exact prime_mem_of_dvd_balance hp balance hb hbbase (hbp.trans (dvd_mul_left _ _))

set_option exponentiation.threshold 1800 in
/-- Additional exponent divisors excluded in the singleton 65537 branch. -/
theorem singleton_65537_sieve {a e : ℕ} {T : Finset ℕ}
    (ha : a % 32 = 16) (hp : ∀ p ∈ T, p.Prime)
    (h3 : 3 ∉ T) (h5 : 5 ∉ T) (h7 : 7 ∉ T)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p) :
    ∀ d ∈ ({3, 5, 7, 11, 13, 17, 31, 41, 43, 47, 67, 73, 83, 97, 109} : Finset ℕ), ¬ d ∣ a := by
  intro d h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro hda
  · have seed : 193 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    have t : 97 ∈ T := shift_mem hp balance seed (by norm_num) (by decide) (by decide)
    exact h7 (shift_mem hp balance t (by norm_num) (by decide) (by decide))
  · have seed : 414721 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h7 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 449 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 5304641 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 928513 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    have step1 : 464257 ∈ T := shift_mem hp balance seed (by norm_num) (by decide) (by decide)
    have step2 : 232129 ∈ T := shift_mem hp balance step1 (by norm_num) (by decide) (by decide)
    exact h5 (shift_mem hp balance step2 (by norm_num) (by decide) (by decide))
  · have seed : 5441 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 5953 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    have step1 : 13 ∈ T := shift_mem hp balance seed (by norm_num) (by decide) (by decide)
    exact h7 (shift_mem hp balance step1 (by norm_num) (by decide) (by decide))
  · have seed : 47402561 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 2753 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 4087873 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h7 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 107201 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 4673 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 15937 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    have step1 : 13 ∈ T := shift_mem hp balance seed (by norm_num) (by decide) (by decide)
    exact h7 (shift_mem hp balance step1 (by norm_num) (by decide) (by decide))
  · have seed : 155201 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))
  · have seed : 6977 ∈ T := seed_mem ha (by decide) hp balance
      (by norm_num) (by decide) (by norm_num) hda
    exact h3 (shift_mem hp balance seed (by norm_num) (by decide) (by decide))

theorem singleton_65537_min_exponent {a e : ℕ} {T : Finset ℕ}
    (ha : a % 32 = 16) (h48 : 48 ≤ a) (hp : ∀ p ∈ T, p.Prime)
    (h3 : 3 ∉ T) (h5 : 5 ∉ T) (h7 : 7 ∉ T)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p) : 304 ≤ a := by
  have sieve := singleton_65537_sieve ha hp h3 h5 h7 balance
  have hd3 := sieve 3 (by decide)
  have hd5 := sieve 5 (by decide)
  have hd7 := sieve 7 (by decide)
  have hd11 := sieve 11 (by decide)
  have hd13 := sieve 13 (by decide)
  have hd17 := sieve 17 (by decide)
  by_contra! small
  let t := a / 32
  have ht : a = 32 * t + 16 := by dsimp [t]; omega
  have lo : 1 ≤ t := by omega
  have hi : t ≤ 8 := by omega
  interval_cases t <;> omega


-- The residue lemma is used in the project's previously merged Erdős 1052 reductions.
private theorem prime_divisor_mod_three : ∀ N : ℕ, N % 3 = 2 →
    ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hq := Nat.minFac_prime (by omega : N ≠ 1)
    have hd := Nat.minFac_dvd N
    have hn0 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hd
      have hm : (N.minFac * k) % 3 = 2 := hk ▸ hN
      rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod] at hm
      have hkpos : 0 < k := by omega
      have hl : k < N := by
        have hlt : k < N.minFac*k := by nlinarith [hq.two_le]
        omega
      obtain ⟨p, hp, hpk, hr⟩ := ih k hl hm
      refine ⟨p, hp, ?_, hr⟩
      rw [hk]
      exact hpk.mul_left _

private theorem seed_residue_excludes {a e d x : ℕ} {T : Finset ℕ}
    (ha : a % 32 = 16) (hd : Odd d) (hda : d ∣ a)
    (hp : ∀ p ∈ T, p.Prime) (h3 : 3 ∉ T)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p)
    (hseed : x ∣ 2 ^ (16*d) + 1) (hx : x % 3 = 2)
    (hcop : x.Coprime (2 * 4196191 * 65537)) : False := by
  obtain ⟨q, hq, hqx, hq3⟩ := prime_divisor_mod_three x hx
  have hqb : ¬ q ∣ 2 * 4196191 * 65537 := by
    intro h
    have hd1 : q ∣ 1 := by simpa [hcop] using Nat.dvd_gcd hqx h
    exact hq.not_dvd_one hd1
  have hqt := seed_mem ha hd hp balance hq hqb (hqx.trans hseed) hda
  exact h3 (shift_mem hp balance hqt (by decide) (by decide) (by omega))

-- Lucas certificates follow the checker pattern used in the merged R2 reduction.
private theorem certify_prime {p a : ℕ} (factors : List (ℕ × ℕ))
    (hf : (factors.map (fun f => f.1 ^ f.2)).prod = p-1)
    (hprime : ∀ f ∈ factors, Nat.Prime f.1)
    (hfull : (a : ZMod p) ^ (p-1) = 1)
    (hpart : ∀ f ∈ factors, (a : ZMod p) ^ ((p-1)/f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hqd
  rw [← hf] at hqd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprime f hf')).mp (hq.dvd_of_dvd_pow hqx)
  rw [heq]
  exact hpart f hf'

private theorem prime_1475826227 : Nat.Prime 1475826227 := by
  apply certify_prime (a := 2) [(2, 1), (7, 1), (47, 1), (149, 1), (15053, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_26501 : Nat.Prime 26501 := by
  apply certify_prime (a := 2) [(2, 2), (5, 3), (53, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_3134061263 : Nat.Prime 3134061263 := by
  apply certify_prime (a := 5) [(2, 1), (29, 1), (2039, 1), (26501, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_26501
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_12617730644839 : Nat.Prime 12617730644839 := by
  apply certify_prime (a := 3) [(2, 1), (3, 1), (11, 1), (61, 1), (3134061263, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3134061263
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_12254213824961188411 : Nat.Prime 12254213824961188411 := by
  apply certify_prime (a := 3) [(2, 1), (3, 4), (5, 1), (11, 1), (109, 1), (12617730644839, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12617730644839
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_33803203708913089579238660220728641 : Nat.Prime 33803203708913089579238660220728641 := by
  apply certify_prime (a := 41) [(2, 6), (3, 2), (5, 1), (11, 1), (59, 1), (1475826227, 1), (12254213824961188411, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1475826227
    · exact prime_12254213824961188411
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

set_option exponentiation.threshold 1300 in
private theorem new_divisors_excluded {a e : ℕ} {T : Finset ℕ}
    (ha : a % 32 = 16) (hp : ∀ p ∈ T, p.Prime)
    (h3 : 3 ∉ T) (h7 : 7 ∉ T)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p) :
    ∀ d ∈ ({19, 23, 29, 37, 53, 59, 61, 71} : Finset ℕ), ¬ d ∣ a := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro hda
  · exact seed_residue_excludes (x := 7798338113) ha (by decide) hda hp h3 balance
      (by norm_num) (by decide) (by decide)
  · exact seed_residue_excludes (x := 76392570609857) ha (by decide) hda hp h3 balance
      (by norm_num) (by decide) (by decide)
  · exact seed_residue_excludes (x := 748264961) ha (by decide) hda hp h3 balance
      (by norm_num) (by decide) (by decide)
  · exact seed_residue_excludes (x := 31474859175390153735107856059776876864094488913562623409377402922304455233) ha (by decide) hda hp h3 balance
      (by norm_num) (by decide) (by decide)
  · exact seed_residue_excludes (x := 3408818505565834978224383921527937) ha (by decide) hda hp h3 balance
      (by norm_num) (by decide) (by decide)
  · have hq : 33803203708913089579238660220728641 ∈ T := seed_mem ha (by decide) hp balance
      prime_33803203708913089579238660220728641 (by decide) (by norm_num) hda
    have h13 : 13 ∈ T := shift_mem hp balance hq (by decide) (by decide) (by decide)
    exact h7 (shift_mem hp balance h13 (by decide) (by decide) (by decide))
  · exact seed_residue_excludes (x := 21251836487537653646842236161) ha (by decide) hda hp h3 balance
      (by norm_num) (by decide) (by decide)
  · exact seed_residue_excludes (x := 1131310334243254039205306375735433068430199247442881) ha (by decide) hda hp h3 balance
      (by norm_num) (by decide) (by decide)

theorem singleton_65537_min_exponent_extended {a e : ℕ} {T : Finset ℕ}
    (ha : a % 32 = 16) (h48 : 48 ≤ a) (hp : ∀ p ∈ T, p.Prime)
    (h3 : 3 ∉ T) (h5 : 5 ∉ T) (h7 : 7 ∉ T)
    (balance : (2 ^ a + 1) * 4194304 * (65537 ^ e + 1) * ∏ p ∈ T, (p + 1) =
      2 ^ a * 4196191 * 65537 ^ e * ∏ p ∈ T, p) : 1264 ≤ a := by
  by_contra! h
  let m := a / 16
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hb : m < 79 := by dsimp [m]; omega
  have hodd : Odd m := by rw [Nat.odd_iff]; dsimp [m]; omega
  have hma : m ∣ a := ⟨16, by dsimp [m]; omega⟩
  have hpmin : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin : m.minFac < 79 := (Nat.minFac_le (by omega)).trans_lt hb
  have hn2 : m.minFac ≠ 2 := fun he =>
    hodd.not_two_dvd_nat (he ▸ Nat.minFac_dvd m)
  have table : ∀ p : Fin 79, p.val.Prime → p.val ≠ 2 →
      p.val ∈ ({3,5,7,11,13,17,31,41,43,47,67,73} : Finset ℕ) ∨
      p.val ∈ ({19,23,29,37,53,59,61,71} : Finset ℕ) := by decide
  have hdvd := (Nat.minFac_dvd m).trans hma
  rcases table ⟨m.minFac, hmin⟩ hpmin hn2 with hold | hnew
  · apply singleton_65537_sieve ha hp h3 h5 h7 balance m.minFac _ hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hold ⊢
    tauto
  · exact new_divisors_excluded ha hp h3 h7 balance m.minFac hnew hdvd

end Erdos1052ExtendedSieve

#print axioms Erdos1052ExtendedSieve.singleton_65537_min_exponent_extended
