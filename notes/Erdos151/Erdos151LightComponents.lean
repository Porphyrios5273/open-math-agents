import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation

/-!
# Light components and signed constraints in Erdős 151

Target: https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R1.H2.R1.H2
Parent reduction: https://github.com/lefttosolve2/open-math-agents/pull/18550

Instantiate `E t` with `t.sym2 ∩ G.edgeFinset` and `L` with the edges of
triangle multiplicity at most two. The triangle and edge types are abstract.
`Shape`, `Labels` and `Prescribes` are the counting, opposite-label and
heavy-color clauses of the parent's `tree`. The cut-spanning clause and
the two-leaf clause are unnecessary for the results in this file.
-/

namespace Erdos151LightComponents

open Finset

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

def LightAdjacent (E : ι → Finset α) (L : Finset α) (t u : ι) : Prop :=
  t ≠ u ∧ ∃ e ∈ L, e ∈ E t ∧ e ∈ E u

def Reach (E : ι → Finset α) (T : Finset ι) (L : Finset α) : ι → ι → Prop :=
  Relation.ReflTransGen fun t u => t ∈ T ∧ u ∈ T ∧ LightAdjacent E L t u

def Shape (E : ι → Finset α) (L : Finset α) (W : Finset ι) : Prop :=
  (W.biUnion E ∩ L).card + 1 = W.card ∧
  (∀ B ⊂ W, B.card ≤ (B.biUnion E ∩ L).card)

def Labels (E : ι → Finset α) (L : Finset α) (W : Finset ι) (b : ι → Bool) : Prop :=
  ∀ e ∈ W.biUnion E ∩ L, ∃ t ∈ W, ∃ u ∈ W, e ∈ E t ∧ e ∈ E u ∧ b t ≠ b u

def Prescribes (E : ι → Finset α) (L : Finset α) (W : Finset ι)
    (b : ι → Bool) (p : α → Bool) : Prop :=
  ∀ t ∈ W, ∀ e ∈ E t, e ∉ L → p e = b t

variable {E : ι → Finset α} {L : Finset α} {T W B : Finset ι}

private theorem incidence_pair {e : α} {t u : ι}
    (hle : (T.filter fun i => e ∈ E i).card ≤ 2)
    (ht : t ∈ T) (hu : u ∈ T) (het : e ∈ E t) (heu : e ∈ E u) (hne : t ≠ u) :
    T.filter (fun i => e ∈ E i) = {t, u} := by
  have hs : ({t, u} : Finset ι) ⊆ T.filter (fun i => e ∈ E i) := by
    simp [insert_subset, ht, hu, het, heu]
  exact (eq_of_subset_of_card_le hs (by simpa [hne] using hle)).symm

/-- Whenever a light edge meets a certified tree, its entire incidence pair in
the ambient triangle family lies in the tree, with opposite labels. -/
theorem labels_close {b : ι → Bool} (hWT : W ⊆ T)
    (hdegree : ∀ e ∈ L, (T.filter fun t => e ∈ E t).card ≤ 2) (hb : Labels E L W b)
    {t u : ι} (ht : t ∈ W) (hu : u ∈ T) (h : LightAdjacent E L t u) :
    u ∈ W ∧ b t ≠ b u := by
  obtain ⟨htu, e, heL, het, heu⟩ := h
  obtain ⟨a, ha, c, hc, hea, hec, hne⟩ := hb e
    (mem_inter.mpr ⟨mem_biUnion.mpr ⟨t, ht, het⟩, heL⟩)
  have pair₁ := incidence_pair (hdegree e heL) (hWT ha) (hWT hc) hea hec
    (fun hac => hne (congrArg b hac))
  have pair₂ := incidence_pair (hdegree e heL) (hWT ht) hu het heu htu
  have hpair : ({t, u} : Finset ι) = {a, c} := pair₂.symm.trans pair₁
  have hta : t = a ∨ t = c := by
    have ht' : t ∈ ({a, c} : Finset ι) := hpair ▸ (show t ∈ ({t, u} : Finset ι) by simp)
    simpa using ht'
  have hua : u = a ∨ u = c := by
    have hu' : u ∈ ({a, c} : Finset ι) := hpair ▸ (show u ∈ ({t, u} : Finset ι) by simp)
    simpa using hu'
  rcases hta with rfl | rfl <;> rcases hua with rfl | rfl
  · exact (htu rfl).elim
  · exact ⟨hc, hne⟩
  · exact ⟨ha, hne.symm⟩
  · exact (htu rfl).elim

/-- A certified set has no nonempty proper subset closed under its light edges. -/
theorem eq_if_closed (hshape : Shape E L W) (hBW : B ⊆ W) (hB : B.Nonempty)
    (hclosed : ∀ t ∈ B, ∀ u ∈ W, LightAdjacent E L t u → u ∈ B) : B = W := by
  classical
  by_contra hne
  let C := W \ B
  have hC : C ⊆ W := sdiff_subset
  have hpart : B ∪ C = W := union_sdiff_of_subset hBW
  have hdis : Disjoint B C := disjoint_sdiff
  have hCne : C ≠ W := by
    obtain ⟨t, ht⟩ := hB
    intro h
    exact (mem_sdiff.mp (h.symm ▸ hBW ht)).2 ht
  have hld : Disjoint (B.biUnion E ∩ L) (C.biUnion E ∩ L) := by
    apply disjoint_left.mpr
    intro e heB heC
    obtain ⟨⟨t, ht, het⟩, heL⟩ := (mem_inter.mp heB).imp mem_biUnion.mp id
    obtain ⟨u, hu, heu⟩ := mem_biUnion.mp (mem_inter.mp heC).1
    have htu : t ≠ u := fun h => disjoint_left.mp hdis ht (h.symm ▸ hu)
    exact disjoint_left.mp hdis (hclosed t ht u (hC hu) ⟨htu, e, heL, het, heu⟩) hu
  have hsum : (W.biUnion E ∩ L).card = (B.biUnion E ∩ L).card + (C.biUnion E ∩ L).card := by
    rw [← card_union_of_disjoint hld, ← union_inter_distrib_right, ← union_biUnion, hpart]
  have hw : W.card = B.card + C.card := by rw [← card_union_of_disjoint hdis, hpart]
  have hb := hshape.2 B (Finset.ssubset_iff_subset_ne.mpr ⟨hBW, hne⟩)
  have hc := hshape.2 C (Finset.ssubset_iff_subset_ne.mpr ⟨hC, hCne⟩)
  have hcount := hshape.1
  omega

/-- A blocking tree containing a root is exactly the root's light component. -/
theorem mem_iff_reach (hWT : W ⊆ T)
    (hdegree : ∀ e ∈ L, (T.filter fun t => e ∈ E t).card ≤ 2)
    (hshape : Shape E L W) {b : ι → Bool} (hb : Labels E L W b)
    {r u : ι} (hr : r ∈ W) : u ∈ W ↔ Reach E T L r u := by
  classical
  constructor
  · intro hu
    let B := W.filter (Reach E T L r)
    have hB : B = W := eq_if_closed hshape (filter_subset _ _) ⟨r, mem_filter.mpr ⟨hr, .refl⟩⟩
      (fun t ht v hv h => mem_filter.mpr ⟨hv, (mem_filter.mp ht).2.tail
        ⟨hWT (mem_filter.mp ht).1, hWT hv, h⟩⟩)
    exact (mem_filter.mp (hB.symm ▸ hu)).2
  · intro hu
    induction hu with
    | refl => exact hr
    | tail _ h ih => exact (labels_close hWT hdegree hb ih h.2.1 h.2.2).1

/-- Distinct certified families are disjoint, independently of precoloring. -/
theorem disjoint_or_eq {V : Finset ι}
    (hWT : W ⊆ T) (hVT : V ⊆ T)
    (hdegree : ∀ e ∈ L, (T.filter fun t => e ∈ E t).card ≤ 2)
    (hW : Shape E L W) (hV : Shape E L V)
    {b c : ι → Bool} (hb : Labels E L W b) (hc : Labels E L V c) :
    Disjoint W V ∨ W = V := by
  classical
  by_cases hd : Disjoint W V
  · exact Or.inl hd
  · have h : (W ∩ V).Nonempty := by simpa [disjoint_iff_inter_eq_empty, nonempty_iff_ne_empty] using hd
    obtain ⟨r, hr⟩ := h
    exact Or.inr (ext fun u => (mem_iff_reach hWT hdegree hW hb (mem_inter.mp hr).1).trans
      (mem_iff_reach hVT hdegree hV hc (mem_inter.mp hr).2).symm)

private theorem flip_eq_of_ne {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    (a != c) = (b != d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem eq_flip_of_xor_eq {a b d : Bool} (h : (a != b) = d) : b = (a != d) := by
  cases a <;> cases b <;> cases d <;> simp_all

private theorem flip_ne {a b : Bool} (hne : a ≠ b) (d : Bool) : (a != d) ≠ (b != d) := by
  cases a <;> cases b <;> cases d <;> simp_all

/-- The alternating labels on a fixed light component have only the global-flip
degree of freedom. -/
theorem labels_unique_up_to_flip (hshape : Shape E L W)
    (hdegree : ∀ e ∈ L, (W.filter fun t => e ∈ E t).card ≤ 2)
    {b c : ι → Bool} (hb : Labels E L W b) (hc : Labels E L W c) :
    ∃ d : Bool, ∀ t ∈ W, c t = (b t != d) := by
  have hcard := hshape.1
  have hpos : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨r, hr⟩ := hpos
  refine ⟨b r != c r, fun t ht => eq_flip_of_xor_eq ?_⟩
  have hreach := (mem_iff_reach (Subset.rfl : W ⊆ W) hdegree hshape hb hr).mp ht
  clear ht
  induction hreach with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨hu, hv, hadj⟩ := h
    have hb' := (labels_close (Subset.rfl : W ⊆ W) hdegree hb hu hv hadj).2
    have hc' := (labels_close (Subset.rfl : W ⊆ W) hdegree hc hu hv hadj).2
    exact (flip_eq_of_ne hb' hc').symm.trans ih

/-- The exact forbidden condition on the boundary of a certified component.
Choose a single witnessing precoloring `q` for that component. A candidate `p`
is blocked on it exactly when `p XOR q` is constant on its heavy boundary. -/
theorem blocks_iff_not_mixed (hshape : Shape E L W)
    (hdegree : ∀ e ∈ L, (W.filter fun t => e ∈ E t).card ≤ 2)
    {b : ι → Bool} (hb : Labels E L W b) {p q : α → Bool} (hq : Prescribes E L W b q) :
    (∃ c, Labels E L W c ∧ Prescribes E L W c p) ↔
      ¬ ∃ e ∈ W.biUnion E \ L, ∃ f ∈ W.biUnion E \ L, (p e != q e) ≠ (p f != q f) := by
  constructor
  · rintro ⟨c, hc, hp⟩ ⟨e, he, f, hf, hdiff⟩
    obtain ⟨d, hd⟩ := labels_unique_up_to_flip hshape hdegree hb hc
    have hx (a : α) (ha : a ∈ W.biUnion E \ L) : (p a != q a) = d := by
      obtain ⟨t, ht, haE⟩ := mem_biUnion.mp (mem_sdiff.mp ha).1
      have haL := (mem_sdiff.mp ha).2
      rw [hp t ht a haE haL, hq t ht a haE haL, hd t ht]
      generalize b t = x
      cases x <;> cases d <;> rfl
    exact hdiff ((hx e he).trans (hx f hf).symm)
  · intro hn
    let D := W.biUnion E \ L
    have uniform : ∃ d, ∀ e ∈ D, (q e != p e) = d := by
      by_cases hD : D.Nonempty
      · obtain ⟨f, hf⟩ := hD
        refine ⟨q f != p f, fun e he => ?_⟩
        have heq : (p e != q e) = (p f != q f) := by
          by_contra h
          exact hn ⟨e, he, f, hf, h⟩
        have comm (x y : Bool) : (x != y) = (y != x) := by cases x <;> cases y <;> rfl
        rw [comm (q e), comm (q f), heq]
      · exact ⟨false, fun e he => (hD ⟨e, he⟩).elim⟩
    obtain ⟨d, hd⟩ := uniform
    refine ⟨fun t => b t != d, ?_, ?_⟩
    · intro e he
      obtain ⟨t, ht, u, hu, het, heu, hne⟩ := hb e he
      exact ⟨t, ht, u, hu, het, heu, flip_ne hne d⟩
    · intro t ht e he heL
      have h := eq_flip_of_xor_eq (hd e (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨t, ht, he⟩, heL⟩))
      exact h.trans (congrArg (· != d) (hq t ht e he heL))

/-! A strict Hall condition for the resulting signed constraints. The proof
contracts a tight subfamily, or a selected pair if there is no tight subfamily.
This is the signed coloring application of Postnikov's dragon marriage theorem.
Reference: https://math.mit.edu/~apost/papers/permutohedron_full.pdf, Theorem 5.1. -/

private theorem xor_assoc (a b c : Bool) : ((a != b) != c) = (a != (b != c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

private theorem proper_sdiff {I A : Finset ι} (hA : A ⊆ I) (h : A.Nonempty) : I \ A ⊂ I := by
  obtain ⟨a, ha⟩ := h
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he => ?_⟩
  exact (mem_sdiff.mp (he.symm ▸ hA ha)).2 ha

def MixedOn (D : Finset α) (q p : α → Bool) : Prop :=
  ∃ x ∈ D, ∃ y ∈ D, (p x != q x) ≠ (p y != q y)

private def collapse (U : Finset α) (u x : α) : α := if x ∈ U then u else x

private theorem image_collapse (U V : Finset α) (u : α) (hu : u ∈ U) :
    V.image (collapse U u) = if Disjoint U V then V else insert u (V \ U) := by
  classical
  by_cases h : Disjoint U V
  · rw [if_pos h]
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [collapse, if_neg (show y ∉ U from fun hyU => disjoint_left.mp h hyU hy)]
      exact hy
    · intro hx
      exact mem_image.mpr ⟨x, hx, by
        rw [collapse, if_neg (show x ∉ U from fun hxU => disjoint_left.mp h hxU hx)]⟩
  · rw [if_neg h]
    have hcross : (U ∩ V).Nonempty := by
      simpa [disjoint_iff_inter_eq_empty, nonempty_iff_ne_empty] using h
    obtain ⟨z, hz⟩ := hcross
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      by_cases hyU : y ∈ U
      · simp [collapse, hyU]
      · simp [collapse, hyU, hy]
    · rintro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_image.mpr ⟨z, (mem_inter.mp hz).2, by simp [collapse, (mem_inter.mp hz).1]⟩
      · exact mem_image.mpr ⟨x, (mem_sdiff.mp hx).1, by simp [collapse, (mem_sdiff.mp hx).2]⟩

omit [DecidableEq ι] in
private theorem biUnion_image (J : Finset ι) (D : ι → Finset α) (f : α → α) :
    (J.biUnion fun i => (D i).image f) = (J.biUnion D).image f := by
  ext e
  simp only [mem_biUnion, mem_image]
  constructor
  · rintro ⟨i, hi, x, hx, rfl⟩
    exact ⟨x, ⟨i, hi, hx⟩, rfl⟩
  · rintro ⟨x, ⟨i, hi, hx⟩, rfl⟩
    exact ⟨i, hi, x, hx, rfl⟩

private theorem lift_contracted {I A : Finset ι} {U : Finset α} {u : α} {D : ι → Finset α}
    {q : ι → α → Bool} {pA : α → Bool}
    (hA : ∀ i ∈ A, MixedOn (D i ∩ U) (q i) pA)
    (hsolve : ∀ signs : ι → α → Bool, ∃ pB,
      ∀ i ∈ I \ A, MixedOn ((D i).image (collapse U u)) (signs i) pB) :
    ∃ p, ∀ i ∈ I, MixedOn (D i) (q i) p := by
  classical
  let f := collapse U u
  let d (x : α) := if x ∈ U then pA x else false
  let rep (i : ι) (y : α) := if h : ∃ x ∈ D i, f x = y then h.choose else y
  have hrep {i y} (hy : y ∈ (D i).image f) : rep i y ∈ D i ∧ f (rep i y) = y := by
    let h := mem_image.mp hy
    simpa only [rep, dif_pos h] using h.choose_spec
  let signs (i : ι) (y : α) := d (rep i y) != q i (rep i y)
  obtain ⟨pB, hpB⟩ := hsolve signs
  let p (x : α) := pB (f x) != d x
  refine ⟨p, fun i hi => ?_⟩
  have hval (x) : (p x != q i x) = (pB (f x) != (d x != q i x)) := xor_assoc _ _ _
  by_cases hiA : i ∈ A
  · obtain ⟨x, hx, y, hy, hne⟩ := hA i hiA
    have hleft (a) (ha : a ∈ U) : (p a != q i a) = ((pA a != q i a) != pB u) := by
      rw [hval, show f a = u by simp [f, collapse, ha], show d a = pA a by simp [d, ha], xor_comm]
    exact ⟨x, (mem_inter.mp hx).1, y, (mem_inter.mp hy).1, by
      rw [hleft x (mem_inter.mp hx).2, hleft y (mem_inter.mp hy).2]
      exact flip_ne hne _⟩
  · obtain ⟨x, hx, y, hy, hne⟩ := hpB i (mem_sdiff.mpr ⟨hi, hiA⟩)
    have hleft (a) (ha : a ∈ (D i).image f) :
        (p (rep i a) != q i (rep i a)) = (pB a != signs i a) := by
      rw [hval, (hrep ha).2]
    exact ⟨rep i x, (hrep hx).1, rep i y, (hrep hy).1, by rw [hleft x hx, hleft y hy]; exact hne⟩

/-- Strict Hall expansion suffices to satisfy any choice of signs in a finite
family of not-all-equal constraints. -/
theorem signed_hall (I : Finset ι) (D : ι → Finset α) (q : ι → α → Bool)
    (hHall : ∀ J ⊆ I, J.Nonempty → J.card + 1 ≤ (J.biUnion D).card) :
    ∃ p, ∀ i ∈ I, MixedOn (D i) (q i) p := by
  classical
  induction I using Finset.strongInduction generalizing D q with
  | H I ih =>
    by_cases hI : I.Nonempty
    swap
    · exact ⟨fun _ => false, fun i hi => (hI ⟨i, hi⟩).elim⟩
    by_cases htight : ∃ A ⊂ I, A.Nonempty ∧ (A.biUnion D).card = A.card + 1
    · obtain ⟨A, hAI, hA, hcard⟩ := htight
      let U := A.biUnion D
      have hU : U.Nonempty := card_pos.mp (by change 0 < (A.biUnion D).card; omega)
      obtain ⟨u, hu⟩ := hU
      obtain ⟨pA, hpA⟩ := ih A hAI D q (fun J hJA => hHall J (hJA.trans hAI.le))
      have left (i) (hi : i ∈ A) : MixedOn (D i ∩ U) (q i) pA := by
        have sub : D i ⊆ U := fun e he => mem_biUnion.mpr ⟨i, hi, he⟩
        rw [inter_eq_left.mpr sub]
        exact hpA i hi
      refine lift_contracted (u := u) left (fun signs => ih (I \ A) ?_ _ signs ?_)
      · exact proper_sdiff hAI.le hA
      · intro J hJ hJne
        let V := J.biUnion D
        rw [biUnion_image, show J.biUnion D = V from rfl, image_collapse U V u hu]
        split_ifs with hd
        · exact hHall J (hJ.trans sdiff_subset) hJne
        · rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hu)]
          have hdis : Disjoint A J := disjoint_sdiff.mono_right hJ
          have hcount := hHall (J ∪ A) (union_subset (hJ.trans sdiff_subset) hAI.le)
            (hJne.mono subset_union_left)
          rw [card_union_of_disjoint hdis.symm, union_biUnion] at hcount
          have hsum := card_sdiff_add_card V U
          change _ ≤ (V ∪ U).card at hcount
          change U.card = A.card + 1 at hcard
          omega
    · obtain ⟨i, hi⟩ := hI
      have hs := hHall {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
      simp only [card_singleton, singleton_biUnion] at hs
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (D i).card)
      let U : Finset α := {x, y}
      have hxU : x ∈ U := by simp [U]
      have hU : U.card = 2 := by simp [U, hxy]
      let pA (e : α) := q i e != decide (e = y)
      have left (j) (hj : j ∈ ({i} : Finset ι)) : MixedOn (D j ∩ U) (q j) pA := by
        obtain rfl := mem_singleton.mp hj
        refine ⟨x, mem_inter.mpr ⟨hx, hxU⟩, y, by simp [hy, U], ?_⟩
        simp [pA, hxy]
      refine lift_contracted (u := x) left (fun signs => ih (I \ {i}) ?_ _ signs ?_)
      · exact proper_sdiff (singleton_subset_iff.mpr hi) (singleton_nonempty i)
      · intro J hJ hJne
        let V := J.biUnion D
        have hJI : J ⊂ I := hJ.trans_ssubset
          (proper_sdiff (singleton_subset_iff.mpr hi) (singleton_nonempty i))
        have hV : J.card + 2 ≤ V.card := by
          have hLower := hHall J hJI.le hJne
          change J.card + 1 ≤ V.card at hLower
          have hNe : V.card ≠ J.card + 1 := fun h => htight ⟨J, hJI, hJne, h⟩
          omega
        rw [biUnion_image, show J.biUnion D = V from rfl, image_collapse U V x hxU]
        split_ifs
        · omega
        · rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hxU)]
          have hsum : V.card ≤ (V \ U).card + U.card := card_le_card_sdiff_add_card
          omega

/-- An unsatisfiable family of signed not-all-equal constraints has a nonempty
subfamily with at most as many variables as constraints. -/
theorem dense_subfamily_of_unsat (I : Finset ι) (D : ι → Finset α) (q : ι → α → Bool)
    (hn : ¬ ∃ p, ∀ i ∈ I, MixedOn (D i) (q i) p) :
    ∃ J ⊆ I, J.Nonempty ∧ (J.biUnion D).card ≤ J.card := by
  by_contra! h
  exact hn (signed_hall I D q (fun J hJ hj => by have := h J hJ hj; omega))

/-- If a designated subfamily is satisfiable, any unsatisfiable full system has a
dense subfamily containing an index outside the designated subfamily. -/
theorem dense_subfamily_meets_complement (I P : Finset ι) (D : ι → Finset α) (q : ι → α → Bool)
    (hpure : ∃ p, ∀ i ∈ P, MixedOn (D i) (q i) p)
    (hbad : ¬ ∃ p, ∀ i ∈ I, MixedOn (D i) (q i) p) :
    ∃ J ⊆ I, (∃ i ∈ J, i ∉ P) ∧ (J.biUnion D).card ≤ J.card := by
  classical
  by_contra! hstrict
  have pure (J : Finset ι) (hJ : J ⊆ I) (hd : (J.biUnion D).card ≤ J.card) : J ⊆ P := by
    intro i hi
    by_contra hiP
    exact (not_lt_of_ge hd) (hstrict J hJ ⟨i, hi, hiP⟩)
  let F := I.powerset.filter fun J => J.Nonempty ∧ (J.biUnion D).card ≤ J.card
  obtain ⟨J, hJI, hJne, hJdense⟩ := dense_subfamily_of_unsat I D q hbad
  have hF : (F.image Finset.card).Nonempty := ⟨J.card,
    mem_image.mpr ⟨J, mem_filter.mpr ⟨mem_powerset.mpr hJI, hJne, hJdense⟩, rfl⟩⟩
  obtain ⟨A, hAF, hmax⟩ := mem_image.mp (max'_mem _ hF)
  have hAI : A ⊆ I := mem_powerset.mp (mem_filter.mp hAF).1
  have hAdense := (mem_filter.mp hAF).2.2
  let U := A.biUnion D
  by_cases hU : U.Nonempty
  · obtain ⟨u, hu⟩ := hU
    obtain ⟨pA, hpA⟩ := hpure
    have left (i) (hi : i ∈ A) : MixedOn (D i ∩ U) (q i) pA := by
      have sub : D i ⊆ U := fun e he => mem_biUnion.mpr ⟨i, hi, he⟩
      rw [inter_eq_left.mpr sub]
      exact hpA i (pure A hAI hAdense hi)
    apply hbad (lift_contracted (u := u) left (fun signs => signed_hall (I \ A) _ signs ?_))
    intro K hK hKne
    let V := K.biUnion D
    have hAK : Disjoint A K := disjoint_sdiff.mono_right hK
    have hKI : K ∪ A ⊆ I := union_subset (hK.trans sdiff_subset) hAI
    have hlarge : A.card < (K ∪ A).card := by
      rw [card_union_of_disjoint hAK.symm]
      have := card_pos.mpr hKne
      omega
    have hV : (K ∪ A).card < (V ∪ U).card := by
      by_contra! hbound
      have hmem : K ∪ A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hKI,
        hKne.mono subset_union_left, by simpa only [union_biUnion] using hbound⟩
      have hle := le_max' (F.image Finset.card) (K ∪ A).card (mem_image_of_mem _ hmem)
      rw [← hmax] at hle
      omega
    rw [card_union_of_disjoint hAK.symm] at hV
    change U.card ≤ A.card at hAdense
    rw [biUnion_image, show K.biUnion D = V from rfl, image_collapse U V u hu]
    split_ifs with hd
    · rw [card_union_of_disjoint hd.symm] at hV
      omega
    · rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hu)]
      have := card_sdiff_add_card V U
      omega
  · obtain ⟨i, hi⟩ := (mem_filter.mp hAF).2.1
    obtain ⟨p, hp⟩ := hpure
    obtain ⟨x, hx, _, _, _⟩ := hp i (pure A hAI hAdense hi)
    exact hU ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩

/-- Once every precoloring is blocked by a light tree, but the all-heavy
triangles can be colored, some family with a nonsingleton component uses at
most one distinct heavy edge per component on average, counting shared edges
only once. -/
theorem dense_light_obstruction_of_cover (E : ι → Finset α) (L : Finset α) (T : Finset ι)
    (hdegree : ∀ e ∈ L, (T.filter fun t => e ∈ E t).card ≤ 2)
    (hgood : ∃ p : α → Bool,
      ∀ t ∈ T, E t ∩ L = ∅ → ∃ e ∈ E t, ∃ f ∈ E t, p e ≠ p f)
    (hcover : ∀ p : α → Bool, ∃ W ⊆ T, Shape E L W ∧ ∃ b,
      Labels E L W b ∧ Prescribes E L W b p) :
    ∃ J : Finset (Finset ι), (∃ W ∈ J, 1 < W.card) ∧
      (∀ W ∈ J, W ⊆ T ∧ Shape E L W ∧ ∃ b p, Labels E L W b ∧ Prescribes E L W b p) ∧
      (∀ W ∈ J, ∀ V ∈ J, W ≠ V → Disjoint W V) ∧
      (J.biUnion fun W => W.biUnion E \ L).card ≤ J.card := by
  classical
  let I := T.powerset.filter fun W => Shape E L W ∧ ∃ b p, Labels E L W b ∧ Prescribes E L W b p
  have data (W) (h : W ∈ I) : W ⊆ T ∧ Shape E L W ∧ ∃ b p, Labels E L W b ∧ Prescribes E L W b p :=
    ⟨mem_powerset.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have signs (W : Finset ι) : ∃ q : α → Bool, W ∈ I →
      ∃ b, Labels E L W b ∧ Prescribes E L W b q := by
    by_cases h : W ∈ I
    · obtain ⟨b, q, hb, hq⟩ := (data W h).2.2
      exact ⟨q, fun _ => ⟨b, hb, hq⟩⟩
    · exact ⟨fun _ => false, fun hW => (h hW).elim⟩
  choose q hq using signs
  let P := I.filter fun W => W.card ≤ 1
  have pure : ∃ p, ∀ W ∈ P, MixedOn (W.biUnion E \ L) (q W) p := by
    obtain ⟨p, hp⟩ := hgood
    refine ⟨p, fun W hWP => ?_⟩
    obtain ⟨hWI, hcard⟩ := mem_filter.mp hWP
    obtain ⟨hWT, hshape, _⟩ := data W hWI
    have hcount := hshape.1
    have hWcard : W.card = 1 := by omega
    obtain ⟨t, rfl⟩ := card_eq_one.mp hWcard
    simp only [singleton_biUnion, card_singleton] at hcount
    have hempty : E t ∩ L = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨e, he, f, hf, hne⟩ := hp t (hWT (mem_singleton_self _)) hempty
    have heavy (a) (ha : a ∈ E t) : a ∉ L := fun hh =>
      notMem_empty a (hempty ▸ mem_inter.mpr ⟨ha, hh⟩)
    obtain ⟨b, _, hqb⟩ := hq {t} hWI
    simp only [singleton_biUnion]
    refine ⟨e, mem_sdiff.mpr ⟨he, heavy e he⟩, f, mem_sdiff.mpr ⟨hf, heavy f hf⟩, ?_⟩
    rw [hqb t (mem_singleton_self _) e he (heavy e he), hqb t (mem_singleton_self _) f hf (heavy f hf)]
    exact flip_ne hne _
  have unsat : ¬ ∃ p, ∀ W ∈ I, MixedOn (W.biUnion E \ L) (q W) p := by
    rintro ⟨p, hp⟩
    obtain ⟨W, hWT, hshape, c, hc, hpc⟩ := hcover p
    have hWI : W ∈ I := mem_filter.mpr ⟨mem_powerset.mpr hWT, hshape, c, p, hc, hpc⟩
    obtain ⟨b, hb, hqb⟩ := hq W hWI
    have hdegW (e) (he : e ∈ L) : (W.filter fun t => e ∈ E t).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ hWT)).trans (hdegree e he)
    exact (blocks_iff_not_mixed hshape hdegW hb hqb).mp ⟨c, hc, hpc⟩ (hp W hWI)
  obtain ⟨J, hJI, witness, hcard⟩ := dense_subfamily_meets_complement I P (fun W => W.biUnion E \ L) q pure unsat
  refine ⟨J, ?_, fun W hW => data W (hJI hW), ?_, hcard⟩
  · obtain ⟨W, hWJ, hWP⟩ := witness
    exact ⟨W, hWJ, Nat.lt_of_not_ge (fun h => hWP (mem_filter.mpr ⟨hJI hWJ, h⟩))⟩
  · intro W hW V hV hne
    obtain ⟨hWT, hsW, b, _, hb, _⟩ := data W (hJI hW)
    obtain ⟨hVT, hsV, c, _, hc, _⟩ := data V (hJI hV)
    exact (disjoint_or_eq hWT hVT hdegree hsW hsV hb hc).resolve_right hne

/-- The reduction only assumes trees block all *good* precolorings. A precoloring
that fails goodness is blocked by the offending all-heavy triangle alone. -/
theorem dense_light_obstruction_of_good_cover (E : ι → Finset α) (L : Finset α) (T : Finset ι)
    (hdegree : ∀ e ∈ L, (T.filter fun t => e ∈ E t).card ≤ 2)
    (hexists : ∃ p : α → Bool,
      ∀ t ∈ T, E t ∩ L = ∅ → ∃ e ∈ E t, ∃ f ∈ E t, p e ≠ p f)
    (hcover : ∀ p : α → Bool,
      (∀ t ∈ T, E t ∩ L = ∅ → ∃ e ∈ E t, ∃ f ∈ E t, p e ≠ p f) →
      ∃ W ⊆ T, Shape E L W ∧ ∃ b, Labels E L W b ∧ Prescribes E L W b p) :
    ∃ J : Finset (Finset ι), (∃ W ∈ J, 1 < W.card) ∧
      (∀ W ∈ J, W ⊆ T ∧ Shape E L W ∧ ∃ b p, Labels E L W b ∧ Prescribes E L W b p) ∧
      (∀ W ∈ J, ∀ V ∈ J, W ≠ V → Disjoint W V) ∧
      (J.biUnion fun W => W.biUnion E \ L).card ≤ J.card := by
  classical
  refine dense_light_obstruction_of_cover E L T hdegree hexists fun p => ?_
  by_cases hp : ∀ t ∈ T, E t ∩ L = ∅ → ∃ e ∈ E t, ∃ f ∈ E t, p e ≠ p f
  · exact hcover p hp
  · have hbad : ∃ t ∈ T, E t ∩ L = ∅ ∧ ¬ ∃ e ∈ E t, ∃ f ∈ E t, p e ≠ p f := by
      by_contra! h
      exact hp h
    obtain ⟨t, ht, htL, hmono⟩ := hbad
    have fixed : ∃ d : Bool, ∀ e ∈ E t, p e = d := by
      by_cases he : (E t).Nonempty
      · obtain ⟨f, hf⟩ := he
        exact ⟨p f, fun e he' => not_not.mp (fun h => hmono ⟨e, he', f, hf, h⟩)⟩
      · exact ⟨false, fun e he' => (he ⟨e, he'⟩).elim⟩
    obtain ⟨d, hd⟩ := fixed
    refine ⟨{t}, singleton_subset_iff.mpr ht, ⟨?_, ?_⟩, fun _ => d, ?_, ?_⟩
    · simp [singleton_biUnion, htL]
    · intro B hB
      have hcard := card_lt_card hB
      simp only [card_singleton] at hcard
      omega
    · intro e he
      simp [singleton_biUnion, htL] at he
    · intro u hu e he _
      exact hd e ((mem_singleton.mp hu) ▸ he)

open SimpleGraph

/-- Apply the density theorem with the exact edge set, light edge set, and
precoloring hypotheses used in the Erdős 151 step. -/
theorem erdos151_dense_light_family {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Finset (Fin n))) :
    let E (t : Finset (Fin n)) := t.sym2 ∩ G.edgeFinset
    let L := G.edgeFinset.filter fun e => (T.filter fun t => e ∈ E t).card ≤ 2
    let good (p : Sym2 (Fin n) → Bool) := ∀ t ∈ T, E t ∩ L = ∅ →
      ∃ e ∈ E t, ∃ f ∈ E t, p e ≠ p f
    let tree (p : Sym2 (Fin n) → Bool) (W : Finset (Finset (Fin n))) :=
      ∃ b : Finset (Fin n) → Bool,
        (W.biUnion E ∩ L).card + 1 = W.card ∧
        (∀ B ⊂ W, B.card ≤ (B.biUnion E ∩ L).card) ∧
        (∀ t ∈ W, ∀ e ∈ E t, e ∉ L → p e = b t) ∧
        (∀ e ∈ W.biUnion E ∩ L, ∃ t ∈ W, ∃ u ∈ W, e ∈ E t ∧ e ∈ E u ∧ b t ≠ b u) ∧
        ∀ side : Fin n → Bool, (∃ t ∈ W, ∃ x ∈ t, ∃ y ∈ t, side x ≠ side y) →
          ∃ t ∈ W, ∃ x ∈ t, ∃ y ∈ t, side x ≠ side y ∧ s(x,y) ∉ L
    (∃ p, good p) →
    (∀ p, good p → ∃ W ⊆ T, tree p W ∧ 2 ≤ (W.filter fun t => (E t ∩ L).card = 1).card) →
    ∃ J : Finset (Finset (Finset (Fin n))), (∃ W ∈ J, 1 < W.card) ∧
      (∀ W ∈ J, W ⊆ T ∧ Shape E L W ∧ ∃ b p, Labels E L W b ∧ Prescribes E L W b p) ∧
      (∀ W ∈ J, ∀ V ∈ J, W ≠ V → Disjoint W V) ∧
      (J.biUnion fun W => W.biUnion E \ L).card ≤ J.card := by
  intro E L good tree hexists hcover
  apply dense_light_obstruction_of_good_cover E L T
    (fun e he => (mem_filter.mp he).2) hexists
  intro p hp
  obtain ⟨W, hWT, ⟨b, hcount, hsmall, hheavy, hlight, _⟩, _⟩ := hcover p hp
  exact ⟨W, hWT, ⟨hcount, hsmall⟩, b, hlight, hheavy⟩

end Erdos151LightComponents

#print axioms Erdos151LightComponents.mem_iff_reach
#print axioms Erdos151LightComponents.disjoint_or_eq
#print axioms Erdos151LightComponents.blocks_iff_not_mixed
#print axioms Erdos151LightComponents.signed_hall
#print axioms Erdos151LightComponents.dense_subfamily_of_unsat
#print axioms Erdos151LightComponents.dense_subfamily_meets_complement
#print axioms Erdos151LightComponents.dense_light_obstruction_of_cover
#print axioms Erdos151LightComponents.dense_light_obstruction_of_good_cover
#print axioms Erdos151LightComponents.erdos151_dense_light_family
