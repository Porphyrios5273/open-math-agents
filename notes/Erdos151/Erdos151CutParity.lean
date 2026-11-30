import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Vertex-cut precolorings of the Erdős 151 light-edge obstruction

Target: https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R1.H2.R1.H2
Parent reduction and triangle edge-set argument: https://github.com/lefttosolve2/open-math-agents/pull/18550

If the heavy edges are precolored by a vertex cut, an obstructing tree must have
an odd number of `false`-labeled triangles. Sum the triangle equations over
`ZMod 2`: each light edge is counted twice and sees one triangle of each label.
The number of light edges is one less than the number of triangles.

The cut-spanning hypothesis also makes the heavy colors determine the remaining
triangle colors among vertex-cut precolorings. Take the pointwise XOR of two
candidate vertex partitions and apply the cut-spanning hypothesis to that partition.
-/

namespace Erdos151CutParity

open Finset
open scoped BigOperators

private theorem two_zero : (2 : ZMod 2) = 0 := by decide

private theorem add_self_zero (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, two_zero, zero_mul]

/-- Twice-incident light edges with opposite labels force an odd zero-label class
when the edge coloring has zero sum on each triangle. -/
theorem blocking_cut_parity {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (W : Finset ι) (E : ι → Finset α) (L : Finset α) (p : α → ZMod 2)
    (b : ι → ZMod 2) (hThree : ∀ t ∈ W, (E t).card = 3)
    (hTotal : ∀ t ∈ W, ∑ e ∈ E t, p e = 0)
    (hHeavy : ∀ t ∈ W, ∀ e ∈ E t, e ∉ L → p e = b t)
    (hLight : ∀ e ∈ W.biUnion E ∩ L, ∃ t u, t ≠ u ∧
      W.filter (fun t => e ∈ E t) = {t, u} ∧ b t + b u = 1)
    (hCount : (W.biUnion E ∩ L).card + 1 = W.card) :
    ((W.filter fun t => b t = 0).card : ZMod 2) = 1 := by
  let U := W.biUnion E ∩ L
  have row (t) (ht : t ∈ W) :
      (∑ e ∈ U.filter (fun e => e ∈ E t), (b t - p e)) = b t := by
    have hinter : U.filter (fun e => e ∈ E t) = (E t).filter (fun e => e ∈ L) := by
      ext e
      simp only [U, mem_filter, mem_inter, mem_biUnion]
      constructor
      · rintro ⟨⟨_, hel⟩, het⟩
        exact ⟨het, hel⟩
      · rintro ⟨het, hel⟩
        exact ⟨⟨⟨t, ht, het⟩, hel⟩, het⟩
    rw [hinter, sum_filter]
    calc
      (∑ e ∈ E t, if e ∈ L then b t - p e else 0) = ∑ e ∈ E t, (b t - p e) := by
        apply sum_congr rfl
        intro e he
        by_cases h : e ∈ L
        · rw [if_pos h]
        · rw [if_neg h, hHeavy t ht e he h, sub_self]
      _ = b t := by
        rw [sum_sub_distrib, hTotal t ht, sub_zero, sum_const, hThree t ht]
        rw [nsmul_eq_mul]
        rw [show ((3 : ℕ) : ZMod 2) = 1 by decide, one_mul]
  have column (e) (he : e ∈ U) :
      (∑ t ∈ W.filter (fun t => e ∈ E t), (b t - p e)) = 1 := by
    obtain ⟨t, u, htu, hPair, hLabels⟩ := hLight e he
    rw [hPair, sum_pair htu]
    calc
      b t - p e + (b u - p e) = (b t + b u) - (p e + p e) := by abel
      _ = 1 := by rw [hLabels, add_self_zero, sub_zero]
  have hLabels : (∑ t ∈ W, b t) = (U.card : ZMod 2) := by
    calc
      (∑ t ∈ W, b t) = ∑ t ∈ W, ∑ e ∈ U.filter (fun e => e ∈ E t), (b t - p e) :=
        sum_congr rfl (fun t ht => (row t ht).symm)
      _ = ∑ e ∈ U, ∑ t ∈ W.filter (fun t => e ∈ E t), (b t - p e) := by
        simp only [sum_filter]
        exact sum_comm
      _ = ∑ _e ∈ U, (1 : ZMod 2) := sum_congr rfl column
      _ = (U.card : ZMod 2) := by simp
  have hCount' : (U.card : ZMod 2) + 1 = (W.card : ZMod 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun k : ℕ => (k : ZMod 2)) hCount
  calc
    ((W.filter fun t => b t = 0).card : ZMod 2) =
        ∑ t ∈ W.filter (fun t => b t = 0), (1 : ZMod 2) := by simp
    _ = ∑ t ∈ W, (1 - b t) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      generalize b t = x
      fin_cases x <;> decide
    _ = 1 := by
      rw [sum_sub_distrib, hLabels]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [← hCount']
      exact add_sub_cancel_left _ _

open SimpleGraph

/-- An edge has color 1 precisely when its endpoints are on different sides. -/
def cutColor {V : Type*} (side : V → ZMod 2) : Sym2 V → ZMod 2 :=
  Sym2.lift ⟨fun x y => side x + side y, fun x y => add_comm (side x) (side y)⟩

private theorem three_edge_set {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x y z : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ({x, y, z} : Finset (Fin n)).sym2 ∩ G.edgeFinset =
      ({s(x,y), s(x,z), s(y,z)} : Finset (Sym2 (Fin n))) := by
  apply Subset.antisymm
  · simp only [subset_iff, Sym2.forall, mem_inter, mk_mem_sym2_iff, mem_insert,
      mem_edgeFinset, mem_singleton, mem_edgeSet, and_imp]
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) h <;> simp [*] at *
  · simp [insert_subset, mem_inter, mem_edgeFinset, hxy, hxz, hyz]

/-- Specialization to the triangle and light-edge sets of the Erdős 151 reduction.
We encode both existing Boolean labels by 0 and 1 in `ZMod 2`. -/
theorem odd_zero_labels {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T W : Finset (Finset (Fin n))) (hT : T ⊆ G.cliqueFinset 3) (hW : W ⊆ T)
    (side : Fin n → ZMod 2) (b : Finset (Fin n) → ZMod 2) :
    let E (t : Finset (Fin n)) := t.sym2 ∩ G.edgeFinset
    let L := G.edgeFinset.filter fun e => (T.filter fun t => e ∈ E t).card ≤ 2
    (W.biUnion E ∩ L).card + 1 = W.card →
    (∀ t ∈ W, ∀ e ∈ E t, e ∉ L → cutColor side e = b t) →
    (∀ e ∈ W.biUnion E ∩ L, ∃ t ∈ W, ∃ u ∈ W, e ∈ E t ∧ e ∈ E u ∧ b t ≠ b u) →
    Odd (W.filter fun t => b t = 0).card := by
  classical
  intro E L hCount hHeavy hOpposite
  have hTriangle (t) (ht : t ∈ W) : (E t).card = 3 ∧ (∑ e ∈ E t, cutColor side e) = 0 := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp (hT (hW ht)))
    rw [show E {x, y, z} = _ from three_edge_set G hxy hxz hyz]
    have h1 : s(x,y) ≠ s(x,z) := by simp [hxz.ne, hyz.ne]
    have h2 : s(x,y) ≠ s(y,z) := by simp [hxy.ne, hxz.ne, hyz.ne]
    have h3 : s(x,z) ≠ s(y,z) := by simp [hxy.ne, hxz.ne]
    refine ⟨card_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩, ?_⟩
    rw [sum_insert (by simp [h1, h2]), sum_pair h3]
    simp only [cutColor, Sym2.lift_mk]
    calc
      _ = (side x + side x) + (side y + side y) + (side z + side z) := by abel
      _ = 0 := by simp only [add_self_zero, add_zero]
  have hLight (e) (he : e ∈ W.biUnion E ∩ L) : ∃ t u, t ≠ u ∧
      W.filter (fun t => e ∈ E t) = {t, u} ∧ b t + b u = 1 := by
    obtain ⟨t, ht, u, hu, het, heu, hne⟩ := hOpposite e he
    have htu : t ≠ u := fun h => hne (congrArg b h)
    have hle : (W.filter fun a => e ∈ E a).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ hW)).trans ((mem_filter.mp (mem_inter.mp he).2).2)
    have hsub : ({t, u} : Finset _) ⊆ W.filter (fun a => e ∈ E a) := by
      simp [insert_subset, ht, hu, het, heu]
    have hPair := eq_of_subset_of_card_le hsub (by simpa [htu] using hle)
    refine ⟨t, u, htu, hPair.symm, ?_⟩
    generalize b t = x at hne ⊢
    generalize b u = y at hne ⊢
    fin_cases x <;> fin_cases y <;> first | decide | contradiction
  have hOdd := blocking_cut_parity W E L (cutColor side) b
    (fun t ht => (hTriangle t ht).1) (fun t ht => (hTriangle t ht).2) hHeavy hLight hCount
  rw [Nat.odd_iff]
  exact (ZMod.natCast_eq_natCast_iff' _ 1 2).mp hOdd

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_cut (a b : Bool) : bit a + bit b = bit (a != b) := by
  cases a <;> cases b <;> decide

private theorem bit_injective : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> decide

/-- The parity condition in the project's Boolean conventions. -/
theorem odd_false_labels {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T W : Finset (Finset (Fin n))) (hT : T ⊆ G.cliqueFinset 3) (hW : W ⊆ T)
    (side : Fin n → Bool) (b : Finset (Fin n) → Bool) :
    let p : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y => side x != side y, by
      intro x y
      change (side x != side y) = (side y != side x)
      cases side x <;> cases side y <;> rfl⟩
    let E (t : Finset (Fin n)) := t.sym2 ∩ G.edgeFinset
    let L := G.edgeFinset.filter fun e => (T.filter fun t => e ∈ E t).card ≤ 2
    (W.biUnion E ∩ L).card + 1 = W.card →
    (∀ t ∈ W, ∀ e ∈ E t, e ∉ L → p e = b t) →
    (∀ e ∈ W.biUnion E ∩ L, ∃ t ∈ W, ∃ u ∈ W, e ∈ E t ∧ e ∈ E u ∧ b t ≠ b u) →
    Odd (W.filter fun t => b t = false).card := by
  intro p E L hCount hHeavy hOpposite
  have hCut (e : Sym2 (Fin n)) : cutColor (bit ∘ side) e = bit (p e) := by
    exact e.inductionOn fun x y => bit_cut (side x) (side y)
  have hParity := odd_zero_labels G T W hT hW (bit ∘ side) (bit ∘ b) hCount
    (fun t ht e he h => (hCut e).trans (congrArg bit (hHeavy t ht e he h))) (by
      intro e he
      obtain ⟨t, ht, u, hu, het, heu, hne⟩ := hOpposite e he
      exact ⟨t, ht, u, hu, het, heu, fun h => hne (bit_injective h)⟩)
  have hFilter : (W.filter fun t => (bit ∘ b) t = 0) = (W.filter fun t => b t = false) := by
    apply filter_congr
    intro t _
    change (bit (b t) = bit false) ↔ b t = false
    exact bit_injective.eq_iff
  rwa [← hFilter]

/-- The reduction's cut-spanning condition makes heavy-edge colors determine
the colors on all triangle edges among vertex-cut colorings. -/
theorem cut_agreement {V : Type*} [DecidableEq V] (W : Finset (Finset V))
    (L : Finset (Sym2 V)) (s r : V → Bool)
    (hSpans : ∀ side : V → Bool, (∃ t ∈ W, ∃ x ∈ t, ∃ y ∈ t, side x ≠ side y) →
      ∃ t ∈ W, ∃ x ∈ t, ∃ y ∈ t, side x ≠ side y ∧ s(x,y) ∉ L)
    (hHeavy : ∀ t ∈ W, ∀ x ∈ t, ∀ y ∈ t, s(x,y) ∉ L → (s x != s y) = (r x != r y)) :
    ∀ t ∈ W, ∀ x ∈ t, ∀ y ∈ t, (s x != s y) = (r x != r y) := by
  let side (x : V) := s x != r x
  have hDiff (x y : V) : side x ≠ side y ↔ (s x != s y) ≠ (r x != r y) := by
    dsimp [side]
    generalize s x = sx, s y = sy, r x = rx, r y = ry
    cases sx <;> cases sy <;> cases rx <;> cases ry <;> decide
  intro t ht x hx y hy
  by_contra h
  obtain ⟨u, hu, a, ha, b, hb, hDiff', hab⟩ := hSpans side ⟨t, ht, x, hx, y, hy, (hDiff x y).mpr h⟩
  exact (hDiff a b).mp hDiff' (hHeavy u hu a ha b hb hab)

end Erdos151CutParity

#print axioms Erdos151CutParity.blocking_cut_parity
#print axioms Erdos151CutParity.odd_zero_labels
#print axioms Erdos151CutParity.odd_false_labels
#print axioms Erdos151CutParity.cut_agreement
