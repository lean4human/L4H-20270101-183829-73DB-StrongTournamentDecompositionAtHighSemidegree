import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

open Finset

namespace CrossHall

/-- Assign a distinct arc to each incident vertex and color request. -/
theorem assign {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (k : ℕ) [NeZero k]
    (h : ∀ v, 2 * k ≤ (univ.filter (fun e : V × V =>
        R e.1 e.2 ∧ (e.1 = v ∨ e.2 = v))).card) :
    ∃ c : V → V → Fin k, ∀ v i, ∃ a b, R a b ∧ (a = v ∨ b = v) ∧ c a b = i := by
  classical
  let opts (p : V × Fin k) := univ.filter (fun e : V × V =>
    R e.1 e.2 ∧ (e.1 = p.1 ∨ e.2 = p.1))
  have hall : ∀ s : Finset (V × Fin k), s.card ≤ (s.biUnion opts).card := by
    intro s
    have left : ∀ p ∈ s, 2 * k ≤ ((s.biUnion opts).bipartiteAbove
        (fun q e => e ∈ opts q) p).card := by
      intro p hp
      apply (h p.1).trans
      apply card_le_card
      intro e he
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,he⟩,he⟩
    have right : ∀ e ∈ s.biUnion opts, (s.bipartiteBelow
        (fun q a => a ∈ opts q) e).card ≤ 2 * k := by
      intro e _
      have sub : s.bipartiteBelow (fun q a => a ∈ opts q) e ⊆
          ({e.1, e.2} : Finset V) ×ˢ (univ : Finset (Fin k)) := by
        intro p hp
        have hv := (mem_filter.mp (mem_filter.mp hp).2).2.2
        exact mem_product.mpr ⟨by simpa only [mem_insert,mem_singleton,eq_comm] using hv,mem_univ _⟩
      apply (card_le_card sub).trans
      rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right k (by grw [card_insert_le, card_singleton])
    exact Nat.le_of_mul_le_mul_right (card_mul_le_card_mul (fun p e => e ∈ opts p)
      left right) (by have := NeZero.pos k; omega)
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective opts).mp hall
  let g (e : V × V) : Fin k :=
    if he : ∃ p, f p = e then he.choose.2 else 0
  have hg (p : V × Fin k) : g (f p) = p.2 := by
    have he : ∃ q, f q = f p := ⟨p,rfl⟩
    unfold g
    rw [dite_eq_left he]
    exact congrArg Prod.snd (hf he.choose_spec)
  refine ⟨fun x y => g (x,y),fun v i => ?_⟩
  obtain ⟨_,hr,hv⟩ := mem_filter.mp (hm (v,i))
  exact ⟨_,_,hr,hv,hg (v,i)⟩

end CrossHall
