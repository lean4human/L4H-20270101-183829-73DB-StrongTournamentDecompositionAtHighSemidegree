import RootCut
open Finset Relation ShorePacking

namespace TournamentFans

variable {V : Type} [DecidableEq V] {k : ℕ} [NeZero k]

theorem fan (A : V → V → Prop) [DecidableRel A]
    (S : Finset V) (E : Finset (V × V))
    (r : V)
    (hc : ∀ X ⊆ S, X.Nonempty → r ∉ X →
      k ≤ (bd ((S ×ˢ S).filter fun e => A e.1 e.2 ∧ e ∉ E) X).card) :
    ∃ c : V → V → Fin k, ∀ i : Fin k, ∀ x ∈ S,
      ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ A a b ∧ (a,b) ∉ E ∧ c a b = i) x r := by
  let D := (S ×ˢ S).filter fun e => A e.1 e.2 ∧ e ∉ E
  let R := fun _ : Fin k => ({r} : Finset V)
  have h : safe D S R := by
    intro X hx hn
    by_cases hxr : r ∈ X
    · have hem : miss R X = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun i hm => (miss_mem R X i).mp hm r hxr (mem_singleton_self r)
      rw [hem,card_empty]
      exact Nat.zero_le _
    · exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact hc X hx hn hxr)
  obtain ⟨c, hp⟩ := packing h (fun e he => mem_product.mp (mem_filter.mp he).1)
  refine ⟨c, fun i x hx => ?_⟩
  obtain ⟨y,hy,path⟩ := hp i x hx
  have eq : y = r := mem_singleton.mp hy
  subst y
  refine carry id ?_ path
  intro a b hab
  obtain ⟨he,ha,hn⟩ := mem_filter.mp hab.1
  exact ⟨(mem_product.mp he).1,(mem_product.mp he).2,ha,hn,hab.2⟩

end TournamentFans
