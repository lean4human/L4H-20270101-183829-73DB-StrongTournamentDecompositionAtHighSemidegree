import Packing
import RouteThin
import Mathlib.Data.Fintype.Prod

open Finset Relation
open scoped Classical

namespace TournamentRoute

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) {k : ℕ}

private theorem singleton_safe (s : V)
    (h : ∀ F : Finset (V × V), F.card < k → ∀ u v,
      ReflTransGen (fun a b => A a b ∧ (a,b) ∉ F) u v) :
    ShorePacking.safe (univ.filter fun e : V × V => A e.1 e.2)
      univ (fun _ : Fin k => {s}) := by
  intro X _ hX
  by_cases hs : s ∈ X
  · have empty : ShorePacking.miss (fun _ : Fin k => {s}) X = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (ShorePacking.miss_mem _ _ _).mp hi s hs (mem_singleton_self _)
    rw [empty, card_empty]
    exact Nat.zero_le _
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fin]
  by_contra! hlt
  obtain ⟨x, hx⟩ := hX
  have stay (z) (hz : ReflTransGen (fun a b => A a b ∧
      (a,b) ∉ ShorePacking.bd (univ.filter fun e : V × V => A e.1 e.2) X) x z) :
      z ∈ X := by
    induction hz with
    | refl => exact hx
    | tail _ huv ih =>
      by_contra hv
      exact huv.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv.1⟩, ih, hv⟩)
  exact hs (stay s (h _ hlt x s))

/-- Reserve a route of every colour, using at most one incoming and one
outgoing arc of each colour at any given vertex. -/
theorem routes (hk : 0 < k)
    (h : ∀ F : Finset (V × V), F.card < k → ∀ u v,
      ReflTransGen (fun a b => A a b ∧ (a,b) ∉ F) u v)
    (r s : V) :
    ∃ (E : Finset (V × V)) (c : V → V → Fin k),
      (∀ i, ReflTransGen (fun a b => (a,b) ∈ E ∧ A a b ∧ c a b = i) r s) ∧
      (∀ v, (univ.filter fun w => (v,w) ∈ E).card ≤ k) ∧
      (∀ v, (univ.filter fun w => (w,v) ∈ E).card ≤ k) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨c, hc⟩ := ShorePacking.packing (singleton_safe A s h)
    (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have each (i : Fin k) :
      ∃ T : V → V → Prop, (∀ u v, T u v → A u v ∧ c u v = i) ∧
        ReflTransGen T r s ∧
        (∀ u v w, T u v → T u w → v = w) ∧
        (∀ u v w, T v u → T w u → v = w) := by
    obtain ⟨y, hy, hpath⟩ := hc i r (mem_univ _)
    have hys := mem_singleton.mp hy
    subst y
    obtain ⟨T, hsub, hT, hout, hin⟩ := thin hpath
    exact ⟨T, fun u v huv => ⟨(mem_filter.mp (hsub u v huv).1).2, (hsub u v huv).2⟩,
      hT, hout, hin⟩
  choose T hsub hpath hout hin using each
  let E := univ.filter fun e : V × V => T (c e.1 e.2) e.1 e.2
  have used (u v) (huv : (u,v) ∈ E) : T (c u v) u v := (mem_filter.mp huv).2
  refine ⟨E, c, ?_, ?_, ?_⟩
  · intro i
    apply ReflTransGen.mono _ r s (hpath i)
    intro u v huv
    obtain ⟨ha, he⟩ := hsub i u v huv
    exact ⟨mem_filter.mpr ⟨mem_univ _, by simpa only [he] using huv⟩, ha, he⟩
  · intro v
    rw [← Fintype.card_fin k, ← card_univ]
    apply card_le_card_of_injOn (c v) (fun _ _ => mem_univ _)
    intro u hu w hw he
    exact hout (c v w) v u w (he ▸ used v u (mem_filter.mp hu).2) (used v w (mem_filter.mp hw).2)
  · intro v
    rw [← Fintype.card_fin k, ← card_univ]
    apply card_le_card_of_injOn (fun u => c u v) (fun _ _ => mem_univ _)
    intro u hu w hw he
    change c u v = c w v at he
    exact hin (c w v) v u w (he ▸ used u v (mem_filter.mp hu).2) (used w v (mem_filter.mp hw).2)

end TournamentRoute
