import Mathlib.Logic.Relation

namespace TournamentRoute

open Relation

variable {V : Type*} {R : V → V → Prop} {r s : V}

/-- Stop at the first visit to the destination, retaining only reachable edges. -/
private theorem prefix_to (h : ReflTransGen R r s) :
    ∃ T : V → V → Prop, (∀ u v, T u v → R u v) ∧ ReflTransGen T r s ∧
      (∀ v, ¬ T s v) ∧ (∀ u v, T u v → ReflTransGen T r u) := by
  let P := fun u v => R u v ∧ u ≠ s
  have first (x) (hx : ReflTransGen R r x) :
      ReflTransGen P r x ∨ ReflTransGen P r s := by
    induction hx with
    | refl => exact .inl .refl
    | @tail u v _ huv ih =>
      rcases ih with hru | hrs
      · by_cases hu : u = s
        · exact .inr (hu ▸ hru)
        · exact .inl (hru.tail ⟨huv, hu⟩)
      · exact .inr hrs
  let T := fun u v => P u v ∧ ReflTransGen P r u
  have liftReach (x) (hx : ReflTransGen P r x) : ReflTransGen T r x := by
    induction hx with
    | refl => exact .refl
    | tail hru huv ih => exact ih.tail ⟨huv, hru⟩
  exact ⟨T, fun _ _ ht => ht.1.1, liftReach s ((first s h).elim id id),
    fun _ ht => ht.1.2 rfl, fun u _ ht => liftReach u ht.2⟩

/-- A walk can be thinned to a subrelation with unique successors and predecessors. -/
theorem thin (h : ReflTransGen R r s) :
    ∃ T : V → V → Prop, (∀ u v, T u v → R u v) ∧ ReflTransGen T r s ∧
      (∀ u v w, T u v → T u w → v = w) ∧
      (∀ u v w, T v u → T w u → v = w) := by
  induction h with
  | refl =>
    exact ⟨fun _ _ => False, fun _ _ h => h.elim, .refl,
      fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  | @tail x y _ hxy ih =>
    obtain ⟨T, hsub, hrx, hout, hin⟩ := ih
    by_cases hy : ReflTransGen T r y
    · exact ⟨T, hsub, hy, hout, hin⟩
    obtain ⟨P, hP, hpath, hend, hreach⟩ := prefix_to hrx
    have fresh (u) (hu : P u y) : False := by
      apply hy
      exact ReflTransGen.mono hP r y ((hreach u y hu).tail hu)
    let U := fun u v => P u v ∨ (u = x ∧ v = y)
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · rintro u v (huv | ⟨rfl, rfl⟩)
      · exact hsub u v (hP u v huv)
      · exact hxy
    · have hru : ReflTransGen U r x :=
        ReflTransGen.mono (fun _ _ hp => Or.inl hp) r x hpath
      exact hru.tail (.inr ⟨rfl, rfl⟩)
    · rintro u v w (huv | ⟨hu, hv⟩) (huw | ⟨hu', hw⟩)
      · exact hout u v w (hP _ _ huv) (hP _ _ huw)
      · exact (hend _ (hu' ▸ huv)).elim
      · exact (hend _ (hu ▸ huw)).elim
      · exact hv.trans hw.symm
    · rintro u v w (hvu | ⟨hv, hu⟩) (hwu | ⟨hw, hu'⟩)
      · exact hin u v w (hP _ _ hvu) (hP _ _ hwu)
      · exact (fresh _ (hu' ▸ hvu)).elim
      · exact (fresh _ (hu ▸ hwu)).elim
      · exact hv.trans hw.symm

end TournamentRoute
