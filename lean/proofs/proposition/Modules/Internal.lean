import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod

open Finset
namespace TournamentCut

variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]

omit [Fintype V] in
theorem internal [DecidableEq V] (hloop : ∀ v, ¬ A v v)
    (hp : ∀ u v, u ≠ v → (A u v ↔ ¬ A v u)) (S : Finset V) :
    2 * (∑ u ∈ S, (S.filter (A u)).card) + S.card = S.card * S.card := by
  let b := fun u v => if A u v then 1 else 0
  have h (u v : V) : b u v + b v u + (if v = u then 1 else 0) = 1 := by
    by_cases he : v = u
    · subst v
      simp [b,hloop]
    by_cases ha : A v u
    · simp [b,he,ha,hp u v (Ne.symm he)]
    · simp [b,he,ha,hp u v (Ne.symm he)]
  have hh := show (∑ u ∈ S, ∑ v ∈ S, (b u v + b v u + (if v = u then 1 else 0))) =
      S.card * S.card by simp [h]
  simp only [sum_add_distrib, sum_ite_eq'] at hh
  rw [sum_comm (f := fun u v => b v u)] at hh
  simp only [card_filter]
  rw [two_mul]
  have he : (∑ u ∈ S, if u ∈ S then 1 else 0) = S.card := by simp
  rw [he] at hh
  exact hh

end TournamentCut
