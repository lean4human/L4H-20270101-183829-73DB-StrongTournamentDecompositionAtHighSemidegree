import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Rotate

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop) [DecidableRel A] (k : ℕ), 1 ≤ k →
    (∀ v, ¬ A v v) →
    (∀ u v, u ≠ v → (A u v ↔ ¬ A v u)) →
    (∀ F : Finset (V × V), F.card < k →
      ∀ u v, Relation.ReflTransGen (fun a b => A a b ∧ (a, b) ∉ F) u v) →
    (∀ v, 37 * k ≤ (Finset.univ.filter (A v)).card ∧
      37 * k ≤ (Finset.univ.filter (fun u => A u v)).card) →
    ∃ c : V → V → Fin k, ∀ (i : Fin k) (u v : V),
      Relation.ReflTransGen (fun a b => A a b ∧ c a b = i) u v
