import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import ProbBits
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TournamentBits
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]


private def bad (N : V → Finset V) (m : ℕ) (z : Bool) : Finset (V → Bool) :=
  univ.biUnion (fun v => rare (N v) z m)

private theorem rare_rat (S : Finset V) (z : Bool) (m : ℕ) :
    4 * ((rare S z m).card : ℚ) ≤ (4:ℚ)^m * (5/8:ℚ)^S.card * 2^Fintype.card V := by
  rw [div_pow,mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast count_bound S z m

private theorem bad_sum (N : V → Finset V) (m : ℕ) (z : Bool)
    (h : (∑ v, (4:ℚ)^m * (5/8:ℚ)^(N v).card) < 1) :
    4 * (bad N m z).card < 2^Fintype.card V := by
  have hle : (bad N m z).card ≤ ∑ v, (rare (N v) z m).card := card_biUnion_le
  have htail : 4 * ((bad N m z).card : ℚ) < 2^Fintype.card V := by
    calc
      _ ≤ 4 * ((∑ v, (rare (N v) z m).card : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by decide)
      _ = ∑ v, 4 * ((rare (N v) z m).card : ℚ) := by rw [Nat.cast_sum,mul_sum]
      _ ≤ ∑ v, (4:ℚ)^m * (5/8:ℚ)^(N v).card * 2^Fintype.card V :=
        sum_le_sum fun v _ => rare_rat (N v) z m
      _ < _ := by
        rw [← sum_mul]
        exact (mul_lt_mul_of_pos_right h (by positivity : (0:ℚ) < 2^Fintype.card V)).trans_eq
          (one_mul _)
  exact_mod_cast htail

theorem partition_of_sums (A : V → V → Prop) [DecidableRel A] (k : ℕ)
    (ho : (∑ v : V, (4:ℚ)^(8*k) * (5/8:ℚ)^(univ.filter (A v)).card) < 1)
    (hi : (∑ v : V, (4:ℚ)^(8*k) * (5/8:ℚ)^(univ.filter fun u => A u v).card) < 1) :
    ∃ S : Finset V, ∀ v, 8*k ≤ (S.filter (A v)).card ∧
      8*k ≤ (Sᶜ.filter (A v)).card ∧ 8*k ≤ (S.filter fun u => A u v).card ∧
      8*k ≤ (Sᶜ.filter fun u => A u v).card := by
  let O := fun v => univ.filter (A v)
  let I := fun v => univ.filter (fun u => A u v)
  let m := 8*k
  let B := (bad O m true ∪ bad O m false) ∪ (bad I m true ∪ bad I m false)
  have small : B.card < (univ : Finset (V → Bool)).card := by
    have h := (card_union_le (bad O m true ∪ bad O m false) (bad I m true ∪ bad I m false)).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
    rw [card_univ,Fintype.card_fun,Fintype.card_bool]
    exact h.trans_lt (by
      have h₁ := bad_sum O m true ho
      have h₂ := bad_sum O m false ho
      have h₃ := bad_sum I m true hi
      have h₄ := bad_sum I m false hi
      omega)
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card small
  have hit (N : V → Finset V) (z : Bool) (h : c ∉ bad N m z) (v : V) :
      m ≤ ((N v).filter fun u => c u = z).card := by
    by_contra! h'
    exact h (mem_biUnion.mpr ⟨v,mem_univ v,mem_filter.mpr ⟨mem_univ c,h'⟩⟩)
  simp only [B,mem_union,not_or] at hc
  refine ⟨univ.filter (fun v => c v = true),fun v => ?_⟩
  have hcompl : (univ.filter (fun v => c v = true))ᶜ =
      univ.filter (fun v => c v = false) := by ext; simp
  rw [hcompl]
  simpa only [O,I,filter_filter,and_comm,m] using
    And.intro (hit O true hc.1.1 v) (And.intro (hit O false hc.1.2 v) (And.intro (hit I true hc.2.1 v) (hit I false hc.2.2 v)))

end TournamentBits
