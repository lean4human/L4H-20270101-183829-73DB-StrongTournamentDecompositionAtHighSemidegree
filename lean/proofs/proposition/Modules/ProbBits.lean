import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

open Finset

namespace TournamentBits

variable {V : Type} [Fintype V] [DecidableEq V]

def rare (S : Finset V) (z : Bool) (m : ℕ) : Finset (V → Bool) :=
  univ.filter fun c => (S.filter fun v => c v = z).card < m

private def wt (S : Finset V) (z : Bool) (v : V) (b : Bool) : ℕ :=
  if v ∈ S ∧ b = z then 1 else 4

private theorem partition (S : Finset V) (z : Bool) :
    (∑ c : V → Bool, ∏ v : V, wt S z v (c v)) =
      5 ^ S.card * 8 ^ (Fintype.card V - S.card) := by
  rw [← Fintype.prod_sum (wt S z)]
  have h (v : V) : (∑ b : Bool, wt S z v b) = if v ∈ S then 5 else 8 := by
    by_cases hv : v ∈ S <;> cases z <;> simp [wt,hv]
  simp only [h]
  rw [prod_ite]
  have hs : univ.filter (fun v => v ∈ S) = S := by ext; simp
  have hc : univ.filter (fun v => v ∉ S) = univ \ S := by ext; simp
  rw [hs,hc,prod_const,prod_const,card_sdiff_of_subset (subset_univ S),card_univ]

private theorem weight_bound {S : Finset V} {z : Bool} {m : ℕ}
    {c : V → Bool} (hc : c ∈ rare S z m) :
    4 * 4 ^ Fintype.card V ≤ 4 ^ m * ∏ v : V, wt S z v (c v) := by
  let q := fun v => v ∈ S ∧ c v = z
  have hq : univ.filter q = S.filter (fun v => c v = z) := by ext; simp [q]
  have h := (mem_filter.mp hc).2
  have ht := card_filter_add_card_filter_not (s := univ) q
  rw [hq,card_univ] at ht
  change 4 * 4 ^ Fintype.card V ≤ 4 ^ m * (∏ v : V, if q v then 1 else 4)
  rw [prod_ite,prod_const,prod_const,one_pow,one_mul,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem count_bound (S : Finset V) (z : Bool) (m : ℕ) :
    4 * (rare S z m).card * 8 ^ S.card ≤ 4 ^ m * 5 ^ S.card * 2 ^ Fintype.card V := by
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ (rare S z m))
    (f := fun c => ∏ v : V, wt S z v (c v)) (fun _ _ _ => Nat.zero_le _)
  have h := (sum_le_sum (s := rare S z m) (fun _ h => weight_bound h)).trans
    (show (∑ c ∈ rare S z m, 4^m * ∏ v : V, wt S z v (c v)) ≤
       4^m * ∑ c : V → Bool, ∏ v : V, wt S z v (c v) by
      rw [← mul_sum]; exact Nat.mul_le_mul_left _ hsub)
  rw [sum_const_nat (m := 4 * 4 ^ Fintype.card V) (fun _ _ => rfl),partition] at h
  apply Nat.le_of_mul_le_mul_left (c := 4 ^ Fintype.card V) _ (Nat.pow_pos (by decide))
  have hs : S.card ≤ Fintype.card V := by simpa using card_le_univ S
  have h8 : 8^S.card * 8^(Fintype.card V - S.card) = 4^(Fintype.card V) * 2^(Fintype.card V) := by
    rw [← pow_add,Nat.add_sub_of_le hs,← mul_pow]; rfl
  calc
    _ = ((rare S z m).card * (4 * 4 ^ Fintype.card V)) * 8 ^ S.card := by ring
    _ ≤ (4^m * (5^S.card * 8^(Fintype.card V-S.card))) * 8^S.card :=
      Nat.mul_le_mul_right _ h
    _ = 4^m * 5^S.card * (8^S.card * 8^(Fintype.card V-S.card)) := by ring
    _ = _ := by rw [h8]; ring

end TournamentBits
