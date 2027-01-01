import Internal
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace TournamentScore

private theorem score_bound (k : ℕ) (hk : 1 ≤ k) :
    (4:ℚ)^(8*k) * ((6 * (37*k : ℚ) + 13) * (5/8:ℚ)^(37*k)) < 1 := by
  have hb : (4:ℚ)^8 * (5/8:ℚ)^37 < 1/512 := by norm_num
  have he : (6 * (37*k : ℚ) + 13) * (1/512:ℚ)^k ≤ 235/512 := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k h ih =>
      rw [pow_succ,Nat.cast_succ]
      have h' : (6 * (37*((k:ℚ)+1)) + 13)*(1/512:ℚ) ≤ 6 * (37*k : ℚ) + 13 := by
        linarith only [show 0 ≤ (k:ℚ) by positivity]
      refine le_trans ?_ ih
      rw [mul_comm ((1/512:ℚ)^k), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h' (by positivity)
  rw [pow_mul, pow_mul, mul_left_comm, ← mul_pow]
  have hpow := pow_le_pow_left₀ (by positivity) hb.le k
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (by positivity)) (lt_of_le_of_lt he (by norm_num))

/-- The outdegree score distribution of a tournament controls the total bad weight
without introducing a bound on the number of vertices. -/
theorem score_sum {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (k : ℕ) (hk : 1 ≤ k) (hl : ∀ v, ¬ A v v)
    (ht : ∀ u v, u ≠ v → (A u v ↔ ¬ A v u))
    (hd : ∀ v, 37*k ≤ (univ.filter (A v)).card) :
    (∑ v : V, (4:ℚ)^(8*k) * (5/8:ℚ)^(univ.filter (A v)).card) < 1 := by
  let deg (v : V) := (univ.filter (A v)).card
  let q : ℚ := 5 / 8
  let B (d : ℕ) := (6 * (d : ℚ) + 13) * q^d
  have level (d : ℕ) (S : Finset V) (hs : ∀ u ∈ S, deg u = d) :
      S.card ≤ 2*d+1 := by
    by_cases he : S.Nonempty
    · have h := TournamentCut.internal A hl ht S
      have hsum : (∑ u ∈ S, (S.filter (A u)).card) ≤ S.card*d := by
        have he' := sum_le_sum (s := S) (fun u hu =>
          (card_le_card (filter_subset_filter (A u) (subset_univ S))).trans_eq (hs u hu))
        simpa [smul_eq_mul] using he'
      have hmul : S.card * S.card ≤ S.card * (2*d+1) := by nlinarith only [h,hsum]
      exact Nat.le_of_mul_le_mul_left hmul (card_pos.mpr he)
    · simp [not_nonempty_iff_eq_empty.mp he]
  have bound (n d : ℕ) (S : Finset V) (low : ∀ u ∈ S, d ≤ deg u)
      (high : ∀ u ∈ S, deg u < d+n) :
      ∑ u ∈ S, q^(deg u) ≤ B d := by
    induction n generalizing d S with
    | zero =>
      have hz : S = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
        (not_lt.mpr (low u hu)) (by simpa using high u hu)
      rw [hz,sum_empty]
      unfold B q
      positivity
    | succ n ih =>
      let T := S.filter fun u => deg u = d
      let U := S.filter fun u => ¬ deg u = d
      have ht' (u : V) (hu : u ∈ T) : deg u = d := (mem_filter.mp hu).2
      have hT : (T.card : ℚ) ≤ 2 * (d : ℚ) + 1 := by exact_mod_cast level d T ht'
      have hU : (∑ u ∈ U, q^(deg u)) ≤ B (d+1) := by
        apply ih
        · intro u hu
          obtain ⟨hs,ne⟩ := mem_filter.mp hu
          exact Nat.lt_of_le_of_ne (low u hs) (Ne.symm ne)
        · intro u hu
          have hm := high u (mem_filter.mp hu).1
          omega
      rw [← sum_filter_add_sum_filter_not S (fun u => deg u = d)]
      change (∑ u ∈ T, q^(deg u)) + (∑ u ∈ U, q^(deg u)) ≤ B d
      have hqp : 0 ≤ q^d := by unfold q; positivity
      have he : (∑ u ∈ T, q^(deg u)) = (T.card : ℚ) * q^d := by
        rw [sum_congr rfl (fun u hu => congrArg (q ^ ·) (ht' u hu)), sum_const, nsmul_eq_mul]
      rw [he]
      refine (add_le_add (mul_le_mul_of_nonneg_right hT hqp) hU).trans ?_
      unfold B
      rw [pow_succ, Nat.cast_succ]
      unfold q at *
      nlinarith only [hqp, show 0 ≤ (d:ℚ)*(5/8:ℚ)^d by positivity]
  have b := bound (Fintype.card V + 1) (37*k) univ (fun u _ => hd u)
    (fun u _ => by have h := card_filter_le (univ : Finset V) (A u)
                   rw [card_univ] at h
                   unfold deg
                   omega)
  rw [← mul_sum]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity))
  simpa [B,q] using score_bound k hk

end TournamentScore
