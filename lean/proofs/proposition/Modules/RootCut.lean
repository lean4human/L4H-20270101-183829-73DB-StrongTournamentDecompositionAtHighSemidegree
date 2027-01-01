import Internal
import Mathlib.Algebra.Module.NatInt
import Packing
import Mathlib.Data.Finset.Max

open Finset

namespace TournamentCut

/-- The smallest original outdegree on a shore selects one common root, even
if an adversary subsequently spends at most k arcs at each vertex in either direction. -/
theorem rootCut {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (hloop : ∀ v, ¬ A v v)
    (hp : ∀ u v, u ≠ v → (A u v ↔ ¬ A v u))
    (k : ℕ) (S : Finset V) (E : Finset (V × V)) (r : V) (hr : r ∈ S)
    (hmin : ∀ v ∈ S, (S.filter (A r)).card ≤ (S.filter (A v)).card)
    (hE : ∀ v, (univ.filter fun w => (v,w) ∈ E).card ≤ k)
    (hEin : ∀ v, (univ.filter fun w => (w,v) ∈ E).card ≤ k)
    (hd : ∀ v ∈ S, 8*k ≤ (S.filter (A v)).card) :
    ∀ X ⊆ S, X.Nonempty → r ∉ X →
      k ≤ (ShorePacking.bd ((S ×ˢ S).filter fun e => A e.1 e.2 ∧ e ∉ E) X).card := by
  intro X hX hx nr
  let D := ShorePacking.bd ((S ×ˢ S).filter fun e => A e.1 e.2 ∧ e ∉ E) X
  by_contra! hbad
  change D.card < k at hbad
  let d := (S.filter (A r)).card
  have hdmin : 8*k ≤ d := hd r hr
  have lost (u : V) (hu : u ∈ X) :
      ((S.filter (A u)) \ X).card ≤ 2*k := by
    let T := univ.filter fun w => (u,w) ∈ E
    have sub : (S.filter (A u)) \ X ⊆ T ∪ D.image Prod.snd := by
      intro w hw
      obtain ⟨hw', notx⟩ := mem_sdiff.mp hw
      obtain ⟨hwS, hA⟩ := mem_filter.mp hw'
      by_cases he : (u,w) ∈ E
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
      exact mem_union_right _ (mem_image.mpr ⟨(u,w),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hX hu,hwS⟩,hA,he⟩,hu,notx⟩,rfl⟩)
    have ht : T.card ≤ k := hE u
    have hf := (card_le_card sub).trans (card_union_le _ _)
    have hi := card_image_le (s := D) (f := Prod.snd)
    omega
  have lower (u : V) (hu : u ∈ X) : d ≤ (X.filter (A u)).card + 2*k := by
    have hm : d ≤ (S.filter (A u)).card := hmin u (hX hu)
    have inter : S.filter (A u) ∩ X ⊆ X.filter (A u) := by
      intro w hw
      obtain ⟨hw', hwX⟩ := mem_inter.mp hw
      exact mem_filter.mpr ⟨hwX,(mem_filter.mp hw').2⟩
    have he := card_sdiff_add_card_inter (S.filter (A u)) X
    have hi := card_le_card inter
    have hl := lost u hu
    omega
  have upper : 2*d+1 ≤ X.card+4*k := by
    have hl : X.card*d ≤ (∑ u ∈ X, (X.filter (A u)).card) + X.card*(2*k) := by
      simpa only [sum_const, sum_add_distrib, smul_eq_mul] using
        sum_le_sum (s := X) lower
    have hi := internal A hloop hp X
    have hmul : X.card*(2*d+1) ≤ X.card*(X.card+4*k) := by
      nlinarith only [hi, hl]
    exact Nat.le_of_mul_le_mul_left hmul (card_pos.mpr hx)
  have high : X.card ≤ d + 2*k := by
    have sub : X ⊆ S.filter (A r) ∪ D.image Prod.fst ∪
        (univ.filter fun v => (v,r) ∈ E) := by
      intro w hw
      by_cases ha : A r w
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hX hw,ha⟩))
      have hw' := (hp w r (fun he => nr (he ▸ hw))).mpr ha
      by_cases he : (w,r) ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(w,r),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hX hw,hr⟩,hw',he⟩,hw,nr⟩,rfl⟩))
    have h1 := (card_le_card sub).trans (card_union_le _ _)
    have h2 := card_union_le (S.filter (A r)) (D.image Prod.fst)
    have hi := card_image_le (s := D) (f := Prod.fst)
    have hr' := hEin r
    unfold d
    omega
  omega

end TournamentCut
