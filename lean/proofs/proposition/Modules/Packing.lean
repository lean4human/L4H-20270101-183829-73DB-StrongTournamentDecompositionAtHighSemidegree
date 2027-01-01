import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto
/-
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. Modified to isolate the branching lemma, specialize dependencies and update names.
https://github.com/lefttosolve2/open-math-agents/blob/db39bd6ece93d0af5c560d37ee8994cdab41079b/proofs/opg-decomposing-k-arc-strong-tournament-into-k-spanning-strong-digraphs.R2.H2.R1.H2.lean
-- Credit: @kumagi
-- Source: Open Problem Garden, Bang-Jensen and Yeo. Step of PR #285765.
-- The packing argument uses the tight-set proof of Edmonds' branching theorem.
-- Uses the cut and reversal lemmas of @Air-crypto (#156346)
-- and the minimum cut and score results of @zxcipo753 (#285765).
-/
open Finset Relation
open scoped Classical
namespace ShorePacking

variable {V I : Type} [DecidableEq V] [Fintype I]

def bd (E : Finset (V × V)) (X : Finset V) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ X ∧ e.2 ∉ X

def miss (R : I → Finset V) (X : Finset V) : Finset I :=
  univ.filter fun i => Disjoint X (R i)

lemma bd_sub (E : Finset (V × V)) (X Y : Finset V) :
    (bd E (X ∪ Y)).card + (bd E (X ∩ Y)).card ≤ (bd E X).card + (bd E Y).card := by
  rw [← card_union_add_card_inter, ← card_union_add_card_inter (bd E X)]
  apply Nat.add_le_add <;> apply card_le_card <;> intro a ha <;>
    simp only [bd, mem_union, mem_inter, mem_filter] at * <;> tauto

lemma miss_mem (R : I → Finset V) (X : Finset V) (i : I) :
    i ∈ miss R X ↔ ∀ x ∈ X, x ∉ R i := by
  simp [miss, disjoint_left]
variable [DecidableEq I]

/-- Every nonempty subset of the shore can still send one arc
for each color whose current root set it misses. -/
def safe (E : Finset (V × V)) (A : Finset V) (R : I → Finset V) :=
  ∀ X ⊆ A, X.Nonempty → (miss R X).card ≤ (bd E X).card

def tight (E : Finset (V × V)) (R : I → Finset V) (X : Finset V) :=
  (miss R X).card = (bd E X).card

variable {A : Finset V} {E : Finset (V × V)} {R : I → Finset V}

lemma uncross (h : safe E A R) {X Y : Finset V}
    (hx : X ⊆ A) (hy : Y ⊆ A) (ht : tight E R X) (hu : tight E R Y)
    (hne : (X ∩ Y).Nonempty) :
    tight E R (X ∩ Y) ∧ miss R (X ∩ Y) = miss R X ∪ miss R Y := by
  have sub : miss R X ∪ miss R Y ⊆ miss R (X ∩ Y) := by
    intro i hi
    rw [miss_mem]
    intro x hxy
    rcases mem_union.mp hi with hl | hr
    · exact (miss_mem _ _ _).mp hl x (mem_inter.mp hxy).1
    · exact (miss_mem _ _ _).mp hr x (mem_inter.mp hxy).2
  have he : miss R (X ∪ Y) = miss R X ∩ miss R Y := by
    ext i
    simp [miss, disjoint_union_left]
  have a := h (X ∩ Y) (inter_subset_left.trans hx) hne
  have b := h (X ∪ Y) (union_subset hx hy) (hne.mono (inter_subset_left.trans subset_union_left))
  rw [he] at b
  have c := card_union_add_card_inter (miss R X) (miss R Y)
  have d := bd_sub E X Y
  have e := card_le_card sub
  unfold tight at *
  exact ⟨by omega,(eq_of_subset_of_card_le sub (by omega)).symm⟩

/-- Grow a prescribed color across an edge which crosses no tight
cut that already meets that color. -/
lemma grow (h : safe E A R) (hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A)
    (i : I) (x : V) (hx : x ∈ A) (hx' : x ∉ R i) :
    ∃ e ∈ E, e.1 ∉ R i ∧ e.2 ∈ R i ∧
      safe (E.erase e) A (fun j => if j = i then insert e.1 (R j) else R j) := by
  have hn : A.Nonempty := ⟨x,hx⟩
  have hb : bd E A = ∅ := by
    ext e
    simp only [bd,mem_filter,notMem_empty,iff_false]
    exact fun he => he.2.2 (hE e he.1).2
  have hm := h A Subset.rfl hn
  rw [hb,card_empty] at hm
  have hma := card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
  let C := A.powerset.filter fun X =>
    tight E R X ∧ i ∉ miss R X ∧ ∃ u ∈ X, u ∉ R i
  have hc : A ∈ C := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    by unfold tight; simp only [hb,hma,card_empty], by simp [hma],x,hx,hx'⟩
  obtain ⟨X,hX,hmin⟩ := exists_min_image C Finset.card ⟨_,hc⟩
  obtain ⟨hXA,ht,hi,z,hz,hz'⟩ := mem_filter.mp hX
  have hsub := mem_powerset.mp hXA
  let Z := X \ R i
  have hzX : Z ⊆ X := sdiff_subset
  have hlt : miss R X ⊂ miss R Z := by
    refine ⟨fun j hj => (miss_mem _ _ _).mpr fun w hw =>
      (miss_mem _ _ _).mp hj w (hzX hw), fun h' => hi (h' ?_)⟩
    exact (miss_mem _ _ _).mpr fun w hw => (mem_sdiff.mp hw).2
  have hmore := lt_of_lt_of_le (card_lt_card hlt)
    (h Z (hzX.trans hsub) ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩⟩)
  rw [show (miss R X).card = _ from ht] at hmore
  obtain ⟨e,he,hout⟩ := exists_mem_notMem_of_card_lt_card hmore
  obtain ⟨heE,hu,hv⟩ := mem_filter.mp he
  obtain ⟨huX,hui⟩ := mem_sdiff.mp hu
  have hvX : e.2 ∈ X := by
    by_contra hh
    exact hout (mem_filter.mpr ⟨heE,huX,hh⟩)
  have hvi : e.2 ∈ R i := by
    by_contra hh
    exact hv (mem_sdiff.mpr ⟨hvX,hh⟩)
  refine ⟨e,heE,hui,hvi,?_⟩
  let R' := fun j => if j = i then insert e.1 (R j) else R j
  intro Y hy hne
  change (miss R' Y).card ≤ _
  have hyc := h Y hy hne
  have hs : miss R' Y ⊆ miss R Y := by
    intro j hj
    refine (miss_mem _ _ _).mpr fun w hw hw' => (miss_mem _ _ _).mp hj w hw ?_
    unfold R'
    split <;> simp [hw']
  have hcard := card_le_card hs
  have heq : bd (E.erase e) Y = (bd E Y).erase e := by
    ext a
    simp [bd,and_assoc]
  rw [heq]
  by_cases heY : e ∈ bd E Y
  · rw [card_erase_of_mem heY]
    by_cases hty : tight E R Y
    · obtain ⟨_,huY,hvY⟩ := mem_filter.mp heY
      have hiY : i ∈ miss R Y := by
        by_contra hnY
        obtain ⟨hit,hit'⟩ := uncross h hsub hy ht hty ⟨e.1,mem_inter.mpr ⟨huX,huY⟩⟩
        have hj : X ∩ Y ∈ C := mem_filter.mpr ⟨mem_powerset.mpr
          (inter_subset_left.trans hsub),hit,by rw [hit']; simp [hi,hnY],
          e.1,mem_inter.mpr ⟨huX,huY⟩,hui⟩
        exact (not_lt.mpr (hmin _ hj)) (card_lt_card
          ⟨inter_subset_left,fun f => hvY (mem_inter.mp (f hvX)).2⟩)
      have hsl : miss R' Y ⊂ miss R Y := by
        refine ⟨hs,fun hh => (miss_mem _ _ _).mp (hh hiY) e.1 huY ?_⟩
        simp [R']
      have := card_lt_card hsl
      omega
    · unfold tight at hty
      omega
  · rw [erase_eq_of_notMem heY]; exact hcard.trans hyc

lemma carry {α β : Type} {s : α → α → Prop} {t : β → β → Prop}
    (f : α → β) (h : ∀ a b, s a b → t (f a) (f b)) {x y : α}
    (hp : ReflTransGen s x y) : ReflTransGen t (f x) (f y) := by
  induction hp with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (h _ _ he)

/-- Rooted reachability packing. Recurse on the unused arcs,
then append the selected arc to paths ending at the new root. -/
lemma packing [Nonempty I] (h : safe E A R)
    (hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A) :
    ∃ c : V → V → I, ∀ i : I, ∀ x ∈ A, ∃ y ∈ R i,
      ReflTransGen (fun u v => (u,v) ∈ E ∧ c u v = i) x y := by
  induction E using Finset.strongInductionOn generalizing R with
  | _ E ih =>
    by_cases hh : ∀ i : I, ∀ x ∈ A, x ∈ R i
    · exact ⟨fun _ _ => Classical.arbitrary I,fun i x hx => ⟨x,hh i x hx,.refl⟩⟩
    push Not at hh
    obtain ⟨i,x,hx,hx'⟩ := hh
    obtain ⟨e,he,_,hv,hnew⟩ := grow h hE i x hx hx'
    obtain ⟨c,hc⟩ := ih (E.erase e) (erase_ssubset he) hnew
      (fun p hp => hE p (mem_of_mem_erase hp))
    let d : V → V → I := fun a b => if (a,b) = e then i else c a b
    refine ⟨d,?_⟩
    intro j u hu
    obtain ⟨y,hy,hp⟩ := hc j u hu
    have path : ReflTransGen (fun a b => (a,b) ∈ E ∧ d a b = j) u y := by
      refine carry id ?_ hp
      intro a b hab
      obtain ⟨hne,hm⟩ := mem_erase.mp hab.1
      exact ⟨hm,by simpa [d,hne] using hab.2⟩
    by_cases hj : j = i
    · subst j
      simp only [ite_true,mem_insert] at hy
      rcases hy with rfl | hy
      · exact ⟨e.2,hv,path.tail ⟨by simpa using he,by simp [d]⟩⟩
      · exact ⟨y,hy,path⟩
    · exact ⟨y,by simpa [hj] using hy,path⟩
end ShorePacking
