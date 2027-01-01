import Fans
import Routes
import ReverseBridge
import Partition
import ScoreSum
import Target

open Finset Relation TournamentCut TournamentRoute TournamentFans TournamentBits TournamentScore TournamentBridge

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ A _ k hk hl ht h hd
  classical
  have : NeZero k := ⟨by omega⟩
  have hrev : ∀ u v, u ≠ v → (A v u ↔ ¬ A u v) := fun u v hne => ht v u hne.symm
  obtain ⟨S,hS⟩ := partition_of_sums A k
    (score_sum A k hk hl ht fun v => (hd v).1)
    (score_sum (fun a b => A b a) k hk hl hrev fun v => (hd v).2)
  cases isEmpty_or_nonempty V with
  | inl h0 => exact ⟨fun _ _ => 0,fun _ v => isEmptyElim v⟩
  | inr h1 =>
    obtain ⟨x⟩ := h1
    have hs : S.Nonempty := Finset.Nonempty.mono (filter_subset (A x) S)
      (card_pos.mp (lt_of_lt_of_le (by omega) (hS x).1))
    have hb : (Sᶜ : Finset V).Nonempty := Finset.Nonempty.mono (filter_subset (A x) Sᶜ)
      (card_pos.mp (lt_of_lt_of_le (by omega) (hS x).2.1))
    obtain ⟨r,hr,hm⟩ := exists_min_image S (fun v => (S.filter (A v)).card) hs
    obtain ⟨s,hs',hn⟩ := exists_min_image Sᶜ (fun v => (Sᶜ.filter fun w => A w v).card) hb
    obtain ⟨E,c,hp,ho,hi⟩ := routes A hk h r s
    let D := E.image Prod.swap
    have hd' (u v : V) : (u,v) ∈ D ↔ (v,u) ∈ E := by simp [D]
    have ho' : ∀ v, (univ.filter fun w => (v,w) ∈ D).card ≤ k := by
      intro v
      simp only [hd']
      exact hi v
    have hi' : ∀ v, (univ.filter fun w => (w,v) ∈ D).card ≤ k := by
      intro v
      simp only [hd']
      exact ho v
    obtain ⟨ca,pa⟩ := fan A S E r
      (rootCut A hl ht k S E r hr hm ho hi (fun v _ => (hS v).1))
    obtain ⟨cb,pb⟩ := fan (fun u v => A v u) Sᶜ D s
      (rootCut (fun u v => A v u) hl hrev k Sᶜ D s hs' hn ho' hi' (fun v _ => (hS v).2.2.2))
    obtain ⟨cc,pc,qd⟩ := bridge A k S E ho hi (fun v => ⟨(hS v).1,(hS v).2.2.2⟩)
    let col := fun a b => if (a,b) ∈ E then c a b else
      if a ∈ S then ca a b else if b ∈ S then cc a b else cb b a
    refine ⟨col,fun i u v => ?_⟩
    let C := fun a b => A a b ∧ col a b = i
    have left (a : V) (ha : a ∈ S) : ReflTransGen C a r := by
      refine ReflTransGen.mono ?_ a r (pa i a ha)
      rintro x y ⟨hx,_,he,hnE,hc⟩
      exact ⟨he, by simpa [col,hnE,hx] using hc⟩
    have right (b : V) (hb' : b ∈ Sᶜ) : ReflTransGen C s b := by
      refine ReflTransGen.mono ?_ s b (ReflTransGen.swap s b (pb i b hb'))
      intro x y hxy
      obtain ⟨hy,hx,he,hnE,hc⟩ := hxy
      have hne : (x,y) ∉ E := mt (hd' y x).mpr hnE
      exact ⟨he, by simpa [col,hne,mem_compl.mp hx,mem_compl.mp hy] using hc⟩
    have middle : ReflTransGen C r s := by
      refine ReflTransGen.mono ?_ r s (hp i)
      rintro a b ⟨he,hab,hc⟩
      exact ⟨hab,by simpa [col,he] using hc⟩
    have start : ReflTransGen C u r := by
      by_cases hu : u ∈ S
      · exact left u hu
      obtain ⟨a,ha,he,hnE,hc⟩ := qd u (mem_compl.mpr hu) i
      exact (ReflTransGen.single (show C u a from
        ⟨he,by simpa [col,hnE,hu,ha] using hc⟩)).trans (left a ha)
    refine (start.trans middle).trans ?_
    by_cases hv : v ∈ S
    · obtain ⟨b,hb',he,hnE,hc⟩ := pc v hv i
      exact (right b hb').tail ⟨he,by simpa [col,hnE,mem_compl.mp hb',hv] using hc⟩
    exact right v (mem_compl.mpr hv)
