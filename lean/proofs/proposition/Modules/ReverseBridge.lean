import CrossHall

open Finset

namespace TournamentBridge

private theorem many_remaining {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (s b : Finset V) (hs : 8*k ≤ s.card) (hb : b.card ≤ k) : 2*k ≤ (s \ b).card := by
  have h := le_card_sdiff b s
  omega

theorem bridge {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (k : ℕ) [NeZero k] (S : Finset V) (E : Finset (V × V))
    (ho : ∀ v, (univ.filter fun w => (v,w) ∈ E).card ≤ k)
    (hi : ∀ v, (univ.filter fun w => (w,v) ∈ E).card ≤ k)
    (hd : ∀ v, 8*k ≤ (S.filter (A v)).card ∧ 8*k ≤ (Sᶜ.filter fun u => A u v).card) :
    ∃ c : V → V → Fin k,
      (∀ v ∈ S, ∀ i, ∃ w ∈ Sᶜ, A w v ∧ (w,v) ∉ E ∧ c w v = i) ∧
      (∀ v ∈ Sᶜ, ∀ i, ∃ w ∈ S, A v w ∧ (v,w) ∉ E ∧ c v w = i) := by
  let R := fun a b => a ∈ Sᶜ ∧ b ∈ S ∧ A a b ∧ (a,b) ∉ E
  have choices (v : V) : 2*k ≤ (univ.filter (fun e : V × V =>
      R e.1 e.2 ∧ (e.1 = v ∨ e.2 = v))).card := by
    by_cases hv : v ∈ S
    · let T := (Sᶜ.filter fun w => A w v) \ (univ.filter fun w => (w,v) ∈ E)
      have ht : 2*k ≤ T.card := many_remaining _ _ (hd v).2 (hi v)
      let f : V → V × V := fun w => (w,v)
      have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
      rw [← card_image_of_injective T hf] at ht
      refine ht.trans (card_le_card ?_)
      intro e he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      simp only [T,mem_sdiff,mem_filter,mem_univ,true_and] at hw
      exact mem_filter.mpr ⟨mem_univ _,⟨hw.1.1,hv,hw.1.2,hw.2⟩,Or.inr rfl⟩
    · let T := S.filter (A v) \ (univ.filter fun w => (v,w) ∈ E)
      have ht : 2*k ≤ T.card := many_remaining _ _ (hd v).1 (ho v)
      let f : V → V × V := fun w => (v,w)
      have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
      rw [← card_image_of_injective T hf] at ht
      refine ht.trans (card_le_card ?_)
      intro e he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      simp only [T,mem_sdiff,mem_filter,mem_univ,true_and] at hw
      exact mem_filter.mpr ⟨mem_univ _,⟨mem_compl.mpr hv,hw.1.1,hw.1.2,hw.2⟩,Or.inl rfl⟩
  obtain ⟨c,hc⟩ := CrossHall.assign R k choices
  refine ⟨c,?_,?_⟩
  · intro v hv i
    obtain ⟨a,b,⟨ha,_,hab,he⟩,h,hi'⟩ := hc v i
    have hne : a ≠ v := fun h => mem_compl.mp ha (h.symm ▸ hv)
    obtain rfl := h.resolve_left hne
    exact ⟨a,ha,hab,he,hi'⟩
  · intro v hv i
    obtain ⟨a,b,⟨_,hb,hab,he⟩,h,hi'⟩ := hc v i
    have hne : b ≠ v := fun h => mem_compl.mp hv (h ▸ hb)
    obtain rfl := h.resolve_right hne
    exact ⟨b,hb,hab,he,hi'⟩

end TournamentBridge
