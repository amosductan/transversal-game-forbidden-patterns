import Budget

namespace Corners
open Transversal Deletion Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

variable {σ : Pattern n} {b e : Fin n} {F : Finset (Cell n)}
  {L Y : Finset (Pattern n)} {U : Finset (Fin n)}

/-- Residual changes stay within U plus the missing row b. -/
def part (L : Finset (Pattern n)) (σ : Pattern n) (k : ℕ) (b : Fin n) (U : Finset (Fin n)) :=
  (shell L σ k).filter fun τ => τ b ≠ σ b ∧ ∀ i, i ≠ b → i ∉ U → τ i = σ i

theorem parts (L : Finset (Pattern n)) (σ : Pattern n) (k : ℕ) (hne : b ≠ e)
    (hb : b ∉ U) :
    (part L σ k b U).card + (part L σ k e U).card ≤ (shell L σ k).card := by
  have dis : Disjoint (part L σ k b U) (part L σ k e U) := by
    refine disjoint_left.mpr ?_
    intro τ h g
    exact (mem_filter.mp h).2.1 ((mem_filter.mp g).2.2 b hne hb)
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

def core (F : Finset (Cell n)) (σ : Pattern n) (U : Finset (Fin n)) :=
  F.filter fun z => z.1 ∈ U ∧ σ.symm z.2 ∈ U

def rim (F : Finset (Cell n)) (σ : Pattern n) (b : Fin n) (U : Finset (Fin n)) :=
  F.filter fun z => (z.1 = b ∧ σ.symm z.2 ∈ U) ∨ (z.2 = σ b ∧ z.1 ∈ U)

theorem apart (F : Finset (Cell n)) (σ : Pattern n) (hb : b ∉ U) :
    Disjoint (rim F σ b U) (core F σ U) := by
  apply disjoint_left.mpr
  intro z hz hc
  obtain ⟨hr,hs⟩ := (mem_filter.mp hc).2
  rcases (mem_filter.mp hz).2 with h|h
  · exact hb (h.1 ▸ hr)
  · rw [h.1,σ.symm_apply_apply] at hs
    exact hb hs

theorem partitionBound (F : Finset (Cell n)) (σ : Pattern n)
    (hne : b ≠ e) (hb : b ∉ U) (he : e ∉ U) :
    (rim F σ b U).card + (rim F σ e U).card + (core F σ U).card ≤ F.card := by
  have dis : Disjoint (rim F σ b U) (rim F σ e U) := by
    apply disjoint_left.mpr
    intro z h g
    rcases (mem_filter.mp h).2 with a|a <;> rcases (mem_filter.mp g).2 with c|c
    · exact hne (a.1.symm.trans c.1)
    · exact hb (a.1 ▸ c.2)
    · exact he (c.1 ▸ a.2)
    · exact hne (σ.injective (a.1.symm.trans c.1))
  rw [← card_union_of_disjoint dis,
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨apart F σ hb,apart F σ he⟩)]
  exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _))

def possible (F : Finset (Cell n)) (σ : Pattern n) (b : Fin n) (U : Finset (Fin n)) :=
  U.filter fun i => Live σ b F i

def good (F : Finset (Cell n)) (L : Finset (Pattern n)) (σ : Pattern n)
    (b : Fin n) (U : Finset (Fin n)) :=
  (possible F σ b U).filter fun i => swapP σ b i ∉ L

theorem surviving (F : Finset (Cell n)) (L : Finset (Pattern n)) (σ : Pattern n)
    (hb : b ∉ U) :
    U.card ≤ (good F L σ b U).card + (rim F σ b U).card + (part L σ 2 b U).card := by
  have killed : (U.filter fun i => ¬ Live σ b F i).card ≤ (rim F σ b U).card := by
    let victim (z : Cell n) := if z.1 = b then σ.symm z.2 else z.1
    refine le_trans (card_le_card ?_) (card_image_le (f := victim) (s := rim F σ b U))
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    have hne : i ≠ b := fun h => hb (h ▸ hi)
    by_cases h : (i,σ b) ∈ F
    · exact mem_image.mpr ⟨(i,σ b),mem_filter.mpr ⟨h,.inr ⟨rfl,hi⟩⟩,by simp [victim,hne]⟩
    · have hx : (b,σ i) ∈ F := by
        by_contra ha
        exact hn ⟨hne,h,ha⟩
      exact mem_image.mpr ⟨(b,σ i),mem_filter.mpr
        ⟨hx,.inl ⟨rfl,by simpa using hi⟩⟩,by simp [victim]⟩
  have swapped :
      ((possible F σ b U).filter fun i => ¬ swapP σ b i ∉ L).card ≤ (part L σ 2 b U).card := by
    apply card_le_card_of_injOn (fun i => swapP σ b i)
    · intro i hi
      obtain ⟨h,hx⟩ := mem_filter.mp hi
      obtain ⟨hu,hl⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨not_not.mp hx,swapDist σ hl.1⟩,?_,?_⟩
      · rw [swB]
        exact σ.injective.ne hl.1
      · intro j hne hj
        exact swOther hne (fun eq => hj (eq ▸ hu))
    · intro i _ j _ h
      have he : swapP σ b i b = swapP σ b j b := congrArg (fun τ : Pattern n => τ b) h
      rw [swB,swB] at he
      exact σ.injective he
  have eq := card_filter_add_card_filter_not (s := U) (p := fun i => Live σ b F i)
  have eq' := card_filter_add_card_filter_not (s := possible F σ b U)
    (p := fun i => swapP σ b i ∉ L)
  unfold good
  unfold possible at *
  omega

theorem failed {p : Position n} (a : Diag p σ b e) (hc : p.O.card + 2 = n)
    (ok : σ ∉ L) (lose : ¬ Force L Y 4 p)
    (guard : ∀ i ∈ U, Clear p.O b (σ b) → IsMatching p.O → Clear p.O e (σ e) ∧ i ≠ e) :
    let g := (good p.O L σ b U).card
    g*g ≤ g + (part L σ 3 b U).card + (core p.O σ U).card := by
  let G := good p.O L σ b U
  have spec (i : Fin n) (hi : i ∈ G) : i ∈ U ∧ Live σ b p.O i ∧ swapP σ b i ∉ L := by
    obtain ⟨ht,hg⟩ := mem_filter.mp hi
    exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,hg⟩
  have occupied : (G.offDiag.filter fun z => (z.1,σ z.2) ∈ p.O).card ≤
      (core p.O σ U).card := by
    apply card_le_card_of_injOn (fun z => (z.1,σ z.2))
    · intro z hz
      obtain ⟨h,hx⟩ := mem_filter.mp hz
      obtain ⟨hr,hs,_⟩ := mem_offDiag.mp h
      refine mem_filter.mpr ⟨hx,(spec _ hr).1,?_⟩
      exact (σ.symm_apply_apply z.2).symm ▸ (spec _ hs).1
    · intro z _ w _ h
      have eq : ((z.1, σ z.2) : Cell n) = (w.1, σ w.2) := h
      rw [Prod.mk.injEq] at eq
      exact Prod.ext eq.1 (σ.injective eq.2)
  have lost : (G.offDiag.filter fun z => ¬ (z.1,σ z.2) ∈ p.O).card ≤
      (part L σ 3 b U).card := by
    apply card_le_card_of_injOn (fun z => turnP σ b z.1 z.2)
    · intro z hz
      obtain ⟨h,hx⟩ := mem_filter.mp hz
      obtain ⟨hr,hs,hrs⟩ := mem_offDiag.mp h
      obtain ⟨ur,lr,ar⟩ := spec _ hr
      obtain ⟨us,ls,as'⟩ := spec _ hs
      have del : turnP σ b z.1 z.2 ∈ L := by
        by_contra ht
        exact lose (play a hc ok (guard _ ur) lr ls hrs hx ar as' ht)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨del,turnDist σ lr.1 ls.1 hrs⟩,?_,?_⟩
      · rw [trB lr.1 ls.1]
        exact σ.injective.ne lr.1
      · intro i hne hi
        exact trOther hne (fun h => hi (h ▸ ur)) (fun h => hi (h ▸ us))
    · rintro ⟨r,s⟩ h ⟨t,u⟩ h' heq
      obtain ⟨hr,hs,hrs⟩ := mem_offDiag.mp (mem_filter.mp h).1
      obtain ⟨ht,hu,htu⟩ := mem_offDiag.mp (mem_filter.mp h').1
      change turnP σ b r s = turnP σ b t u at heq
      have h₁ : r ≠ b := (spec _ hr).2.1.1
      have h₂ : s ≠ b := (spec _ hs).2.1.1
      have h₃ : t ≠ b := (spec _ ht).2.1.1
      have h₄ : u ≠ b := (spec _ hu).2.1.1
      have eq : σ r = σ t := (trB h₁ h₂).symm.trans
        ((congrArg (fun τ : Pattern n => τ b) heq).trans (trB h₃ h₄))
      have rt := σ.injective eq
      subst t
      have eq' : σ s = σ u := (trR h₂ hrs).symm.trans
        ((congrArg (fun τ : Pattern n => τ r) heq).trans (trR h₄ htu))
      exact Prod.ext rfl (σ.injective eq')
  have eq := card_filter_add_card_filter_not (s := G.offDiag) (p := fun z => (z.1,σ z.2) ∈ p.O)
  rw [offDiag_card] at eq
  change G.card * G.card ≤ G.card + (part L σ 3 b U).card + (core p.O σ U).card
  omega

end
end Corners
