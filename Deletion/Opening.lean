import Play

/-! X can choose a column with few remaining excluded permutations in a row
determined by the current position. The choice precedes O's next reply. -/
namespace Deletion
open Transversal Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem chooseColumn (L : Finset (Pattern n)) (S : Finset (Cell n))
    (r : Fin n) (J : Finset (Fin n)) (t : ℕ)
    (h : (remaining L S).card < J.card * t) :
    ∃ j ∈ J, (remaining L (insert (r,j) S)).card < t := by
  let child := fun j => remaining L (insert (r,j) S)
  have split : (J : Set (Fin n)).PairwiseDisjoint child := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro σ hi hj
    exact hne (((mem_filter.mp hi).2 (r,i) (mem_insert_self _ _)).symm.trans
      ((mem_filter.mp hj).2 (r,j) (mem_insert_self _ _)))
  have sub : J.biUnion child ⊆ remaining L S := by
    intro σ hσ
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hσ
    obtain ⟨h1, h2⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h1, fun z hz => h2 z (mem_insert_of_mem hz)⟩
  by_contra! bad
  apply (Nat.not_le.mpr h)
  calc
    J.card * t = ∑ _j ∈ J, t := by simp
    _ ≤ ∑ j ∈ J, (child j).card := sum_le_sum bad
    _ = (J.biUnion child).card := (card_biUnion split).symm
    _ ≤ _ := card_le_card sub

/-- If O occupies one cell of the open block, use its row and avoid
its column. Otherwise an arbitrary unused row works with every unused column. -/
theorem choices {p : Position n} {k : ℕ} (inv : Phase1Inv k p) (hk : k < n) :
    ∃ (r : Fin n) (J : Finset (Fin n)), n ≤ k + J.card + 1 ∧
      (k = 0 → n ≤ J.card) ∧ r ∈ freeRows p.X ∧
      (∀ z ∈ p.O, z ∈ openBlock (freeRows p.X) (freeCols p.X) → z.1 = r) ∧
      ∀ j ∈ J, j ∈ freeCols p.X ∧ (r,j) ∉ p.O := by
  have hc := card_freeCols inv.matchX
  rw [inv.cardX] at hc
  by_cases hit : ∃ z ∈ p.O, z ∈ openBlock (freeRows p.X) (freeCols p.X)
  · obtain ⟨a, ha, hab⟩ := hit
    obtain ⟨x, hx⟩ := inv.block
    have unique : ∀ z ∈ p.O, z ∈ openBlock (freeRows p.X) (freeCols p.X) → z = a :=
      fun z hz hb => (hx z hz hb).trans (hx a ha hab).symm
    obtain ⟨hr, hj⟩ := mem_product.mp hab
    refine ⟨a.1, (freeCols p.X).erase a.2, ?_, ?_, hr,
      fun z hz hb => congrArg Prod.fst (unique z hz hb), ?_⟩
    · have := card_erase_add_one hj
      omega
    · intro h0
      have ho := inv.cardO
      have hp := card_pos.mpr ⟨a,ha⟩
      omega
    · intro j hj
      obtain ⟨hne, hcol⟩ := mem_erase.mp hj
      exact ⟨hcol, fun h => hne (congrArg Prod.snd
        (unique _ h (mem_product.mpr ⟨hr, hcol⟩)))⟩
  · have hr := card_freeRows inv.matchX
    rw [inv.cardX] at hr
    obtain ⟨r, hrow⟩ := card_pos.mp (show 0 < (freeRows p.X).card by omega)
    exact ⟨r, freeCols p.X, by omega, by omega, hrow,
      fun z hz hb => (hit ⟨z,hz,hb⟩).elim,
      fun j hj => ⟨hj, fun ho => hit ⟨(r,j), ho, mem_product.mpr ⟨hrow,hj⟩⟩⟩⟩

theorem extend {p : Position n} {k : ℕ} (inv : Phase1Inv k p)
    {r j : Fin n} (hr : r ∈ freeRows p.X) (hj : j ∈ freeCols p.X)
    (covers : ∀ z ∈ p.O, z ∈ openBlock (freeRows p.X) (freeCols p.X) → z.1 = r)
    {d : Cell n} (hd : d ∉ (p.playX (r,j)).occupied) :
    Phase1Inv (k+1) ((p.playX (r,j)).playO d) := by
  have hX : (r,j) ∉ p.X := fun h => (mem_freeRows.mp hr) _ h rfl
  have hO : d ∉ p.O := fun h => hd (Position.mem_occupied.mpr (.inr h))
  refine ⟨?_, ?_, ?_, d, ?_⟩
  · simp only [Position.playO_X, Position.playX_X]
    intro a ha b hb heq
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · rfl
    · rcases heq with h | h
      · exact ((mem_freeRows.mp hr) b hb h.symm).elim
      · exact ((mem_freeCols.mp hj) b hb h.symm).elim
    · rcases heq with h | h
      · exact ((mem_freeRows.mp hr) a ha h).elim
      · exact ((mem_freeCols.mp hj) a ha h).elim
    · exact inv.matchX a ha b hb heq
  · rw [Position.playO_X, Position.playX_X, card_insert_of_notMem hX, inv.cardX]
  · rw [Position.playO_O, Position.playX_O, card_insert_of_notMem hO, inv.cardO]
  · intro z hz hb
    rcases mem_insert.mp hz with h | h
    · exact h
    rw [Position.playO_X, Position.playX_X, freeRows_insert, freeCols_insert] at hb
    obtain ⟨h1,h2⟩ := mem_product.mp hb
    have hrow := mem_erase.mp h1
    have hcol := mem_erase.mp h2
    exact (hrow.1 (covers z h (mem_product.mpr ⟨hrow.2,hcol.2⟩))).elim

/-- One X move chosen before all possible O replies. -/
theorem step {L Y : Finset (Pattern n)} {k t m : ℕ} {p : Position n}
    (inv : Phase1Inv k p) (hk : k + 3 ≤ n)
    (budget : ∀ j : ℕ, n ≤ k + j + 1 → (k = 0 → n ≤ j) →
      (remaining L p.X).card < j * t)
    (next : ∀ q : Position n, Phase1Inv (k+1) q →
      (remaining L q.X).card < t → Force L Y m q) : Force L Y (m+1) p := by
  obtain ⟨r, J, hJ, hfirst, hr, covers, legal⟩ := choices inv (by omega)
  obtain ⟨j, hj, small⟩ := chooseColumn L p.X r J t (budget _ hJ hfirst)
  obtain ⟨hcol, ho⟩ := legal j hj
  have hx : (r,j) ∉ p.X := fun h => (mem_freeRows.mp hr) _ h rfl
  refine Or.inr ⟨(r,j), fun h => (Position.mem_occupied.mp h).elim hx ho,
    Or.inr ⟨?_, ?_⟩⟩
  · have hj2 : 1 < J.card := by omega
    obtain ⟨j', hj'⟩ := card_pos.mp (show 0 < (J.erase j).card by
      have := card_erase_add_one hj
      omega)
    obtain ⟨hne, hmem⟩ := mem_erase.mp hj'
    refine ⟨(r,j'), ?_⟩
    intro h
    rcases Position.mem_occupied.mp h with hu | hu
    · rcases mem_insert.mp hu with a | a
      · exact hne (congrArg Prod.snd a)
      · exact (mem_freeRows.mp hr) _ a rfl
    · exact (legal j' hmem).2 hu
  · intro d hd
    have hq := extend inv hr hcol covers hd
    exact ⟨fun h => not_hasTransversal_of_card_lt (hq.cardO.trans_lt (by omega)) h.full,
      next _ hq small⟩

end
end Deletion
