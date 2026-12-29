import Result

/-! Deletions clustered around a fixed pattern may exceed the uniform bound. -/
namespace Deletion
open Finset Transversal
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem rearranged {σ τ : Pattern n} {s : Finset (Fin n)}
    (h : σ ∈ rearrange τ s) : changes σ τ = s := by
  obtain ⟨d, _, rfl⟩ := mem_image.mp h
  ext i
  simp only [changes, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply, ne_eq,
    τ.injective.eq_iff]
  by_cases hi : i ∈ s
  · rw [Equiv.Perm.ofSubtype_apply_of_mem d.val hi]
    exact iff_of_true (fun he => d.property ⟨i,hi⟩ (Subtype.ext he)) hi
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem d.val hi]
    simp [hi]

theorem layer_spec {σ τ : Pattern n} {k : ℕ} :
    σ ∈ layer τ k ↔ (changes σ τ).card = k := by
  constructor
  · intro h
    obtain ⟨s, hs, ha⟩ := mem_biUnion.mp h
    rw [rearranged ha]
    exact (mem_powersetCard.mp hs).2
  · intro h
    exact mem_biUnion.mpr ⟨_, mem_powersetCard.mpr ⟨subset_univ _, h⟩, mem_rearrange σ τ⟩

theorem layer_card (τ : Pattern n) (k : ℕ) :
    (layer τ k).card = n.choose k * numDerangements k := by
  let sets := (univ : Finset (Fin n)).powersetCard k
  have pairwise : (sets : Set (Finset (Fin n))).PairwiseDisjoint (rearrange τ) := by
    intro a _ b _ h
    exact disjoint_left.mpr fun _ ha hb => h ((rearranged ha).symm.trans (rearranged hb))
  calc
    _ = ∑ s ∈ sets, (rearrange τ s).card := card_biUnion pairwise
    _ = ∑ _s ∈ sets, numDerangements k := by
      apply sum_congr rfl
      intro s hs
      have inj : Function.Injective (fun d : derangements ↥s => τ * Equiv.Perm.ofSubtype d.val) := by
        intro a b h
        exact Subtype.ext (Equiv.Perm.ofSubtype_injective (mul_left_cancel h))
      unfold rearrange
      rw [card_image_of_injective _ inj, card_univ, card_derangements_eq_numDerangements,
        Fintype.card_coe, (mem_powersetCard.mp hs).2]
    _ = _ := by simp [sets, card_powersetCard]

def neighborhood (τ : Pattern n) (r : ℕ) := (range (r+1)).biUnion (layer τ)

theorem neighborhood_spec {σ τ : Pattern n} {r : ℕ} :
    σ ∈ neighborhood τ r ↔ (changes σ τ).card ≤ r := by
  constructor
  · intro h
    obtain ⟨k,hk,ha⟩ := mem_biUnion.mp h
    rw [layer_spec.mp ha]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  · intro h
    exact mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le h), layer_spec.mpr rfl⟩

def total (n r : ℕ) := ∑ k ∈ range (r+1), n.choose k * numDerangements k

theorem neighborhood_card (τ : Pattern n) (r : ℕ) :
    (neighborhood τ r).card = total n r := by
  have split : (range (r+1) : Set ℕ).PairwiseDisjoint (layer τ) := by
    intro a _ b _ h
    exact disjoint_left.mpr fun _ ha hb =>
      h ((layer_spec.mp ha).symm.trans (layer_spec.mp hb))
  unfold neighborhood total
  rw [card_biUnion split]
  exact sum_congr rfl fun i _ => layer_card τ i

theorem clustered (hn : 4 ≤ n) (τ : Pattern n) (r : ℕ)
    (L Y : Finset (Pattern n)) (inside : L ⊆ neighborhood τ r)
    (h : total n (r+3) < n * Nat.factorial (n-2)) :
    Force L Y (n+2) (⟨∅, ∅⟩ : Position n) := by
  apply unionBound hn
  rw [← neighborhood_card τ (r+3)] at h
  refine lt_of_le_of_lt (card_le_card ?_) h
  intro σ hσ
  obtain ⟨μ,hμ,hb⟩ := mem_biUnion.mp hσ
  have hd : (changes σ μ).card ≤ 3 := by
    simp only [ball, mem_union, layer_spec] at hb
    omega
  have hr := neighborhood_spec.mp (inside hμ)
  have sub : changes σ τ ⊆ changes μ τ ∪ changes σ μ := by
    intro i hi
    have ne := (mem_filter.mp hi).2
    by_cases hh : μ i = τ i
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, fun he => ne (he.trans hh)⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, hh⟩))
  exact neighborhood_spec.mpr
    ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hr hd)))

set_option maxRecDepth 4000 in
theorem totals_ten : total 10 4 = 2176 ∧ total 10 7 = 291394 := by
  unfold total
  simp only [sum_range_succ, sum_range_zero]
  decide

/-- In the size-ten game, one may delete all 2176 permutations differing
from a specified one on at most four rows. -/
theorem tenCluster (τ : Pattern 10) (Y : Finset (Pattern 10)) :
    (neighborhood τ 4).card = 2176 ∧
    Force (neighborhood τ 4) Y 12 (⟨∅, ∅⟩ : Position 10) := by
  refine ⟨(neighborhood_card τ 4).trans totals_ten.1,
    clustered (by decide) τ 4 _ Y (Subset.refl _) ?_⟩
  rw [show 4 + 3 = 7 by decide, totals_ten.2]
  decide

#print axioms Deletion.clustered
#print axioms Deletion.tenCluster

end
end Deletion
