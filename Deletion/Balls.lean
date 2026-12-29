import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting the permutations ruled out by a list of deleted transversals. -/
namespace Deletion
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev Pattern (n : ℕ) := Equiv.Perm (Fin n)

def volume (n : ℕ) : ℕ := 1 + n.choose 2 + 2 * n.choose 3

def changes (σ τ : Pattern n) : Finset (Fin n) :=
  univ.filter fun i => σ i ≠ τ i

/-- Assign the entries on a set of rows using a derangement of those rows. -/
def rearrange (τ : Pattern n) (s : Finset (Fin n)) : Finset (Pattern n) :=
  univ.image (fun d : derangements ↥s => τ * Equiv.Perm.ofSubtype d.val)

theorem mem_rearrange (σ τ : Pattern n) :
    σ ∈ rearrange τ (changes σ τ) := by
  let f : Pattern n := τ.symm * σ
  let s := changes σ τ
  have moving (i : Fin n) : i ∈ s ↔ f i ≠ i := by
    simp only [s, changes, mem_filter, mem_univ, true_and, f, Equiv.Perm.mul_apply]
    simp only [ne_eq, Equiv.symm_apply_eq]
  have stable (i : Fin n) : f i ∈ s ↔ i ∈ s := by
    rw [moving, moving, ne_eq, f.injective.eq_iff]
  let d : Equiv.Perm ↥s := f.subtypePerm (p := fun i => i ∈ s) stable
  have hd : d ∈ derangements ↥s := by
    intro i hi
    exact (moving i.val).mp i.property (congrArg Subtype.val hi)
  refine mem_image.mpr ⟨⟨d, hd⟩, mem_univ _, ?_⟩
  change τ * Equiv.Perm.ofSubtype d = σ
  have back : Equiv.Perm.ofSubtype d = f :=
    Equiv.Perm.ofSubtype_subtypePerm stable (fun i hi => (moving i).mpr hi)
  rw [back]
  apply Equiv.ext
  intro i
  exact τ.apply_symm_apply (σ i)

def layer (τ : Pattern n) (k : ℕ) : Finset (Pattern n) :=
  (univ.powersetCard k).biUnion (rearrange τ)

theorem layer_le (τ : Pattern n) (k : ℕ) :
    (layer τ k).card ≤ n.choose k * numDerangements k := by
  let sets := (univ : Finset (Fin n)).powersetCard k
  calc
    _ ≤ ∑ s ∈ sets, (rearrange τ s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ sets, numDerangements k := by
      apply sum_le_sum
      intro s hs
      have hk := (mem_powersetCard.mp hs).2
      unfold rearrange
      refine card_image_le.trans ?_
      rw [card_univ, card_derangements_eq_numDerangements, Fintype.card_coe, hk]
    _ = _ := by simp [sets, card_powersetCard]

def ball (τ : Pattern n) : Finset (Pattern n) :=
  layer τ 0 ∪ layer τ 1 ∪ layer τ 2 ∪ layer τ 3

theorem in_ball {σ τ : Pattern n} (h : (changes σ τ).card ≤ 3) :
    σ ∈ ball τ := by
  have hmem (k : ℕ) (he : (changes σ τ).card = k) : σ ∈ layer τ k :=
    mem_biUnion.mpr ⟨_, mem_powersetCard.mpr ⟨subset_univ _, he⟩, mem_rearrange σ τ⟩
  simp only [ball, mem_union]
  rcases show (changes σ τ).card = 0 ∨ (changes σ τ).card = 1 ∨
      (changes σ τ).card = 2 ∨ (changes σ τ).card = 3 by omega with a|b|c|d
  · exact .inl (.inl (.inl (hmem _ a)))
  · exact .inl (.inl (.inr (hmem _ b)))
  · exact .inl (.inr (hmem _ c))
  · exact .inr (hmem _ d)

theorem ball_le (τ : Pattern n) : (ball τ).card ≤ volume n := by
  have h0 := layer_le τ 0
  have h1 := layer_le τ 1
  have h2 := layer_le τ 2
  have h3 := layer_le τ 3
  rw [show numDerangements 0 = 1 by decide, Nat.choose_zero_right, Nat.one_mul] at h0
  rw [show numDerangements 1 = 0 by decide, Nat.mul_zero] at h1
  rw [show numDerangements 2 = 1 by decide, Nat.mul_one] at h2
  rw [show numDerangements 3 = 2 by decide, Nat.mul_comm] at h3
  unfold ball volume
  have h01 := card_union_le (layer τ 0) (layer τ 1)
  have h012 := card_union_le (layer τ 0 ∪ layer τ 1) (layer τ 2)
  have h0123 := card_union_le (layer τ 0 ∪ layer τ 1 ∪ layer τ 2) (layer τ 3)
  omega

def excluded (L : Finset (Pattern n)) := L.biUnion ball

theorem excluded_le (L : Finset (Pattern n)) :
    (excluded L).card ≤ L.card * volume n := by
  calc
    _ ≤ ∑ τ ∈ L, (ball τ).card := card_biUnion_le
    _ ≤ ∑ _τ ∈ L, volume n := sum_le_sum (fun τ _ => ball_le τ)
    _ = _ := by simp

end
end Deletion
