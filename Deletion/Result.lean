import Opening

/-! Forced victory despite arbitrary, known, advance deletions of winning patterns. -/
namespace Deletion
open Transversal Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- With m opening moves before the corner, a strict (m+1)! budget
suffices. O's placements outside the open block are arbitrary. -/
theorem keepGoing {L Y : Finset (Pattern n)} (hn : 4 ≤ n) (m : ℕ) :
    ∀ {k : ℕ} {p : Position n}, k + m + 2 = n → Phase1Inv k p →
      (remaining L p.X).card < Nat.factorial (m+1) → Force L Y (m+4) p := by
  induction m with
  | zero =>
    intro k p hk inv small
    exact finish hn hk inv small
  | succ m ih =>
    intro k p hk inv small
    refine step (t := Nat.factorial (m+1)) (m := m+4) inv (by omega) ?_ ?_
    · intro j hj _
      rw [Nat.factorial_succ] at small
      exact small.trans_le (Nat.mul_le_mul_right _ (by omega))
    · intro q hq few
      exact ih (by omega) hq few

/-- The sharper sufficient condition counts the union of neighborhoods,
so overlaps can be counted only once. -/
theorem unionBound (hn : 4 ≤ n) (L Y : Finset (Pattern n))
    (h : (excluded L).card < n * Nat.factorial (n-2)) :
    Force L Y (n+2) (⟨∅, ∅⟩ : Position n) := by
  have hp : 0 < n := by omega
  have inv : Phase1Inv 0 (⟨∅, ∅⟩ : Position n) := by
    refine ⟨isMatching_empty, rfl, rfl, ⟨(⟨0,hp⟩,⟨0,hp⟩), ?_⟩⟩
    simp
  refine step (t := Nat.factorial (n-2)) (m := n+1) inv (by omega) ?_ ?_
  · intro j _ hfirst
    exact lt_of_le_of_lt (card_filter_le _ _) (h.trans_le (Nat.mul_le_mul_right _ (hfirst rfl)))
  · intro q hq small
    have he : n - 2 = n - 3 + 1 := by omega
    rw [he] at small
    rw [show n + 1 = n - 3 + 4 by omega]
    exact keepGoing hn (n-3) (by omega) hq small

/-- X loses L winning patterns and O loses Y. There is no restriction on Y.
With Y = ∅, O can still win using any permutation. -/
theorem arbitraryDeletions (hn : 4 ≤ n) (L Y : Finset (Pattern n))
    (h : L.card * (1 + n.choose 2 + 2 * n.choose 3) < n * Nat.factorial (n-2)) :
    Force L Y (n+2) (⟨∅, ∅⟩ : Position n) :=
  unionBound hn L Y (lt_of_le_of_lt (excluded_le L) h)

/-- The usual variant deletes the same family for both players. -/
theorem shared (hn : 4 ≤ n) (L : Finset (Pattern n))
    (h : L.card ≤ (n * Nat.factorial (n-2) - 1) / volume n) :
    Force L L (n+2) (⟨∅, ∅⟩ : Position n) := by
  have hvol : 0 < volume n := by unfold volume; omega
  have hprod := (Nat.le_div_iff_mul_le hvol).mp h
  have hpos := Nat.mul_pos (show 0 < n by omega) (Nat.factorial_pos (n-2))
  exact arbitraryDeletions hn L L (show L.card * volume n < n * Nat.factorial (n-2) by omega)

theorem ten (L Y : Finset (Pattern 10)) (h : L.card ≤ 1409) :
    Force L Y 12 (⟨∅, ∅⟩ : Position 10) := by
  apply arbitraryDeletions (by decide) L Y
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide)

example (L : Finset (Pattern 6)) (h : L.card ≤ 2) :
    Force L ∅ 8 (⟨∅, ∅⟩ : Position 6) :=
  arbitraryDeletions (by decide) L ∅ (lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide))

example (L : Finset (Pattern 12)) (h : L.card ≤ 85888) :
    Force L L 14 (⟨∅, ∅⟩ : Position 12) :=
  shared (by decide) L (h.trans (by decide))

example : ¬ (1410 * volume 10 < 10 * Nat.factorial 8) := by decide
example : ¬ Force (∅ : Finset (Pattern 4)) ∅ 0 ⟨∅, ∅⟩ := by
  rw [unrestricted]
  exact not_hasTransversal_of_card_lt (by simp)

#print axioms Transversal.cornerWitness
#print axioms Deletion.excluded_le
#print axioms Deletion.unrestricted
#print axioms Deletion.chooseColumn
#print axioms Deletion.unionBound
#print axioms Deletion.arbitraryDeletions
#print axioms Deletion.shared
#print axioms Deletion.ten

end
end Deletion
