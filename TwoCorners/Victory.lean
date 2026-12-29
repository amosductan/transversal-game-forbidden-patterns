import Finish
import Opening
import Mathlib.Data.Fintype.Perm

namespace Corners
open Transversal Deletion Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

/- Generalize Deletion.Opening to an arbitrary set of unsafe completions. -/
theorem chooseFew (B : Finset (Pattern n)) (S : Finset (Cell n))
    (r : Fin n) (J : Finset (Fin n)) (t : ℕ)
    (h : (leftOver B S).card < J.card * t) :
    ∃ j ∈ J, (leftOver B (insert (r,j) S)).card < t := by
  let child := fun j => leftOver B (insert (r,j) S)
  have split : (J : Set (Fin n)).PairwiseDisjoint child := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro σ hi hj
    exact hne (((mem_filter.mp hi).2 (r,i) (mem_insert_self _ _)).symm.trans
      ((mem_filter.mp hj).2 (r,j) (mem_insert_self _ _)))
  have sub : J.biUnion child ⊆ leftOver B S := by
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

theorem nextStep {B L Y : Finset (Pattern n)} {k t m : ℕ} {p : Position n}
    (inv : Phase1Inv k p) (hk : k + 3 ≤ n)
    (budget : ∀ j : ℕ, n ≤ k + j + 1 → (k = 0 → n ≤ j) →
      (leftOver B p.X).card < j * t)
    (next : ∀ q : Position n, Phase1Inv (k+1) q →
      (leftOver B q.X).card < t → Force L Y m q) : Force L Y (m+1) p := by
  obtain ⟨r, J, hJ, hfirst, hr, covers, legal⟩ := choices inv (by omega)
  obtain ⟨j, hj, small⟩ := chooseFew B p.X r J t (budget _ hJ hfirst)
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

theorem keepGoing {L Y : Finset (Pattern n)} {j : ℕ} (hj : 1 ≤ j) (m : ℕ) :
    ∀ {k : ℕ} {p : Position n}, k + m + 2 = n → Phase1Inv k p →
      (leftOver (unsafeSet L j) p.X).card < Nat.factorial (m+1) → Force L Y (m+4) p := by
  induction m with
  | zero =>
    intro k p hk inv small
    exact Corners.finish hj hk inv small
  | succ m ih =>
    intro k p hk inv small
    refine nextStep (B := unsafeSet L j) (t := Nat.factorial (m+1)) (m := m+4) inv (by omega) ?_ ?_
    · intro j hj _
      rw [Nat.factorial_succ] at small
      exact small.trans_le (Nat.mul_le_mul_right _ (by omega))
    · intro q hq few
      exact ih (by omega) hq few

theorem opening (hn : 5 ≤ n) {j : ℕ} (hj : 1 ≤ j) (L Y : Finset (Pattern n))
    (h : (unsafeSet L j).card < n * Nat.factorial (n-2)) :
    Force L Y (n+2) (⟨∅, ∅⟩ : Position n) := by
  have hp : 0 < n := by omega
  have inv : Phase1Inv 0 (⟨∅, ∅⟩ : Position n) := by
    refine ⟨isMatching_empty, rfl, rfl, ⟨(⟨0,hp⟩,⟨0,hp⟩), ?_⟩⟩
    simp
  refine nextStep (B := unsafeSet L j) (t := Nat.factorial (n-2)) (m := n+1) inv (by omega) ?_ ?_
  · intro j _ hfirst
    exact lt_of_le_of_lt (card_filter_le _ _) (h.trans_le (Nat.mul_le_mul_right _ (hfirst rfl)))
  · intro q hq small
    have he : n - 2 = n - 3 + 1 := by omega
    rw [he] at small
    rw [show n + 1 = n - 3 + 4 by omega]
    exact keepGoing hj (n-3) (by omega) hq small


/-- The two-corner guarantee, allowing any fixed deletion list Y for O.
H is written with natural subtractions. The strict premise itself forces H positive. -/
theorem weighted (hn : 5 ≤ n) {j : ℕ} (hj : 1 ≤ j) (L Y : Finset (Pattern n))
    (h : L.card * K n j < n * Nat.factorial (n-2) * H (n-2) j) :
    Force L Y (n+2) (⟨∅,∅⟩ : Position n) :=
  opening hn hj L Y (safeStart h)

theorem unrestrictedO (hn : 5 ≤ n) {j : ℕ} (hj : 1 ≤ j) (L : Finset (Pattern n))
    (h : L.card * K n j < n * Nat.factorial (n-2) * H (n-2) j) :
    Force L ∅ (n+2) (⟨∅,∅⟩ : Position n) :=
  weighted hn hj L ∅ h

/-- Translate a shared allowed family into the two forbidden lists. -/
theorem sharedFamily (hn : 5 ≤ n) {j t : ℕ} (hj : 1 ≤ j)
    (h : t * K n j < n * Nat.factorial (n-2) * H (n-2) j)
    (S : Finset (Pattern n)) (hs : Nat.factorial n - t ≤ S.card) :
    Force Sᶜ Sᶜ (n+2) (⟨∅,∅⟩ : Position n) := by
  have all : Fintype.card (Pattern n) = Nat.factorial n := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have small : Sᶜ.card ≤ t := by
    rw [card_compl,all]
    omega
  exact weighted hn hj _ _ ((Nat.mul_le_mul_right _ small).trans_lt h)

/-- The least allowed-family size guaranteeing a win with some finite deadline. -/
def g (n : ℕ) : ℕ := sInf {m : ℕ | ∀ S : Finset (Pattern n), m ≤ S.card →
  ∃ t : ℕ, Force Sᶜ Sᶜ t (⟨∅,∅⟩ : Position n)}

theorem gBound (hn : 5 ≤ n) {j t : ℕ} (hj : 1 ≤ j)
    (h : t * K n j < n * Nat.factorial (n-2) * H (n-2) j) :
    g n ≤ Nat.factorial n - t := by
  apply Nat.sInf_le
  intro S hs
  exact ⟨n+2,sharedFamily hn hj h S hs⟩


theorem H_formula (N j : ℕ) :
    H N j = min (2*j*(N-j-1)) (2*j*N-j*(j+1)-(N-1)) := by
  unfold H
  rw [Nat.sub_sub, Nat.sub_sub, Nat.mul_sub, Nat.mul_assoc 2 j (j+1)]

theorem H_pos {N j : ℕ} (hj : 1 ≤ j) (hu : j < N-1) : 0 < H N j := by
  have h : j+1 < N := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left h hj
  have h₂ := Nat.mul_le_mul_right N hj
  rw [Nat.one_mul] at h₂
  unfold H
  rw [Nat.mul_assoc 2 j N]
  apply lt_min <;> apply Nat.sub_pos_of_lt <;> omega

/-- With the stated range of j, this is the integer quotient in the hand proof. -/
theorem gEstimate (hn : 5 ≤ n) {j : ℕ} (hj : 1 ≤ j) (hu : j < (n-2)-1) :
    g n ≤ Nat.factorial n - (n * Nat.factorial (n-2) * H (n-2) j - 1) / K n j := by
  refine gBound hn hj ?_
  have h := Nat.mul_pos (Nat.mul_pos (show 0 < n by omega)
    (Nat.factorial_pos (n-2))) (H_pos hj hu)
  exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)

theorem tenNumbers :
    H 8 3 = 24 ∧ K 10 3 = 534 ∧
    18121 * K 10 3 < 10 * Nat.factorial 8 * H 8 3 ∧
    ¬ (18122 * K 10 3 < 10 * Nat.factorial 8 * H 8 3) := by decide

theorem ten (L : Finset (Pattern 10)) (h : L.card ≤ 18121) :
    Force L ∅ 12 (⟨∅,∅⟩ : Position 10) :=
  unrestrictedO (by decide) (j := 3) (by decide) L
    ((Nat.mul_le_mul_right _ h).trans_lt tenNumbers.2.2.1)

theorem tenShared (L : Finset (Pattern 10)) (h : L.card ≤ 18121) :
    Force L L 12 (⟨∅,∅⟩ : Position 10) :=
  weighted (by decide) (j := 3) (by decide) L L
    ((Nat.mul_le_mul_right _ h).trans_lt tenNumbers.2.2.1)

theorem tenFamilies : g 10 ≤ 3610679 :=
  gBound (n := 10) (t := 18121) (j := 3) (by decide) (by decide) tenNumbers.2.2.1

example (L : Finset (Pattern 5)) (h : L.card ≤ 1) :
    Force L ∅ 7 (⟨∅,∅⟩ : Position 5) :=
  unrestrictedO (by decide) (j := 1) (by decide) L
    ((Nat.mul_le_mul_right _ h).trans_lt (by decide))

example (L : Finset (Pattern 6)) (h : L.card ≤ 5) :
    Force L ∅ 8 (⟨∅,∅⟩ : Position 6) :=
  unrestrictedO (by decide) (j := 2) (by decide) L
    ((Nat.mul_le_mul_right _ h).trans_lt (by decide))

#print axioms Corners.diagonal
#print axioms Corners.blocked
#print axioms Corners.play
#print axioms Corners.unsafeBound
#print axioms Corners.surviving
#print axioms Corners.failed
#print axioms Corners.both
#print axioms Corners.single
#print axioms Corners.finish
#print axioms Corners.opening
#print axioms Corners.weighted
#print axioms Corners.unrestrictedO
#print axioms Corners.gBound
#print axioms Corners.gEstimate
#print axioms Corners.ten
#print axioms Corners.tenShared
#print axioms Corners.tenFamilies

end
end Corners
