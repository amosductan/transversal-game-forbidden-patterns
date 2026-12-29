import Guan
import Balls

/-! A game with a fixed list of disallowed winning permutations for each player.
No cells are deleted. O may even retain every winning condition. -/
namespace Deletion
open Transversal Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def Owns (L : Finset (Pattern n)) (S : Finset (Cell n)) : Prop :=
  ∃ τ : Pattern n, τ ∉ L ∧ ∀ i, (i, τ i) ∈ S

theorem Owns.full {L : Finset (Pattern n)} {S : Finset (Cell n)} (h : Owns L S) :
    HasTransversal S := by
  obtain ⟨τ, _, hτ⟩ := h
  exact hasTransversal_iff_exists_perm.mpr ⟨τ, hτ⟩

theorem owns_empty {S : Finset (Cell n)} :
    Owns ∅ S ↔ HasTransversal S := by
  simp [Owns, hasTransversal_iff_exists_perm]

/-- X is to move. Deadlines count remaining X moves. As in Guan's game,
a full board without a winner is never a forced victory. -/
def Force (L Y : Finset (Pattern n)) : ℕ → Position n → Prop
  | 0, p => Owns L p.X
  | k+1, p => Owns L p.X ∨
      ∃ c, c ∉ p.occupied ∧
        (Owns L (p.playX c).X ∨
          ((∃ d, d ∉ (p.playX c).occupied) ∧
            ∀ d, d ∉ (p.playX c).occupied →
              ¬ Owns Y ((p.playX c).playO d).O ∧ Force L Y k ((p.playX c).playO d)))

theorem unrestricted (k : ℕ) (p : Position n) : Force ∅ ∅ k p ↔ XCanWin k p := by
  induction k generalizing p with
  | zero => exact owns_empty
  | succ k ih => simp only [Force, XCanWin, owns_empty, ih]

/-- Rows different from a final transversal, except for the missing row,
inject into X's surplus marks. -/
theorem distance {σ τ : Pattern n} {b : Fin n} {S : Finset (Cell n)}
    (hM : nearMatching σ b ⊆ S) (hc : S.card ≤ n + 2)
    (hτ : ∀ i, (i, τ i) ∈ S) : (changes σ τ).card ≤ 3 := by
  let T := (univ : Finset (Fin n)).image (fun i => (i, τ i))
  have hT : T ⊆ S := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact hτ i
  have hcard : T.card = n := by
    unfold T
    rw [card_image_of_injective _ (by intro i j hij; exact congrArg Prod.fst hij)]
    simp
  have hle : ((changes σ τ).erase b).card ≤ (S \ T).card := by
    apply card_le_card_of_injOn (fun i => (i, σ i))
    · intro i hi
      obtain ⟨hbi, hi⟩ := mem_erase.mp hi
      refine mem_sdiff.mpr ⟨hM (nearMatching_mem hbi), ?_⟩
      intro h
      obtain ⟨j, _, he⟩ := mem_image.mp h
      have hji : j = i := congrArg Prod.fst he
      subst j
      exact (mem_filter.mp hi).2 (congrArg Prod.snd he.symm)
    · intro i _ j _ h
      exact congrArg Prod.fst h
  rw [card_sdiff_of_subset hT, hcard] at hle
  by_cases hb : b ∈ changes σ τ
  · have := card_erase_add_one hb
    omega
  · rw [erase_eq_of_notMem hb] at hle
    omega

theorem retained {L : Finset (Pattern n)} {σ : Pattern n} {b : Fin n}
    {S : Finset (Cell n)} (hsafe : σ ∉ excluded L)
    (hM : nearMatching σ b ⊆ S) (hc : S.card ≤ n + 2)
    (h : HasTransversal S) : Owns L S := by
  obtain ⟨τ, hτ⟩ := hasTransversal_iff_exists_perm.mp h
  refine ⟨τ, fun ht => hsafe ?_, hτ⟩
  exact mem_biUnion.mpr ⟨τ, ht, in_ball (distance hM hc hτ)⟩

theorem transfer {L Y : Finset (Pattern n)} {σ : Pattern n} {b : Fin n}
    (hsafe : σ ∉ excluded L) {k : ℕ} {p : Position n}
    (hM : nearMatching σ b ⊆ p.X) (hc : p.X.card + k ≤ n + 2)
    (hw : XCanWin k p) : Force L Y k p := by
  induction k generalizing p with
  | zero => exact retained hsafe hM (by omega) hw
  | succ k ih =>
    rcases hw with h | ⟨c, hc0, h | ⟨hex, hall⟩⟩
    · exact Or.inl (retained hsafe hM (by omega) h)
    · have hc1 := card_insert_le c p.X
      exact Or.inr ⟨c, hc0, Or.inl (retained hsafe (hM.trans (subset_insert _ _))
        (by simp only [Position.playX_X]; omega) h)⟩
    · refine Or.inr ⟨c, hc0, Or.inr ⟨hex, ?_⟩⟩
      intro d hd
      obtain ⟨ho, hw'⟩ := hall d hd
      have hc1 := card_insert_le c p.X
      exact ⟨fun h => ho h.full, ih (hM.trans (subset_insert _ _))
        (by simp only [Position.playO_X, Position.playX_X]; omega) hw'⟩

/-- Count excluded permutations agreeing with every X mark of the opening. -/
def remaining (L : Finset (Pattern n)) (S : Finset (Cell n)) : Finset (Pattern n) :=
  (excluded L).filter fun σ => ∀ z ∈ S, σ z.1 = z.2

theorem finish {k : ℕ} {p : Position n} {L Y : Finset (Pattern n)}
    (hn : 4 ≤ n) (hk : k + 2 = n) (inv : Phase1Inv k p)
    (clear : (remaining L p.X).card < 1) : Force L Y 4 p := by
  obtain ⟨σ, b, c, hc, he, hex, hall⟩ := cornerWitness hn hk inv
  have safe : σ ∉ excluded L := by
    intro hs
    have hm : σ ∈ remaining L p.X := by
      refine mem_filter.mpr ⟨hs, ?_⟩
      intro z hz
      have h' : z ∈ nearMatching σ b := by
        rw [← he]
        exact mem_insert_of_mem hz
      exact (mem_nearMatching.mp h').2.symm
    have := card_pos.mpr ⟨σ, hm⟩
    omega
  refine Or.inr ⟨c, hc, Or.inr ⟨hex, ?_⟩⟩
  intro d hd
  obtain ⟨ho, hw⟩ := hall d hd
  refine ⟨fun h => ho h.full, transfer (b := b) safe ?_ ?_ hw⟩
  · rw [Position.playO_X, he]
  · rw [Position.playO_X, he]
    exact le_of_eq (congrArg (fun m : ℕ => m + 2) (card_nearMatching (σ := σ) (b := b)))

end
end Deletion
