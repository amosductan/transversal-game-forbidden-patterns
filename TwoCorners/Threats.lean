import Corners

namespace Corners
open Transversal Deletion Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

variable {σ : Pattern n} {b r s e : Fin n} {F : Finset (Cell n)}
  {L Y : Finset (Pattern n)}

def swapP (σ : Pattern n) (b r : Fin n) : Pattern n := σ * Equiv.swap b r
def turnP (σ : Pattern n) (b r s : Fin n) : Pattern n :=
  swapP σ b r * Equiv.swap r s

theorem swB (σ : Pattern n) (b r : Fin n) : swapP σ b r b = σ r := by
  simp [swapP]
theorem swR (σ : Pattern n) (b r : Fin n) : swapP σ b r r = σ b := by
  simp [swapP]
theorem swOther {i : Fin n} (u : i ≠ b) (v : i ≠ r) :
    swapP σ b r i = σ i := by
  simp [swapP, Equiv.swap_apply_of_ne_of_ne u v]

theorem trB (hr : r ≠ b) (hs : s ≠ b) : turnP σ b r s b = σ r := by
  simp [turnP, Equiv.swap_apply_of_ne_of_ne hr.symm hs.symm, swB]
theorem trR (hs : s ≠ b) (hrs : r ≠ s) : turnP σ b r s r = σ s := by
  simp [turnP, swOther hs hrs.symm]
theorem trS : turnP σ b r s s = σ b := by
  simp [turnP, swR]
theorem trOther {i : Fin n} (u : i ≠ b) (v : i ≠ r) (w : i ≠ s) :
    turnP σ b r s i = σ i := by
  simp [turnP, Equiv.swap_apply_of_ne_of_ne v w, swOther u v]

theorem one {p : Position n} {c : Cell n} {k : ℕ}
    (hc : c ∉ p.occupied) (h : Owns L (insert c p.X)) : Force L Y (k+1) p :=
  .inr ⟨c,hc,.inl h⟩

theorem swapWin {S : Finset (Cell n)} (ok : swapP σ b r ∉ L)
    (h₁ : (b,σ r) ∈ S) (h₂ : (r,σ b) ∈ S) (hm : nearMatching σ b ⊆ S) :
    Owns L S := by
  refine ⟨swapP σ b r,ok,?_⟩
  intro i
  by_cases h : i = b
  · subst i
    rw [swB]
    exact h₁
  by_cases t : i = r
  · subst i
    rw [swR]
    exact h₂
  rw [swOther h t]
  exact hm (nearMatching_mem h)

theorem turnWin {S : Finset (Cell n)} (hr : r ≠ b) (hs : s ≠ b) (hrs : r ≠ s)
    (ok : turnP σ b r s ∉ L) (h₁ : (b,σ r) ∈ S) (h₂ : (r,σ s) ∈ S)
    (h₃ : (s,σ b) ∈ S) (hm : nearMatching σ b ⊆ S) : Owns L S := by
  refine ⟨turnP σ b r s,ok,?_⟩
  intro i
  by_cases h : i = b
  · subst i
    rw [trB hr hs]
    exact h₁
  by_cases t : i = r
  · subst i
    rw [trR hs hrs]
    exact h₂
  by_cases u : i = s
  · subst i
    rw [trS]
    exact h₃
  rw [trOther h t u]
  exact hm (nearMatching_mem h)

/- The following two move trees adapt Guan's project/Phase2.lean, plans (i) and (ii).
   Each winning leaf now exhibits the actual allowed permutation. -/
theorem leftPlan (ok₁ : swapP σ b r ∉ L) (ok₂ : swapP σ b s ∉ L)
    (ok₃ : turnP σ b r s ∉ L)
    (hlr : Live σ b F r) (hls : Live σ b F s) (hrs : r ≠ s) (hcross : (r, σ s) ∉ F)
    (hdev₁ : ∀ g ∉ nearMatching σ b, ¬ HasTransversal (insert g (insert (b, σ b) F)))
    (hdev₂ : ∀ g ∉ nearMatching σ b,
      ¬ HasTransversal (insert g (insert (r, σ b) (insert (b, σ b) F)))) :
    Force L Y 3 (⟨nearMatching σ b, insert (b, σ b) F⟩ : Position n) := by
  obtain ⟨hrb, hrd, hbr⟩ := hlr
  obtain ⟨hsb, hsd, hbs⟩ := hls
  have hcrossM : (r, σ s) ∉ nearMatching σ b := cross_notMem_nearMatching hrs
  -- X plays `(b, σ r)` at ply `2n-1`
  refine Or.inr ⟨(b, σ r), ?_, Or.inr ⟨⟨(s, σ b), ?_⟩, ?_⟩⟩
  · simp [Position.occupied, mem_nearMatching, Prod.ext_iff, hrb, hbr]
  · simp [Position.occupied, Position.playX, mem_nearMatching, Prod.ext_iff,
      hsb, hsb.symm, hsd]
  intro c₂ hc₂
  refine ⟨fun h => hdev₁ c₂ (fun h => hc₂ (Position.mem_occupied.2 (Or.inl (Finset.mem_insert_of_mem h)))) h.full,
    ?_⟩
  by_cases hc₂r : c₂ = (r, σ b)
  · -- O blocks `(r,d)`; X plays `(s,d)` at ply `2n+1`
    subst hc₂r
    refine Or.inr ⟨(s, σ b), ?_, Or.inr ⟨⟨(b, σ s), ?_⟩, ?_⟩⟩
    · simp [Position.occupied, Position.playX, Position.playO, mem_nearMatching, Prod.ext_iff,
        hsb, hsb.symm, hrs.symm, hsd]
    · simp [Position.occupied, Position.playX, Position.playO, mem_nearMatching, Prod.ext_iff,
        hrb.symm, hrs.symm, hsb, hsb.symm, hbs]
    intro c₃ hc₃
    refine ⟨fun h => hdev₂ c₃ (fun h => hc₃ (Position.mem_occupied.2
      (Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))) h.full, ?_⟩
    -- the double threat: `(b, σ s)` and `(r, σ s)` both complete X's set
    by_cases hc₃b : c₃ = (b, σ s)
    · -- O blocks `(b, σ s)`; X takes `(r, σ s)`
      subst hc₃b
      refine one (c := (r, σ s)) ?_ ?_
      · simp [Position.occupied, Position.playX, Position.playO, Prod.ext_iff,
          hrb, hrs, hrs.symm, hsb, hcross, hcrossM]
      · simp only [Position.playO_X, Position.playX_X]
        exact turnWin hrb hsb hrs ok₃ (by simp) (by simp) (by simp)
          ((subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _)))
    · -- O does not block `(b, σ s)`; X takes it
      refine one (c := (b, σ s)) ?_ ?_
      · simp [Position.occupied, Position.playX, Position.playO, mem_nearMatching, Prod.ext_iff,
          hrb.symm, hrs.symm, hsb, hsb.symm, hbs, Ne.symm hc₃b]
      · simp only [Position.playO_X, Position.playX_X]
        exact swapWin ok₂ (by simp) (by simp)
          ((subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _)))
  · -- O does not block `(r,d)`; X takes it and wins at ply `2n+1`
    refine one (c := (r, σ b)) ?_ ?_
    · simp [Position.occupied, Position.playX, Position.playO, mem_nearMatching, Prod.ext_iff,
        hrb, hrb.symm, hrd, Ne.symm hc₂r]
    · simp only [Position.playO_X, Position.playX_X]
      exact swapWin ok₁ (by simp) (by simp) ((subset_insert _ _).trans (subset_insert _ _))

theorem rightPlan (ok₁ : swapP σ b r ∉ L) (ok₂ : swapP σ b s ∉ L)
    (ok₃ : turnP σ b s r ∉ L)
    (hlr : Live σ b F r) (hls : Live σ b F s) (hrs : r ≠ s) (hcross : (s, σ r) ∉ F)
    (hdev₁ : ∀ g ∉ nearMatching σ b, ¬ HasTransversal (insert g (insert (b, σ b) F)))
    (hdev₂ : ∀ g ∉ nearMatching σ b,
      ¬ HasTransversal (insert g (insert (b, σ r) (insert (b, σ b) F)))) :
    Force L Y 3 (⟨nearMatching σ b, insert (b, σ b) F⟩ : Position n) := by
  obtain ⟨hrb, hrd, hbr⟩ := hlr
  obtain ⟨hsb, hsd, hbs⟩ := hls
  have hcrossM : (s, σ r) ∉ nearMatching σ b := cross_notMem_nearMatching (Ne.symm hrs)
  -- X plays `(r, d)` at ply `2n-1`
  refine Or.inr ⟨(r, σ b), ?_, Or.inr ⟨⟨(b, σ s), ?_⟩, ?_⟩⟩
  · simp [Position.occupied, mem_nearMatching, Prod.ext_iff, hrb, hrb.symm, hrd]
  · simp [Position.occupied, Position.playX, mem_nearMatching, Prod.ext_iff,
      hsb, hrb.symm, hbs]
  intro c₂ hc₂
  refine ⟨fun h => hdev₁ c₂ (fun h => hc₂ (Position.mem_occupied.2 (Or.inl (Finset.mem_insert_of_mem h)))) h.full,
    ?_⟩
  by_cases hc₂r : c₂ = (b, σ r)
  · -- O blocks `(b, σ r)`; X plays `(b, σ s)` at ply `2n+1`
    subst hc₂r
    refine Or.inr ⟨(b, σ s), ?_, Or.inr ⟨⟨(s, σ b), ?_⟩, ?_⟩⟩
    · simp [Position.occupied, Position.playX, Position.playO, mem_nearMatching, Prod.ext_iff,
        hsb, hrb.symm, hrs.symm, hbs]
    · simp [Position.occupied, Position.playX, Position.playO, mem_nearMatching, Prod.ext_iff,
        hrb.symm, hrs.symm, hsb, hsb.symm, hsd]
    intro c₃ hc₃
    refine ⟨fun h => hdev₂ c₃ (fun h => hc₃ (Position.mem_occupied.2
      (Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))) h.full, ?_⟩
    by_cases hc₃b : c₃ = (s, σ b)
    · -- O blocks `(s,d)`; X takes `(s, σ r)`
      subst hc₃b
      refine one (c := (s, σ r)) ?_ ?_
      · simp [Position.occupied, Position.playX, Position.playO, Prod.ext_iff,
          hrb, hrs, hrs.symm, hsb, hcross, hcrossM]
      · simp only [Position.playO_X, Position.playX_X]
        exact turnWin hsb hrb hrs.symm ok₃ (by simp) (by simp) (by simp)
          ((subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _)))
    · -- O does not block `(s,d)`; X takes it
      refine one (c := (s, σ b)) ?_ ?_
      · simp [Position.occupied, Position.playX, Position.playO, mem_nearMatching, Prod.ext_iff,
          hrb.symm, hrs.symm, hsb, hsb.symm, hsd, Ne.symm hc₃b]
      · simp only [Position.playO_X, Position.playX_X]
        exact swapWin ok₂ (by simp) (by simp)
          ((subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _)))
  · -- O does not block `(b, σ r)`; X takes it and wins at ply `2n+1`
    refine one (c := (b, σ r)) ?_ ?_
    · simp [Position.occupied, Position.playX, Position.playO, mem_nearMatching, Prod.ext_iff,
        hrb, hrb.symm, hbr, Ne.symm hc₂r]
    · simp only [Position.playO_X, Position.playX_X]
      exact swapWin ok₁ (by simp) (by simp) ((subset_insert _ _).trans (subset_insert _ _))


/-- A matching would have to cover the unused row and column with the same new cell. -/
theorem cannotFinish {O : Finset (Cell n)} (hne : b ≠ e)
    (ho : Clear O e (σ e)) (g : Cell n) (hg : g ∉ nearMatching σ b) :
    ¬ HasTransversal (insert g O) := by
  intro h
  obtain ⟨τ, ht⟩ := hasTransversal_iff_exists_perm.mp h
  have hrow : (e,τ e) = g :=
    (mem_insert.mp (ht e)).resolve_right (fun hh => (ho _ hh).1 rfl)
  obtain ⟨i,hi⟩ := τ.surjective (σ e)
  have hcol : (i,τ i) = g :=
    (mem_insert.mp (ht i)).resolve_right (fun hh => (ho _ hh).2 hi)
  apply hg
  rw [← hrow]
  exact mem_nearMatching.mpr ⟨hne.symm,(congrArg Prod.snd (hrow.trans hcol.symm)).trans hi⟩

/-- Keep one orientation (r,s) for the count. The row plan uses s first. -/
theorem blocked (hc : F.card+2=n) (hne : b ≠ e)
    (guard : Clear F b (σ b) → IsMatching F → Clear F e (σ e) ∧ r ≠ e)
    (lr : Live σ b F r) (ls : Live σ b F s) (hrs : r ≠ s)
    (cross : (r,σ s) ∉ F) (ok₁ : swapP σ b r ∉ L) (ok₂ : swapP σ b s ∉ L)
    (ok₃ : turnP σ b r s ∉ L) :
    Force L Y 3 (⟨nearMatching σ b,insert (b,σ b) F⟩ : Position n) := by
  have colPlan (bound : nu (F.filter fun z => z.2 ≠ σ b) + 3 ≤ n) :
      Force L Y 3 (⟨nearMatching σ b,insert (b,σ b) F⟩ : Position n) := by
    have f₁ : ∀ z ∈ insert ((b,σ b) : Cell n) F, z ∈ F ∨ z.2 = σ b := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact .inr rfl
      · exact .inl hz
    have f₂ : ∀ z ∈ insert ((r,σ b) : Cell n) (insert (b,σ b) F), z ∈ F ∨ z.2 = σ b := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact .inr rfl
      · exact f₁ z hz
    exact leftPlan ok₁ ok₂ ok₃ lr ls hrs cross
      (fun g _ => (nodeviation_col f₁ bound).2.2 g)
      (fun g _ => (nodeviation_col f₂ bound).2.2 g)
  by_cases c : ∃ z ∈ F, z.2 = σ b
  · exact colPlan (nu_filter_col_le_of_meets hc c)
  by_cases a : ∃ z ∈ F, z.1 = b
  · have bound := nu_filter_row_le_of_meets hc a
    have f₁ : ∀ z ∈ insert ((b,σ b) : Cell n) F, z ∈ F ∨ z.1 = b := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact .inr rfl
      · exact .inl hz
    have f₂ : ∀ z ∈ insert ((b,σ s) : Cell n) (insert (b,σ b) F), z ∈ F ∨ z.1 = b := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact .inr rfl
      · exact f₁ z hz
    exact rightPlan ok₂ ok₁ ok₃ ls lr hrs.symm cross
      (fun g _ => (nodeviation_row f₁ bound).2.2 g)
      (fun g _ => (nodeviation_row f₂ bound).2.2 g)
  by_cases h : nu F + 3 ≤ n
  · apply colPlan
    have := nu_mono (filter_subset (fun z => z.2 ≠ σ b) F)
    omega
  have hmat : IsMatching F := isMatching_of_nu_eq_card (by have := nu_le_card F; omega)
  obtain ⟨miss,hre⟩ := guard
    (fun z hz => ⟨fun eq => a ⟨z,hz,eq⟩,fun eq => c ⟨z,hz,eq⟩⟩) hmat
  have h₁ : Clear (insert (b,σ b) F) e (σ e) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hne,σ.injective.ne hne⟩
    · exact miss _ hz
  have h₂ : Clear (insert (r,σ b) (insert (b,σ b) F)) e (σ e) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hre,σ.injective.ne hne⟩
    · exact h₁ _ hz
  exact leftPlan ok₁ ok₂ ok₃ lr ls hrs cross (cannotFinish hne h₁) (cannotFinish hne h₂)

theorem play {p : Position n} (diag : Diag p σ b e) (hc : p.O.card+2=n) (ok : σ ∉ L)
    (guard : Clear p.O b (σ b) → IsMatching p.O → Clear p.O e (σ e) ∧ r ≠ e)
    (lr : Live σ b p.O r) (ls : Live σ b p.O s) (hrs : r ≠ s)
    (cross : (r,σ s) ∉ p.O) (ok₁ : swapP σ b r ∉ L) (ok₂ : swapP σ b s ∉ L)
    (ok₃ : turnP σ b r s ∉ L) : Force L Y 4 p := by
  refine Or.inr ⟨(e,σ e), diag.legal, Or.inr ?_⟩
  have pos : p.playX (e,σ e) = ⟨nearMatching σ b,p.O⟩ := by rw [Position.playX,diag.near]
  rw [pos]
  refine ⟨⟨(b,σ b),fun h => (Position.mem_occupied.mp h).elim
    (fun hm => (mem_nearMatching.mp hm).1 rfl) diag.miss⟩,?_⟩
  intro g _
  refine ⟨fun h => not_hasTransversal_of_card_lt ?_ h.full, ?_⟩
  · change (insert g p.O).card < n
    have := card_insert_le g p.O
    omega
  by_cases h : g = (b,σ b)
  · subst g
    exact blocked hc diag.ne guard lr ls hrs cross ok₁ ok₂ ok₃
  refine one (c := (b,σ b)) ?_ ⟨σ,ok,?_⟩
  · intro hm
    rcases Position.mem_occupied.mp hm with hx | ho
    · exact (mem_nearMatching.mp hx).1 rfl
    · exact diag.miss ((mem_insert.mp ho).resolve_left (Ne.symm h))
  · intro i
    by_cases hi : i = b
    · subst i
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (nearMatching_mem hi)

end
end Corners
