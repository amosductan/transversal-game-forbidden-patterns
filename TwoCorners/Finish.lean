import Charge

namespace Corners
open Transversal Deletion Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

variable {p : Position n} {σ : Pattern n} {L Y : Finset (Pattern n)} {b e : Fin n} {j : ℕ}

theorem both (a : Diag p σ b e) (hc : p.O.card+2=n) (ok : σ ∉ L)
    (hj : 1 ≤ j) (low : score L σ j < H (n-2) j)
    (gb : Guard p.O b (σ b) e (σ e)) (ge : Guard p.O e (σ e) b (σ b)) :
    Force L Y 4 p := by
  let U := (univ.erase b).erase e
  have hb : b ∉ U := by simp [U]
  have he : e ∉ U := by simp [U]
  have hU : U.card = n-2 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨a.ne.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  by_contra lose
  have fail₁ := failed (U := U) a hc ok lose (fun _ hi h hm =>
    ⟨gb h hm,fun eq => he (eq ▸ hi)⟩)
  have fail₂ := failed (U := U) a.flip hc ok lose (fun _ hi h hm =>
    ⟨ge h hm,fun eq => hb (eq ▸ hi)⟩)
  have live₁ := surviving p.O L σ hb
  have live₂ := surviving p.O L σ he
  have dis := partitionBound p.O σ a.ne hb he
  have sw := parts L σ 2 a.ne hb
  have tr := parts L σ 3 a.ne hb
  exact (Nat.not_le.mpr low) (twoCost (g := (good p.O L σ b U).card)
    (f := (good p.O L σ e U).card) (z := (core p.O σ U).card)
    (A := (shell L σ 2).card) (C := (shell L σ 3).card) hj (by omega) (by omega))

theorem single (a : Diag p σ b e) (hc : p.O.card+2=n) (ok : σ ∉ L)
    (low : score L σ j < H (n-2) j) (solo : Solo p.O b (σ b)) :
    Force L Y 4 p := by
  let U := univ.erase b
  have hb : b ∉ U := notMem_erase _ _
  have hU : U.card = n-1 := by simp [U]
  have rimSmall : (rim p.O σ b U).card ≤ 1 := by
    refine le_trans (card_le_card ?_) solo.2
    intro z hz
    obtain ⟨hz,t⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,t.imp And.left And.left⟩
  have coreSmall : (core p.O σ U).card ≤ n-2-1 := by
    have lt : (core p.O σ U).card < p.O.card := by
      apply card_lt_card
      refine ⟨filter_subset _ _,?_⟩
      intro sub
      apply solo.1
      intro z hz
      obtain ⟨hr,hs⟩ := (mem_filter.mp (sub hz)).2
      refine ⟨fun h => hb (h ▸ hr),?_⟩
      intro h
      rw [h, σ.symm_apply_apply] at hs
      exact hb hs
    omega
  have s₁ : (part L σ 2 b U).card ≤ (shell L σ 2).card := card_filter_le _ _
  have s₂ : (part L σ 3 b U).card ≤ (shell L σ 3).card := card_filter_le _ _
  by_contra lose
  have fail := failed (U := U) a hc ok lose (fun _ _ h _ => (solo.1 h).elim)
  have live := surviving p.O L σ hb
  exact (Nat.not_le.mpr low) (oneCost (g := (good p.O L σ b U).card)
    (A := (shell L σ 2).card) (C := (shell L σ 3).card) (j := j)
    (N := n-2) (by omega) (by omega))

/-- Count the unsafe paper completions still extending every existing X mark. -/
def leftOver (B : Finset (Pattern n)) (S : Finset (Cell n)) :=
  B.filter fun σ => ∀ z ∈ S, σ z.1 = z.2

theorem finish {k : ℕ} (hj : 1 ≤ j) (hk : k+2=n) (inv : Phase1Inv k p)
    (empty : (leftOver (unsafeSet L j) p.X).card < 1) : Force L Y 4 p := by
  obtain ⟨σ,b,e,a,ready⟩ := diagonal inv hk
  have hc : p.O.card + 2 = n := by rw [inv.cardO,hk]
  have safe : σ ∉ unsafeSet L j := by
    intro hx
    have hm : σ ∈ leftOver (unsafeSet L j) p.X := by
      refine mem_filter.mpr ⟨hx,?_⟩
      intro z hz
      have t : z ∈ nearMatching σ b := by
        rw [← a.near]
        exact mem_insert_of_mem hz
      exact (mem_nearMatching.mp t).2.symm
    have := card_pos.mpr ⟨σ,hm⟩
    omega
  have ok : σ ∉ L := fun h => safe (mem_union_left _ h)
  have low : score L σ j < H (n-2) j := by
    by_contra! bad
    exact safe (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
  rcases ready with ⟨g₁,g₂⟩|g
  · exact both a hc ok hj low g₁ g₂
  · exact single a hc ok low g

end
end Corners
