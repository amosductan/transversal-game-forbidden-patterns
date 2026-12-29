import Play

namespace Corners
open Transversal Deletion Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

def Clear (F : Finset (Cell n)) (b d : Fin n) :=
  ∀ z ∈ F, z.1 ≠ b ∧ z.2 ≠ d

def Guard (F : Finset (Cell n)) (b d e f : Fin n) :=
  Clear F b d → IsMatching F → Clear F e f

def Solo (F : Finset (Cell n)) (b d : Fin n) :=
  ¬ Clear F b d ∧ wParam F b d ≤ 1

def Ready (F : Finset (Cell n)) (b d e f : Fin n) :=
  (Guard F b d e f ∧ Guard F e f b d) ∨ Solo F b d

structure Pair (p : Position n) (b d e f : Fin n) : Prop where
  ne : b ≠ e
  df : d ≠ f
  row : b ∈ freeRows p.X
  col : d ∈ freeCols p.X
  row' : e ∈ freeRows p.X
  col' : f ∈ freeCols p.X
  free : (b,d) ∉ p.O
  free' : (e,f) ∉ p.O

variable {p : Position n} {b d e f : Fin n}

theorem Pair.flip (a : Pair p b d e f) : Pair p e f b d :=
  ⟨a.ne.symm, a.df.symm, a.row', a.col', a.row, a.col, a.free', a.free⟩

theorem anyPair {k : ℕ} (inv : Phase1Inv k p) (hk : k+2=n) :
    ∃ b d e f, Pair p b d e f := by
  have hr := card_freeRows inv.matchX
  have hc := card_freeCols inv.matchX
  rw [inv.cardX] at hr hc
  obtain ⟨i,j,hij,hrow⟩ := card_eq_two.mp (show (freeRows p.X).card = 2 by omega)
  obtain ⟨u,v,huv,hcol⟩ := card_eq_two.mp (show (freeCols p.X).card = 2 by omega)
  have ri : i ∈ freeRows p.X := by simp [hrow]
  have rj : j ∈ freeRows p.X := by simp [hrow]
  have cu : u ∈ freeCols p.X := by simp [hcol]
  have cv : v ∈ freeCols p.X := by simp [hcol]
  obtain ⟨x,hx⟩ := inv.block
  by_cases h : (i,u) ∉ p.O ∧ (j,v) ∉ p.O
  · exact ⟨i,u,j,v,hij,huv,ri,cu,rj,cv,h.1,h.2⟩
  refine ⟨i,v,j,u,hij,huv.symm,ri,cv,rj,cu,?_,?_⟩
  · intro ha
    have z := hx _ ha (mem_product.mpr ⟨ri,cv⟩)
    exact h ⟨fun ht => huv (congrArg Prod.snd ((hx _ ht (mem_product.mpr ⟨ri,cu⟩)).trans z.symm)),
      fun ht => hij (congrArg Prod.fst (z.trans (hx _ ht (mem_product.mpr ⟨rj,cv⟩)).symm))⟩
  · intro ha
    have z := hx _ ha (mem_product.mpr ⟨rj,cu⟩)
    exact h ⟨fun ht => hij (congrArg Prod.fst ((hx _ ht (mem_product.mpr ⟨ri,cu⟩)).trans z.symm)),
      fun ht => huv (congrArg Prod.snd (z.trans (hx _ ht (mem_product.mpr ⟨rj,cv⟩)).symm))⟩

/-- A failed reverse guard means the other lines are empty and F is a matching.
If the two hits cannot share one line, separate them by exchanging columns. -/
theorem repair (a : Pair p b d e f) (bad : ¬ Guard p.O e f b d) :
    ∃ i u j v, Pair p i u j v ∧ Ready p.O i u j v := by
  have he : Clear p.O e f := by
    by_contra h
    exact bad (fun x _ => (h x).elim)
  have hm : IsMatching p.O := by
    by_contra h
    exact bad (fun _ x => (h x).elim)
  have hit : ¬ Clear p.O b d := fun h => bad (fun _ _ => h)
  by_cases h : wParam p.O b d ≤ 1
  · exact ⟨b,d,e,f,a,Or.inr ⟨hit,h⟩⟩
  have two : ∃ x ∈ p.O.filter (fun z => z.1=b ∨ z.2=d),
      ∃ y ∈ p.O.filter (fun z => z.1=b ∨ z.2=d), x ≠ y :=
    one_lt_card.mp (lt_of_not_ge h)
  obtain ⟨x,hx,y,hy,hne⟩ := two
  obtain ⟨hx,tx⟩ := mem_filter.mp hx
  obtain ⟨hy,ty⟩ := mem_filter.mp hy
  have pair : Pair p b f e d :=
    ⟨a.ne,a.df.symm,a.row,a.col',a.row',a.col,
      fun hz => (he _ hz).2 rfl, fun hz => (he _ hz).1 rfl⟩
  refine ⟨b,f,e,d,pair,Or.inl ⟨?_,?_⟩⟩
  · intro hc _
    exact (hne (hm x hx y hy (.inr ((tx.resolve_left (hc x hx).1).trans
      (ty.resolve_left (hc y hy).1).symm)))).elim
  · intro hc _
    exact (hne (hm x hx y hy (.inl ((tx.resolve_right (hc x hx).2).trans
      (ty.resolve_right (hc y hy).2).symm)))).elim

theorem selectPair {k : ℕ} (inv : Phase1Inv k p) (hk : k+2=n) :
    ∃ i u j v, Pair p i u j v ∧ Ready p.O i u j v := by
  obtain ⟨i,u,j,v,a⟩ := anyPair inv hk
  by_cases h : Guard p.O i u j v
  · by_cases g : Guard p.O j v i u
    · exact ⟨i,u,j,v,a, .inl ⟨h,g⟩⟩
    · exact repair a g
  · exact repair a.flip h

structure Diag (p : Position n) (σ : Pattern n) (b e : Fin n) : Prop where
  ne : b ≠ e
  legal : (e,σ e) ∉ p.occupied
  miss : (b,σ b) ∉ p.O
  near : insert (e,σ e) p.X = nearMatching σ b

theorem Diag.flip {σ : Pattern n} (a : Diag p σ b e) : Diag p σ e b := by
  have hb : ∀ z ∈ p.X, z.1 ≠ b ∧ z.2 = σ z.1 := by
    intro z hz
    exact mem_nearMatching.mp (a.near ▸ mem_insert_of_mem hz :
      z ∈ nearMatching σ b)
  have he : (e,σ e) ∉ p.X := fun h => a.legal (Position.mem_occupied.mpr (.inl h))
  refine ⟨a.ne.symm, fun h => (Position.mem_occupied.mp h).elim
    (fun h' => (hb _ h').1 rfl) a.miss, fun h => a.legal (Position.mem_occupied.mpr (.inr h)), ?_⟩
  ext z
  rw [mem_insert, mem_nearMatching]
  constructor
  · rintro (rfl | hz)
    · exact ⟨a.ne,rfl⟩
    · have h := hb z hz
      refine ⟨?_,h.2⟩
      intro hze
      exact he ((show z = (e,σ e) from Prod.ext hze (h.2.trans (congrArg σ hze))) ▸ hz)
  · rintro ⟨hne, hz⟩
    by_cases h : z.1 = b
    · exact Or.inl (Prod.ext h (hz.trans (congrArg σ h)))
    have zmem : z ∈ nearMatching σ b := mem_nearMatching.mpr ⟨h,hz⟩
    rw [← a.near] at zmem
    exact .inr ((mem_insert.mp zmem).resolve_left (fun hh => hne (congrArg Prod.fst hh)))

theorem diagonal {k : ℕ} (inv : Phase1Inv k p) (hk : k+2=n) :
    ∃ σ : Pattern n, ∃ b e, Diag p σ b e ∧ Ready p.O b (σ b) e (σ e) := by
  obtain ⟨b,d,e,f,a,h⟩ := selectPair inv hk
  have hX : (e,f) ∉ p.X := fun hm => (mem_freeRows.mp a.row') _ hm rfl
  have mat : IsMatching (insert (e,f) p.X) := by
    intro q hq r hr hqr
    rcases mem_insert.mp hq with rfl | hq <;> rcases mem_insert.mp hr with rfl | hr
    · rfl
    · rcases hqr with t|t
      · exact ((mem_freeRows.mp a.row') _ hr t.symm).elim
      · exact ((mem_freeCols.mp a.col') _ hr t.symm).elim
    · rcases hqr with t|t
      · exact ((mem_freeRows.mp a.row') _ hq t).elim
      · exact ((mem_freeCols.mp a.col') _ hq t).elim
    · exact inv.matchX q hq r hr hqr
  have cnt : (insert (e,f) p.X).card + 1 = n := by
    rw [card_insert_of_notMem hX,inv.cardX]
    omega
  have rb : ∀ z ∈ insert (e,f) p.X, z.1 ≠ b := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact a.ne.symm
    · exact (mem_freeRows.mp a.row) _ hz
  have cd : ∀ z ∈ insert (e,f) p.X, z.2 ≠ d := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact a.df.symm
    · exact (mem_freeCols.mp a.col) _ hz
  obtain ⟨σ, hσ, near⟩ := exists_perm_of_matching mat cnt rb cd
  have hσe : σ e = f := by
    have hm : (e,f) ∈ nearMatching σ b := by rw [← near]; exact mem_insert_self _ _
    exact (mem_nearMatching.mp hm).2.symm
  subst d f
  exact ⟨σ,b,e,⟨a.ne,fun ht => (Position.mem_occupied.mp ht).elim hX a.free',a.free,near⟩,h⟩

end
end Corners
