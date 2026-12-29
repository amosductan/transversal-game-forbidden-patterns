import Threats
import Mathlib.Tactic.Linarith

namespace Corners
open Transversal Deletion Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

variable {σ τ : Pattern n} {b r s : Fin n}

/-- The local charge is paid only by actual deleted permutations at distance k. -/
def shell (L : Finset (Pattern n)) (σ : Pattern n) (k : ℕ) :=
  L.filter (fun τ => (changes σ τ).card = k)

def H (N j : ℕ) := min (2*j*N - 2*(j*(j+1))) (2*j*N - (j*(j+1)+(N-1)))
def K (n j : ℕ) := H (n-2) j + 2*j*n.choose 2 + 2*n.choose 3
def score (L : Finset (Pattern n)) (σ : Pattern n) (j : ℕ) :=
  2*j*(shell L σ 2).card + (shell L σ 3).card

def unsafeSet (L : Finset (Pattern n)) (j : ℕ) :=
  L ∪ univ.filter (fun σ => H (n-2) j ≤ score L σ j)

theorem incidence (L S : Finset (Pattern n)) (k : ℕ) :
    ∑ σ ∈ S, (shell L σ k).card ≤ L.card * (n.choose k * numDerangements k) := by
  simp only [shell,card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _τ ∈ L, n.choose k * numDerangements k := by
      apply sum_le_sum
      intro τ _
      rw [← card_filter]
      refine le_trans (card_le_card ?_) (layer_le τ k)
      intro σ hs
      have eq := (mem_filter.mp hs).2
      exact mem_biUnion.mpr ⟨changes σ τ, mem_powersetCard.mpr
        ⟨subset_univ _,eq⟩, mem_rearrange σ τ⟩
    _ = _ := by simp

theorem unsafeBound (L : Finset (Pattern n)) (j : ℕ) :
    (unsafeSet L j).card * H (n-2) j ≤ L.card * K n j := by
  let S := univ.filter (fun σ => H (n-2) j ≤ score L σ j)
  have ha := incidence L S 2
  have hc := incidence L S 3
  rw [show numDerangements 2 = 1 by decide,Nat.mul_one] at ha
  rw [show numDerangements 3 = 2 by decide,Nat.mul_comm (n.choose 3)] at hc
  have hS : S.card * H (n-2) j ≤ L.card * (2*j*n.choose 2) + L.card * (2*n.choose 3) := by
    calc
      _ = ∑ _σ ∈ S, H (n-2) j := by simp
      _ ≤ ∑ σ ∈ S, score L σ j := sum_le_sum (fun _ h => (mem_filter.mp h).2)
      _ = 2*j*(∑ σ ∈ S, (shell L σ 2).card) + ∑ σ ∈ S, (shell L σ 3).card := by
        simp only [score, sum_add_distrib,mul_sum]
      _ ≤ _ := Nat.add_le_add (by
        rw [Nat.mul_left_comm L.card]
        exact Nat.mul_le_mul_left _ ha) hc
  refine le_trans (Nat.mul_le_mul_right _ (card_union_le L S)) ?_
  rw [Nat.add_mul,K,Nat.mul_add,Nat.mul_add]
  omega

theorem safeStart {L : Finset (Pattern n)} {j : ℕ}
    (h : L.card * K n j < n * Nat.factorial (n-2) * H (n-2) j) :
    (unsafeSet L j).card < n * Nat.factorial (n-2) := by
  by_contra! bad
  exact (Nat.not_le.mpr h) ((Nat.mul_le_mul_right _ bad).trans (unsafeBound L j))

theorem swapDist (σ : Pattern n) (hr : r ≠ b) : (changes σ (swapP σ b r)).card = 2 := by
  have eq : changes σ (swapP σ b r) = {b,r} := by
    ext i
    simp only [changes,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    by_cases h : i = b
    · subst i
      simp [swB,hr.symm]
    by_cases g : i = r
    · subst i
      simp [swR,hr]
    simp [swOther h g,h,g]
  rw [eq]
  simp [hr.symm]

theorem turnDist (σ : Pattern n) (hr : r ≠ b) (hs : s ≠ b) (hrs : r ≠ s) :
    (changes σ (turnP σ b r s)).card = 3 := by
  have eq : changes σ (turnP σ b r s) = {b,r,s} := by
    ext i
    simp only [changes,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    by_cases h : i = b
    · subst i
      simp [trB hr hs,hr.symm]
    by_cases g : i = r
    · subst i
      simp [trR hs hrs,hrs]
    by_cases u : i = s
    · subst i
      simp [trS,hs]
    simp [trOther h g u,h,g,u]
  rw [eq]
  simp [hr.symm,hs.symm,hrs]

/-- Integer supporting line to g(g-1). Use g*g to avoid truncated subtraction. -/
theorem linearize (g j : ℕ) : 2*j*g + g ≤ g*g + j*(j+1) := by
  rcases le_or_gt g j with h|h
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]
    nlinarith
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [hd,Nat.succ_eq_add_one]
    nlinarith

theorem twoCost {N j z A C g f : ℕ} (hj : 1 ≤ j)
    (live : N + z ≤ g + f + A) (count : g*g + f*f ≤ g + f + C + 2*z) :
    H N j ≤ 2*j*A + C := by
  refine le_trans (min_le_left _ _) (Nat.sub_le_iff_le_add.mpr ?_)
  have le := Nat.mul_le_mul_left (2*j) live
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at le
  have lo := Nat.mul_le_mul_right z (show 2 ≤ 2*j by omega)
  have l₁ := linearize g j
  have l₂ := linearize f j
  omega

theorem oneCost {N j A C g : ℕ} (live : N ≤ g + A)
    (count : g*g ≤ g + C + (N-1)) : H N j ≤ 2*j*A + C := by
  refine le_trans (min_le_right _ _) (Nat.sub_le_iff_le_add.mpr ?_)
  have le := Nat.mul_le_mul_left (2*j) live
  rw [Nat.mul_add] at le
  have := linearize g j
  omega

end
end Corners
